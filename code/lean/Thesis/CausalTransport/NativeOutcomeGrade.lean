import Thesis.CausalTransport.NativeRewriteTraces

namespace Thesis.Causality

/-!
# Signed outcomes of rewrites

Track the formal count of each outcome vertex in a probability expression.
Marginalization and division subtract counts, while the two products add
them. The count is conserved by the existing derivation grammar. It has
no interpretation as a probability or as a test for a multiplicative unit.
-/

namespace ProbabilityTerm

variable {S : ObservedSignature}

def outcomeIndicator (nodes : NodeSet S) (node : Fin S.count) : Int :=
  if nodes node then 1 else 0

theorem outcomeIndicator_union {y z : NodeSet S} (disjoint : NodeSet.Disjoint y z)
    (node : Fin S.count) :
    outcomeIndicator (NodeSet.union y z) node =
      outcomeIndicator y node + outcomeIndicator z node := by
  cases hy : y node <;> cases hz : z node
  · simp only [outcomeIndicator, NodeSet.union, hy, hz, Bool.false_or, Bool.false_eq_true,
      if_false, Int.add_zero]
  · simp only [outcomeIndicator, NodeSet.union, hy, hz, Bool.false_or, Bool.false_eq_true,
      if_false, if_true, Int.zero_add]
  · simp only [outcomeIndicator, NodeSet.union, hy, hz, Bool.true_or, Bool.false_eq_true,
      if_false, if_true, Int.add_zero]
  · exact False.elim (Bool.noConfusion (hz.symm.trans (disjoint node hy)))

def outcomeGrade (node : Fin S.count) : ProbabilityTerm S → Int
  | .zero => 0
  | .kernel current => outcomeIndicator current.outcome node
  | .marginalize nodes term => outcomeGrade node term - outcomeIndicator nodes node
  | .evaluateAt _ term => outcomeGrade node term
  | .add left right | .multiply left right | .weightedMultiply left right =>
      outcomeGrade node left + outcomeGrade node right
  | .divide numerator denominator => outcomeGrade node numerator - outcomeGrade node denominator

end ProbabilityTerm

namespace DoCalculusDerivation

open ProbabilityTerm

variable {S : ObservedSignature} {G : ObservedGraph S} [RuleSeparation G]

theorem outcomeGrade_eq {left right : ProbabilityTerm S}
    (derivation : DoCalculusDerivation G left right) (node : Fin S.count) :
    left.outcomeGrade node = right.outcomeGrade node := by
  induction derivation with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ first second => exact first.trans second
  | doRule application => cases application <;> rfl
  | marginalization x y z w disjoint | conditioning x y z w disjoint =>
    simp only [outcomeGrade, outcomeIndicator_union disjoint.yz, Int.add_sub_cancel]
  | chain x y z w disjoint => exact outcomeIndicator_union disjoint.yz node
  | weightedChain x y z w disjoint =>
    exact (outcomeIndicator_union disjoint.yz node).trans (Int.add_comm ..)
  | multiplyComm => exact Int.add_comm ..
  | multiplyAssoc => exact Int.add_assoc ..
  | marginalizeCongr nodes _ ih => exact congrArg (· - outcomeIndicator nodes node) ih
  | evaluateAtCongr _ _ ih => exact ih
  | addCongr _ _ ih₁ ih₂ | multiplyCongr _ _ ih₁ ih₂ | weightedMultiplyCongr _ _ ih₁ ih₂ =>
    change _ + _ = _ + _
    rw [ih₁, ih₂]
  | divideCongr _ _ ih₁ ih₂ =>
    change _ - _ = _ - _
    rw [ih₁, ih₂]
  | eqCongr leftEq rightEq _ ih => rw [leftEq, rightEq]; exact ih

end DoCalculusDerivation

namespace NativeDemandEncoding

open Probability NativeDemandTyping

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

theorem RewriteOccurrence.outcomeGrade_eq (occurrence : RewriteOccurrence profiles)
    (node : Fin S.count) :
    occurrence.left.erase.outcomeGrade node = occurrence.right.erase.outcomeGrade node := by
  have ends := occurrence.toStep_endpoints
  simpa only [ends.1, ends.2] using occurrence.toStep.erase.toDerivation.outcomeGrade_eq node

theorem RewriteTrace.outcomeGrade_eq {left right : Term profiles}
    (trace : RewriteTrace profiles left right) (node : Fin S.count) :
    left.erase.outcomeGrade node = right.erase.outcomeGrade node := by
  induction trace with
  | nil => rfl
  | cons occurrence _ ih => exact (occurrence.outcomeGrade_eq node).trans ih

/-- Literal kernel exits from a factor keep its entire outcome mask,
even if intervened or conditioning variables change inside the trace. -/
theorem RewriteTrace.kernel_outcome_eq {first last : Kernel S} {demand actual : Demand profiles}
    (trace : RewriteTrace profiles (.kernel demand first) (.kernel actual last)) :
    first.outcome = last.outcome := by
  funext node
  have same := trace.outcomeGrade_eq node
  change ProbabilityTerm.outcomeIndicator first.outcome node =
    ProbabilityTerm.outcomeIndicator last.outcome node at same
  cases h₁ : first.outcome node <;> cases h₂ : last.outcome node <;>
    simp only [ProbabilityTerm.outcomeIndicator, h₁, h₂, Bool.false_eq_true, if_false, if_true,
      reduceCtorEq] at same ⊢ <;> omega

end NativeDemandEncoding
end Thesis.Causality
