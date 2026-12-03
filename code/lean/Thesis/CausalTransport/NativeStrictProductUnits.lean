import Thesis.CausalTransport.NativeStrictProductElision
import Thesis.Causality.ObservationalEvaluation

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping ProbabilityCode

/-!
# The all-empty strict-product phase

An empty productive factor list denotes the literal observational
`P(∅)`. For a supported, well-formed empty kernel, deleting its observations
first and its actions second yields a checked trace to this representative.
This order matters at zero-containing laws. Removing the action while
retaining its conditioning event could make that event unsupported.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

private theorem separated_empty_left (mutilation : GraphMutilation S) (right conditioned : NodeSet S) :
    P.observedGraph.dSeparated mutilation NodeSet.empty right conditioned = true := by
  unfold ObservedGraph.dSeparated
  rw [Bool.not_eq_true']
  apply List.any_eq_false.mpr
  intro node _
  exact Bool.false_ne_true

theorem unconditional_kernel_checked (outcome action : NodeSet S) :
    NativeDemandTyping.check profiles (.kernel ⟨outcome, action, NodeSet.empty⟩) demand = true := by
  rw [NativeDemandTyping.check_exact]
  exact (allNeeded_exact ..).mpr (fun index reference _ =>
    ProbabilityResult.supported_isSome
      ((profiles.get index).model.kernelSupportedAt_unconditional outcome action reference))

private def traceOfAtom {left right : ProbabilityTerm S}
    (atom : DoCalculusAtom P.observedGraph left right) (kind : PrimitiveCode) (quad : QuadCode)
    (code : atom.primitiveCode? = some (kind, quad))
    (leftSupported : NativeDemandTyping.check profiles left demand = true)
    (rightSupported : NativeDemandTyping.check profiles right demand = true) :
    RewriteTrace profiles (.encode profiles left demand) (.encode profiles right demand) := by
  let entry := TypedPrimitive.ofAtom profiles demand atom kind quad code
    ((check_atom_endpoints profiles demand atom).trans (Bool.and_eq_true_iff.mpr ⟨leftSupported, rightSupported⟩))
  let rule := CheckedPrimitiveRule.ofPrimitive entry
  refine (RewriteTrace.single (⟨.primitive rule, false, []⟩ : RewriteOccurrence profiles)).reindex ?_ ?_
  · change rule.left = _
    unfold CheckedPrimitiveRule.left rule
    rw [CheckedPrimitiveRule.entry_ofPrimitive]
    rfl
  · change rule.right = _
    unfold CheckedPrimitiveRule.right rule
    rw [CheckedPrimitiveRule.entry_ofPrimitive]
    rfl

/-- Realize the neutral representative by actual encoded Rule 1 and
Rule 3 leaves. Only the original conditioning event needs support. -/
def emptyKernelToUnit (action condition : NodeSet S) (disjoint : NodeSet.Disjoint action condition)
    (supported : NativeDemandTyping.check profiles (.kernel ⟨NodeSet.empty, action, condition⟩) demand = true) :
    RewriteTrace profiles (.kernel demand ⟨NodeSet.empty, action, condition⟩)
      (Term.strictProduct demand []) := by
  let E : NodeSet S := NodeSet.empty
  let deleteObservation := DoCalculusAtom.doRule
    (.rule1 (G := P.observedGraph) action E condition E
      (.of_empty_w _ _ _ (NodeSet.disjoint_empty_right _) disjoint (NodeSet.disjoint_empty_left _))
      (separated_empty_left _ _ _))
  let deleteAction := DoCalculusAtom.doRule
    (.rule3 (G := P.observedGraph) E E action E
      (.of_empty_w _ _ _ (NodeSet.disjoint_empty_left _) (NodeSet.disjoint_empty_left _) (NodeSet.disjoint_empty_left _))
      (separated_empty_left _ _ _))
  have observationSource : rule1Left action E condition E = ⟨E, action, condition⟩ := by
    simp only [rule1Left, E, NodeSet.union_empty_right]
  have actionSource : rule3Left E E action E = ⟨E, action, E⟩ := by
    simp only [rule3Left, E, NodeSet.union_empty_left]
  let first := traceOfAtom (demand := demand) deleteObservation .rule1 (⟨action, E, condition, E⟩ : Quad S).encode rfl
    (by rw [observationSource]; exact supported) (unconditional_kernel_checked E action)
  let second := traceOfAtom (demand := demand) deleteAction .rule3 (⟨E, E, action, E⟩ : Quad S).encode rfl
    (by rw [actionSource]; exact unconditional_kernel_checked E action) (unconditional_kernel_checked E E)
  exact (first.reindex (congrArg (Term.kernel demand) observationSource) rfl).append
    (second.reindex (congrArg (Term.kernel demand) actionSource) rfl)

theorem unit_observationally_available (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) :
    ((Term.strictProduct demand []).erase.observationalDenote record reference).isSome = true := by
  let unit : Kernel S := ⟨NodeSet.empty, NodeSet.empty, NodeSet.empty⟩
  have inactive : unit.hasAction = false := (finAny_eq_false_iff _).mpr (fun _ => rfl)
  have normalized : QProb.Equiv (record.probVal (unit.conditionEvent reference)) QProb.one :=
    QProb.equiv_trans
      (FiniteProbRecord.probVal_congr record _ Probability.topEvent (fun sample => by
        simp only [unit, Kernel.conditionEvent, Kernel.agreesOn, NodeSet.empty, Bool.false_eq_true,
          if_false, finAll_true, Probability.topEvent]))
      record.normalization
  have positive := (QProb.equiv_num_pos_iff normalized).mpr (by decide)
  change (ProbabilityTerm.observationalDenote record (.kernel unit) reference).isSome = true
  simp only [ProbabilityTerm.observationalDenote, inactive, Bool.false_eq_true, if_false,
    ProbabilityResult.divide, dif_pos positive, Option.isSome_some]

end Thesis.Causality.NativeDemandEncoding
