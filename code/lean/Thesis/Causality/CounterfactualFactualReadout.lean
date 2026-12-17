import Thesis.Causality.Multiworld
import Thesis.Causality.HardIntervention

namespace Thesis.Causality

open Probability

/-!
# Counterfactual readouts from one observed draw

A requested node is readable from the observed draw when the action
specifies its value, or when the node and all its directed ancestors
are untouched. This applies atom by atom, so different worlds may
have different readable nodes. Every read uses the same observed draw.
-/

namespace HardIntervention

variable {S : ObservedSignature}

/-- A conservative structural test for reusing a factual value. A forced
node is readable separately, even if it happens to retain its old value. -/
def keepsFactual (intervention : HardIntervention S) (child : Fin S.count) : Bool :=
  match intervention.value child with
  | some _ => false
  | none => finAll S.count (fun parent =>
    if _edge : S.directed parent child = true then intervention.keepsFactual parent else true)
termination_by child.val
decreasing_by exact S.directed_earlier _edge

def factualReadable (intervention : HardIntervention S) (child : Fin S.count) : Bool :=
  (intervention.value child).isSome || intervention.keepsFactual child

theorem factualReadable_of_noDirected (intervention : HardIntervention S)
    (noDirected : ∀ parent child, S.directed parent child = false) (child : Fin S.count) :
    intervention.factualReadable child = true := by
  unfold factualReadable
  rw [keepsFactual]
  cases tested : intervention.value child with
  | some _ => rfl
  | none =>
    apply (finAll_eq_true_iff _).mpr
    intro parent
    rw [dif_neg (by rw [noDirected]; decide)]

end HardIntervention

namespace FiniteLatentSCM

variable {S : ObservedSignature}

/-- A structurally untouched node has exactly its factual value at the
same unit. The recursion follows the observed topological order. -/
theorem evalNodeUnder_eq_factual_of_keepsFactual (model : FiniteLatentSCM S)
    (intervention : HardIntervention S) (unit : model.latent.Assignment) (child : Fin S.count)
    (stable : intervention.keepsFactual child = true) :
    model.evalNodeUnder intervention.value unit child = model.eval unit child := by
  rw [HardIntervention.keepsFactual] at stable
  cases selected : intervention.value child with
  | some _ => rw [selected] at stable; cases stable
  | none =>
    rw [selected] at stable
    change model.evalNodeUnder intervention.value unit child =
      model.evalNodeUnder (noIntervention S) unit child
    rw [model.evalNodeUnder_unforced _ unit child selected, model.evalNodeUnder_unforced _ unit child rfl]
    have parents :
        (fun parent (_ : S.directed parent child = true) => model.evalNodeUnder intervention.value unit parent) =
          fun parent (_ : S.directed parent child = true) => model.evalNodeUnder (noIntervention S) unit parent := by
      funext parent edge
      have stableParent := (finAll_eq_true_iff _).mp stable parent
      rw [dif_pos edge] at stableParent
      exact model.evalNodeUnder_eq_factual_of_keepsFactual intervention unit parent stableParent
    rw [parents]
termination_by child.val
decreasing_by exact S.directed_earlier edge

theorem evalUnder_eq_referenceFor_of_factualReadable (model : FiniteLatentSCM S)
    (intervention : HardIntervention S) (unit : model.latent.Assignment) (child : Fin S.count)
    (readable : intervention.factualReadable child = true) :
    model.evalUnder intervention.value unit child = intervention.referenceFor (model.eval unit) child := by
  unfold HardIntervention.referenceFor
  cases selected : intervention.value child with
  | some value => exact model.evalUnder_effectiveness _ unit child value selected
  | none =>
    have stable : intervention.keepsFactual child = true := by
      simpa only [HardIntervention.factualReadable, selected, Option.isSome_none, Bool.false_or] using readable
    exact model.evalNodeUnder_eq_factual_of_keepsFactual intervention unit child stable

end FiniteLatentSCM

namespace CounterfactualAtom

variable {S : ObservedSignature}

def factualReadable (atom : CounterfactualAtom S) : Bool :=
  (⟨atom.action⟩ : HardIntervention S).factualReadable atom.node

def factualReadout (atom : CounterfactualAtom S) (assignment : S.Assignment) : Bool :=
  decide ((⟨atom.action⟩ : HardIntervention S).referenceFor assignment atom.node = atom.value)

theorem factualReadout_eq (atom : CounterfactualAtom S) (model : FiniteLatentSCM S)
    (unit : model.latent.Assignment) (readable : atom.factualReadable = true) :
    atom.factualReadout (model.eval unit) = atom.holds model unit := by
  unfold factualReadout holds
  rw [model.evalUnder_eq_referenceFor_of_factualReadable ⟨atom.action⟩ unit atom.node readable]

end CounterfactualAtom

namespace CounterfactualEvent

variable {S : ObservedSignature}

def factualReadable (event : CounterfactualEvent S) : Bool :=
  event.atoms.all CounterfactualAtom.factualReadable

def factualReadout : CounterfactualEvent S → Event S.Assignment
  | .truth => fun _ => true
  | .falsity => fun _ => false
  | .atom occurrence => occurrence.factualReadout
  | .conj left right => fun draw => left.factualReadout draw && right.factualReadout draw
  | .disj left right => fun draw => left.factualReadout draw || right.factualReadout draw
  | .neg inner => fun draw => !(inner.factualReadout draw)

theorem factualReadout_eq (event : CounterfactualEvent S) (model : FiniteLatentSCM S)
    (unit : model.latent.Assignment) (readable : event.factualReadable = true) :
    event.factualReadout (model.eval unit) = event.holds model unit := by
  induction event with
  | truth | falsity => rfl
  | atom atom =>
    exact atom.factualReadout_eq model unit (List.all_eq_true.mp readable atom (List.mem_cons_self ..))
  | conj left right leftIH rightIH =>
    have both := Bool.and_eq_true_iff.mp
      (show (left.factualReadable && right.factualReadable) = true by
        simpa only [factualReadable, atoms, List.all_append] using readable)
    simp only [factualReadout, holds, leftIH both.1, rightIH both.2]
  | disj left right leftIH rightIH =>
    have both := Bool.and_eq_true_iff.mp
      (show (left.factualReadable && right.factualReadable) = true by
        simpa only [factualReadable, atoms, List.all_append] using readable)
    simp only [factualReadout, holds, leftIH both.1, rightIH both.2]
  | neg inner ih => exact congrArg Bool.not (ih readable)

theorem factualReadable_of_noDirected (event : CounterfactualEvent S)
    (noDirected : ∀ parent child, S.directed parent child = false) : event.factualReadable = true :=
  List.all_eq_true.mpr (fun atom _ =>
    (⟨atom.action⟩ : HardIntervention S).factualReadable_of_noDirected noDirected atom.node)

end CounterfactualEvent

namespace CounterfactualQuery

variable {S : ObservedSignature}

def factualReadable (query : CounterfactualQuery S) : Bool :=
  query.condition.factualReadable && query.outcome.factualReadable

def factualEvidence (query : CounterfactualQuery S) (observed : FiniteProbRecord S.Assignment) : QProb :=
  observed.probVal query.condition.factualReadout

def factualJoint (query : CounterfactualQuery S) (observed : FiniteProbRecord S.Assignment) : QProb :=
  observed.probVal (fun draw => query.condition.factualReadout draw && query.outcome.factualReadout draw)

def factualResult (query : CounterfactualQuery S) (observed : FiniteProbRecord S.Assignment) : ProbabilityResult.Result :=
  ProbabilityResult.divide (some (query.factualJoint observed)) (some (query.factualEvidence observed))

/-- Both masses are compared before division. A null evidence event
therefore gives an undefined result for every fitting model. -/
noncomputable def factualResult_sound (query : CounterfactualQuery S) (model : FiniteLatentSCM S)
    (observed : FiniteProbRecord S.Assignment)
    (fits : ∀ event, QProb.Equiv (model.observationalValue event) (observed.probVal event))
    (readable : query.factualReadable = true) :
    ProbabilityResult.Equivalent (query.denote model) (query.factualResult observed) := by
  have both := Bool.and_eq_true_iff.mp readable
  have evidence : (query.denominator model).Equiv (query.factualEvidence observed) :=
    QProb.equiv_trans (model.prior.probVal_congr _ _
      (fun unit => (query.condition.factualReadout_eq model unit both.1).symm))
      (QProb.equiv_trans (QProb.equiv_symm (model.observationalValue_eq _)) (fits _))
  have joint : (query.numerator model).Equiv (query.factualJoint observed) :=
    QProb.equiv_trans (model.prior.probVal_congr _ _ (fun unit => by
      rw [query.condition.factualReadout_eq model unit both.1, query.outcome.factualReadout_eq model unit both.2]))
      (QProb.equiv_trans (QProb.equiv_symm (model.observationalValue_eq _)) (fits _))
  exact ProbabilityResult.divide_congr (.value joint) (.value evidence)

theorem factualReadable_of_noDirected (query : CounterfactualQuery S)
    (noDirected : ∀ parent child, S.directed parent child = false) : query.factualReadable = true :=
  Bool.and_eq_true_iff.mpr ⟨query.condition.factualReadable_of_noDirected noDirected,
    query.outcome.factualReadable_of_noDirected noDirected⟩

end CounterfactualQuery
end Thesis.Causality
