import Thesis.CausalTransport.NativeStrictProductUnits
import Thesis.CausalTransport.NativeTargetRecognition

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Checked strict-product phase reduction

At fixed graph, profiles and demand, a checked trace from a literal
kernel projects to a bounded run of productive factors. Conversely a
bounded run replays into the original checked rewrite language. For a
literal kernel exit the reconstructed endpoints are exact. For an
observational exit the formula may omit the certified empty factors.

Observational evaluation is checked at the actual reference separately
from native support. Thus this correspondence also applies when the
native demand is empty. The width bound applies to each product list,
while expressions and the length of local proofs can still be unbounded.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

def kernelFactors (demand : Demand profiles) (current : Kernel S) : List (Term profiles) :=
  [.kernel demand current].filter Term.productive

private theorem kernel_nil_checked {current : Kernel S}
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    (RewriteTrace.nil (.kernel demand current)).check demand = true :=
  Bool.and_eq_true_iff.mpr ⟨Term.checkAnnotations_encode profiles (.kernel current) demand, supported⟩

private def kernelToProduct (current : Kernel S)
    (wellFormed : NodeSet.Disjoint current.action current.condition)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    RewriteTrace profiles (.kernel demand current) (Term.strictProduct demand (kernelFactors demand current)) := by
  cases productive : (Term.kernel demand current).productive with
  | true =>
    have same : Term.strictProduct demand (kernelFactors demand current) = .kernel demand current := by
      simp only [kernelFactors, List.filter_cons, List.filter_nil, productive, if_true, Term.strictProduct]
    exact (RewriteTrace.nil _).reindex rfl same.symm
  | false =>
    have noOutcome := Term.empty_outcome_of_not_productive demand current productive
    have noFactors : kernelFactors demand current = [] := by
      simp only [kernelFactors, List.filter_cons, List.filter_nil, productive, Bool.false_eq_true, if_false]
    rw [noFactors]
    cases current with
    | mk outcome action condition =>
      change outcome = NodeSet.empty at noOutcome
      subst outcome
      exact emptyKernelToUnit action condition wellFormed supported

private theorem replay_from_kernel (current : Kernel S) {factors : List (Term profiles)}
    (wellFormed : NodeSet.Disjoint current.action current.condition)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true)
    (run : BoundedStrictProductRun demand (kernelFactors demand current) factors) :
    ∃ trace : RewriteTrace profiles (.kernel demand current) (Term.strictProduct demand factors),
      trace.check demand = true := by
  let enter := kernelToProduct current wellFormed supported
  have checked := (enter.check_eq_first demand).trans (kernel_nil_checked supported)
  have initial := (RewriteTrace.check_iff_first (.nil _) demand).mpr (enter.target_checks_of_check demand checked)
  obtain ⟨trace, _⟩ := run.toRun.replay initial
  exact ⟨enter.append trace, (enter.check_append trace demand).trans checked⟩

/-- Exact literal exit correspondence. The endpoint assumptions are the
usual kernel condition/action disjointness and explicit native support.
In the empty case, the two literal endpoints are joined through the
canonical unit using the actual Rule 1 and Rule 3 certificates. -/
theorem kernelTrace_iff_boundedRun (first last : Kernel S)
    (firstWellFormed : NodeSet.Disjoint first.action first.condition)
    (lastWellFormed : NodeSet.Disjoint last.action last.condition)
    (firstSupported : NativeDemandTyping.check profiles (.kernel first) demand = true)
    (lastSupported : NativeDemandTyping.check profiles (.kernel last) demand = true) :
    (∃ trace : RewriteTrace profiles (.kernel demand first) (.kernel demand last), trace.check demand = true) ↔
      BoundedStrictProductRun demand (kernelFactors demand first) (kernelFactors demand last) := by
  constructor
  · intro ⟨trace, accepted⟩
    exact (trace.strictProductRun demand accepted).boundedProjection first firstSupported
  · intro run
    obtain ⟨replayed, accepted⟩ := replay_from_kernel first firstWellFormed firstSupported run
    let finish := (kernelToProduct last lastWellFormed lastSupported).reverse
    exact ⟨replayed.append finish, (replayed.check_append finish demand).trans accepted⟩

namespace Term

/-- The non-native part of target recognition. It mentions the actual
observed probability record and retains undefinedness at the reference. -/
def ObservationallyUsable (record : FiniteProbRecord S.Assignment)
    (reference : S.Assignment) (term : Term profiles) : Prop :=
  term.erase.ActionFree ∧ (term.erase.observationalDenote record reference).isSome = true

private theorem strictMultiply_isSome (left right : ProbabilityResult.Result) :
    (ProbabilityResult.multiply left right).isSome = (left.isSome && right.isSome) := by
  cases left <;> cases right <;> rfl

theorem observationallyUsable_multiply (record : FiniteProbRecord S.Assignment)
    (reference : S.Assignment) (demand : Demand profiles) (left right : Term profiles) :
    ObservationallyUsable record reference (.multiply demand left right) ↔
      ObservationallyUsable record reference left ∧ ObservationallyUsable record reference right := by
  simp only [ObservationallyUsable, Term.erase, ProbabilityTerm.ActionFree,
    ProbabilityTerm.observationalDenote, strictMultiply_isSome, Bool.and_eq_true_iff]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem observationallyUsable_factors (record : FiniteProbRecord S.Assignment)
    (reference : S.Assignment) (term : Term profiles) (usable : term.ObservationallyUsable record reference) :
    ∀ factor ∈ term.strictFactors, factor.ObservationallyUsable record reference := by
  induction term <;> try
    (intro factor member
     have same := List.mem_singleton.mp member
     exact same ▸ usable)
  case multiply demand left right leftIH rightIH =>
    have both := (observationallyUsable_multiply record reference demand left right).mp usable
    intro factor member
    change factor ∈ left.strictFactors ++ right.strictFactors at member
    exact (List.mem_append.mp member).elim (leftIH both.1 factor) (rightIH both.2 factor)

theorem observationallyUsable_strictProduct (record : FiniteProbRecord S.Assignment)
    (reference : S.Assignment) (demand : Demand profiles) (factors : List (Term profiles))
    (usable : ∀ factor ∈ factors, factor.ObservationallyUsable record reference) :
    (strictProduct demand factors).ObservationallyUsable record reference := by
  induction factors with
  | nil => exact ⟨fun _ => rfl, unit_observationally_available record reference⟩
  | cons first rest ih =>
    cases rest with
    | nil => exact usable first (.head _)
    | cons second tail =>
      exact (observationallyUsable_multiply record reference demand _ _).mpr
        ⟨usable first (.head _), ih (fun factor member => usable factor (.tail _ member))⟩

end Term

/-- Existence of a checked observational exit is equivalent to reaching
an observationally usable product in the bounded representation. From an
available checked formula, all retained factors are individually usable
at the original reference. Replaying a bounded witness supplies support
at the original demand as well as action-free syntax and availability. -/
theorem observationalTrace_iff_boundedRun (current : Kernel S)
    (wellFormed : NodeSet.Disjoint current.action current.condition)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) :
    (∃ formula : Term profiles, ∃ trace : RewriteTrace profiles (.kernel demand current) formula,
      trace.check demand = true ∧ formula.ObservationallyUsable record reference) ↔
    (∃ factors : List (Term profiles), BoundedStrictProductRun demand (kernelFactors demand current) factors ∧
      (Term.strictProduct demand factors).ObservationallyUsable record reference) := by
  constructor
  · intro ⟨formula, trace, checked, usable⟩
    refine ⟨formula.strictFactors.filter Term.productive,
      (trace.strictProductRun demand checked).boundedProjection current supported, ?_⟩
    exact Term.observationallyUsable_strictProduct record reference demand _ (fun factor membership =>
      formula.observationallyUsable_factors record reference usable factor (List.mem_filter.mp membership).1)
  · intro ⟨factors, run, usable⟩
    obtain ⟨trace, checked⟩ := replay_from_kernel current wellFormed supported run
    exact ⟨Term.strictProduct demand factors, trace, checked, usable⟩


/-- The same equivalence at the existing target-recognizer interface.
A reconstructed accepted trace can therefore be passed directly to the
guarded certificate bridge at its fixed-query demand. -/
theorem recognizedTrace_iff_boundedRun (current : Kernel S)
    (wellFormed : NodeSet.Disjoint current.action current.condition)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) :
    (∃ formula : Term profiles, ∃ trace : RewriteTrace profiles (.kernel demand current) formula,
      trace.check demand = true ∧ NativeTargetRecognition.recognize record.support demand reference formula = true) ↔
    (∃ factors : List (Term profiles), BoundedStrictProductRun demand (kernelFactors demand current) factors ∧
      (Term.strictProduct demand factors).ObservationallyUsable record reference) := by
  refine Iff.trans ?_ (observationalTrace_iff_boundedRun current wellFormed supported record reference)
  constructor
  · intro ⟨formula, trace, checked, recognized⟩
    obtain ⟨_, _, actionFree, available⟩ := (NativeTargetRecognition.recognize_record_iff ..).mp recognized
    rw [Term.actionFreeCheck_eq_erased] at actionFree
    exact ⟨formula, trace, checked, (ProbabilityTerm.actionFreeCheck_exact _).mp actionFree, available⟩
  · intro ⟨formula, trace, checked, actionFree, available⟩
    have target := trace.target_checks_of_check demand checked
    refine ⟨formula, trace, checked, (NativeTargetRecognition.recognize_record_iff ..).mpr
      ⟨target.1, target.2, ?_, available⟩⟩
    rw [Term.actionFreeCheck_eq_erased]
    exact (ProbabilityTerm.actionFreeCheck_exact _).mpr actionFree

end Thesis.Causality.NativeDemandEncoding
