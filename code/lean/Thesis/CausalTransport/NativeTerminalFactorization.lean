import Thesis.CausalTransport.NativeKernelReachability
import Thesis.CausalTransport.NativeStrictProductReduction

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping KernelReachKey FiniteRuleClosure KernelReachRules KernelReachCatalogue

/-!
# Terminal factors of a checked kernel trace

The productive projection bounds the number of live factors. The
literal-kernel closure tracks their origins through permutations, splits
and merges. A final factor can still contain an arbitrary expression:
its local history is retained and can be replayed after the literal
product prefix, in the same order and at the same demand.

The final correspondence concerns existence of an observationally
available exit. A projected product can print a different expression
from the original trace. Removing an empty-outcome factor can change
observational status at other references, so the correspondence does
not identify full target states in enclosing expressions.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

namespace FactorHistory

/-- Replace the remaining literal factors from left to right. The prefix
contains the final factors already replayed, and the untouched suffix
contains the remaining literal origins. Even when factors coincide,
their own witnesses are used at their original positions. -/
private def replayAfter (before : List (Term profiles)) :
    (histories : List (FactorHistory demand)) →
      RewriteTrace profiles
        (Term.strictProduct demand (before ++ histories.map (fun h => .kernel demand h.origin)))
        (Term.strictProduct demand (before ++ histories.map current))
  | [] => .nil _
  | first :: rest =>
    let tail := rest.map (fun h => Term.kernel demand h.origin)
    let step := Term.replayBlock demand before tail
      (source := [.kernel demand first.origin]) (target := [first.current])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) first.trace
    let following := replayAfter (before ++ [first.current]) rest
    (step.reindex (by simp only [tail, List.append_assoc, List.cons_append, List.nil_append, List.map_cons]) rfl).append
      (following.reindex rfl (by simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons]))

/-- The terminal factors form one checked trace when attached to a
witnessed literal product prefix. The prefix supplies the source
annotation and support even for the empty list. -/
def finish {current : Kernel S} (histories : List (FactorHistory demand))
    (initial : Witness (.product demand current (histories.map origin))) :
    RewriteTrace profiles (.kernel demand current) (Term.strictProduct demand (histories.map FactorHistory.current)) :=
  initial.trace.append ((replayAfter [] histories).reindex
    (by simp only [List.nil_append, KernelReachKey.target, literalTerms, List.map_map, Function.comp_def]) rfl)

theorem finish_checked {current : Kernel S} (histories : List (FactorHistory demand))
    (initial : Witness (.product demand current (histories.map origin))) :
    (finish histories initial).check demand = true :=
  (initial.trace.check_append _ _).trans initial.checked

end FactorHistory

namespace RewriteTrace

/-- Extract the productive final factors without requiring literal
endpoints. Each terminal history uses at most the original trace length.
Histories consumed before the terminal list are discharged by
literal-to-literal completeness of the same closed table. -/
theorem terminalFactors {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (productive : (Term.kernel demand current).productive = true)
    {table : Table (Witness (profiles := profiles))} (closed : Closed (rules profiles) table) :
    ∃ histories : List (FactorHistory demand),
      histories.map FactorHistory.current = last.strictFactors.filter Term.productive ∧
      (∀ history ∈ histories, history.trace.length ≤ trace.length) ∧
      present table (.product demand current (histories.map FactorHistory.origin)) = true := by
  have supported := (trace.check_iff_first demand |>.mp checked).2
  let start := FactorHistory.start current supported
  have origins : ∀ term ∈ (Term.kernel demand current).strictFactors, HasKernelOrigin demand term := by
    intro term member
    have same := List.mem_singleton.mp member
    exact same.symm ▸ HasKernelOrigin.ofKernel current supported
  have weight : (((Term.kernel demand current).strictFactors.map Term.outcomeWeight).sum : Int) ≤ S.count := by
    simpa only [Term.strictFactors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      using (Term.outcomeWeight_kernel_bounds demand current).2
  have projected := trace.countedProductProjection checked origins weight
  change CountedProductRun demand trace.length ([.kernel demand current].filter Term.productive) _ at projected
  rw [List.filter_cons_of_pos productive, List.filter_nil] at projected
  obtain ⟨histories, lastEq, bounded, initial⟩ :=
    projected.factorize (relation := fun a b => present table (.literal demand a b) = true) 0 [start] rfl
      (fun h member => by
        rw [List.mem_singleton.mp member]
        exact Nat.le_refl 0)
      (fun _ _ proof accepted _ => closed_of_trace closed _ _ proof accepted)
  have self := closeZero closed (reflexive_mem demand current supported) rfl
  have entered := closeOne closed (startProduct_mem demand current (productive_has_width productive)) rfl self
  exact ⟨histories, lastEq, fun h member => Nat.zero_add trace.length ▸ bounded h member,
    initial.closed closed current entered⟩

end RewriteTrace

/-- At a fixed demand and observed reference, a recognized observational
exit exists exactly when the source has empty outcome, or a witnessed
literal product prefix has one observationally usable history per
factor. The empty-outcome witness uses the checked unit trace. -/
theorem recognizedTrace_iff_terminalFactors (current : Kernel S)
    (wellFormed : NodeSet.Disjoint current.action current.condition)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment)
    {table : Table (Witness (profiles := profiles))} (closed : Closed (rules profiles) table) :
    (∃ formula : Term profiles, ∃ trace : RewriteTrace profiles (.kernel demand current) formula,
      trace.check demand = true ∧ NativeTargetRecognition.recognize record.support demand reference formula = true) ↔
    (Term.kernel demand current).productive = false ∨
      ∃ histories : List (FactorHistory demand),
        present table (.product demand current (histories.map FactorHistory.origin)) = true ∧
        ∀ history ∈ histories, history.current.ObservationallyUsable record reference := by
  have recognize {formula : Term profiles} (trace : RewriteTrace profiles (.kernel demand current) formula)
      (checked : trace.check demand = true) (usable : formula.ObservationallyUsable record reference) :
      NativeTargetRecognition.recognize record.support demand reference formula = true := by
    have target := trace.target_checks_of_check demand checked
    apply (NativeTargetRecognition.recognize_record_iff ..).mpr
    refine ⟨target.1, target.2, ?_, usable.2⟩
    rw [Term.actionFreeCheck_eq_erased]
    exact (ProbabilityTerm.actionFreeCheck_exact _).mpr usable.1
  constructor
  · intro ⟨formula, trace, checked, recognized⟩
    cases productive : (Term.kernel demand current).productive with
    | false => exact Or.inl rfl
    | true =>
      obtain ⟨histories, final, _, initial⟩ := trace.terminalFactors checked productive closed
      obtain ⟨_, _, actionFree, available⟩ := (NativeTargetRecognition.recognize_record_iff ..).mp recognized
      rw [Term.actionFreeCheck_eq_erased] at actionFree
      have usable : formula.ObservationallyUsable record reference :=
        ⟨(ProbabilityTerm.actionFreeCheck_exact _).mp actionFree, available⟩
      refine Or.inr ⟨histories, initial, fun history member => ?_⟩
      have retained := List.mem_map_of_mem (f := FactorHistory.current) member
      rw [final] at retained
      exact formula.observationallyUsable_factors record reference usable _ (List.mem_filter.mp retained).1
  · rintro (empty | ⟨histories, available, historiesUsable⟩)
    · have usable := Term.observationallyUsable_strictProduct record reference demand []
        (fun _ member => False.elim (List.not_mem_nil member))
      obtain ⟨outcome, action, condition⟩ := current
      have noOutcome : outcome = NodeSet.empty := Term.empty_outcome_of_not_productive _ _ empty
      subst outcome
      let trace := emptyKernelToUnit action condition wellFormed supported
      have checked := (trace.check_iff_first demand).mpr
        ⟨Term.checkAnnotations_encode profiles (.kernel _) demand, supported⟩
      exact ⟨_, trace, checked, recognize trace checked usable⟩
    · cases found : lookup (.product demand current (histories.map FactorHistory.origin)) table with
      | none =>
        rw [present, found] at available
        cases available
      | some initial =>
        let trace := FactorHistory.finish histories initial
        have checked := FactorHistory.finish_checked histories initial
        have usable := Term.observationallyUsable_strictProduct record reference demand
          (histories.map FactorHistory.current) (fun factor member => by
            obtain ⟨history, listed, same⟩ := List.mem_map.mp member
            exact same ▸ historiesUsable history listed)
        exact ⟨_, trace, checked, recognize trace checked usable⟩

end Thesis.Causality.NativeDemandEncoding
