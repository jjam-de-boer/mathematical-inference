import Thesis.CausalTransport.NativeKernelReachabilityKeys
import Thesis.CausalTransport.NativeTargetRecognition

/-!
# Keys and witnesses for terminal summary search

The key is a source kernel and a finite support state. A table entry
retains the actual terminal term and a supporting checked trace. State
equality compares all coordinates through the finite reference tables.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalSummaryKeys

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding NativeTargetRecognition

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

private theorem all_native_exact (left right : NativeStatus profiles) :
    allNeeded profiles (fun _ _ => true) (fun index reference =>
      decide (left index reference = right index reference)) = true ↔ left = right := by
  constructor
  · intro accepted
    funext index reference
    exact of_decide_eq_true ((allNeeded_exact ..).mp accepted index reference rfl)
  · intro same
    subst right
    exact (allNeeded_exact ..).mpr (fun _ _ _ => decide_eq_true rfl)

private theorem all_observational_exact (left right : S.Assignment → ProbabilityResult.Status) :
    S.assignmentEnumeration.all (fun reference => decide (left reference = right reference)) = true ↔ left = right := by
  constructor
  · intro accepted
    funext reference
    exact of_decide_eq_true (List.all_eq_true.mp accepted reference (S.assignmentEnumeration_complete reference))
  · intro same
    subst right
    exact List.all_eq_true.mpr (fun _ _ => decide_eq_true rfl)

/-- Every field of the exact recognizer state contributes to equality.
The observational statuses are scanned even at references outside the
native demand. No term, proof or probability value enters the key. -/
def stateEqual (left right : State profiles) : Bool :=
  demandEqual profiles left.demand right.demand &&
    (allNeeded profiles (fun _ _ => true) (fun index reference => decide (left.native index reference = right.native index reference)) &&
      (S.assignmentEnumeration.all (fun reference => decide (left.observational reference = right.observational reference)) &&
        (decide (left.coherent = right.coherent) && decide (left.actionFree = right.actionFree))))

theorem stateEqual_exact (left right : State profiles) : stateEqual left right = true ↔ left = right := by
  cases left
  cases right
  simp only [stateEqual, Bool.and_eq_true_iff, demandEqual_exact, all_native_exact, all_observational_exact,
    decide_eq_true_eq, State.mk.injEq]

local instance : DecidableEq (State profiles) := fun left right =>
  decidable_of_iff (stateEqual left right = true) (stateEqual_exact left right)

/-- The terminal state's demand already records the requested mask. The
fixed graph, profile family and observational pattern are parameters of
the table, so they do not have to be repeated in every key. -/
structure Key (profiles : List (NativeTemplateInstance P)) where
  source : Kernel S
  terminal : State profiles
  deriving DecidableEq

def catalogue (profiles : List (NativeTemplateInstance P)) : List (Key profiles) :=
  (Symbol.kernels S).flatMap fun source => (State.enumeration profiles).map (Key.mk source)

theorem mem_catalogue (key : Key profiles) : key ∈ catalogue profiles := by
  cases key with
  | mk source terminal =>
    exact List.mem_flatMap.mpr ⟨source, Symbol.mem_kernels _ _,
      List.mem_map_of_mem (State.mem_enumeration terminal)⟩

/-- A summary table entry must supply an actual term and a checked trace
from the indicated literal. A state by itself cannot certify a formula. -/
structure Witness (pattern : S.Assignment → Bool) (key : Key profiles) where
  term : Term profiles
  trace : RewriteTrace profiles (.kernel key.terminal.demand key.source) term
  checked : trace.check key.terminal.demand = true
  terminal_exact : summarize pattern term = key.terminal

def witnessOfTrace (pattern : S.Assignment → Bool) {demand : Demand profiles}
    {current : Kernel S} {target : Term profiles} (trace : RewriteTrace profiles (.kernel demand current) target)
    (checked : trace.check demand = true) : Witness pattern ⟨current, summarize pattern target⟩ := by
  have annotations := (trace.target_checks_of_check demand checked).1
  have actual := (congrArg Term.demand ((Term.checkAnnotations_exact ..).mp annotations)).symm
  rw [Term.demand_encode] at actual
  have requested := (demand_summarize pattern target).trans actual
  let rebuilt := trace.reindex (congrArg (fun d => Term.kernel d current) requested.symm) rfl
  refine ⟨target, rebuilt, ?_, rfl⟩
  rw [RewriteTrace.check_reindex, requested]
  exact checked

theorem accepts_witness (pattern : S.Assignment → Bool) (key : Key profiles)
    (witness : Witness pattern key) (reference : S.Assignment) :
    key.terminal.accepts key.terminal.demand reference =
      recognize pattern key.terminal.demand reference witness.term := by
  unfold recognize
  rw [witness.terminal_exact]

end Thesis.Causality.NativeDemandEncoding.TerminalSummaryKeys
