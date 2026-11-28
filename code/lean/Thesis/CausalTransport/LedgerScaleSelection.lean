import Thesis.CausalTransport.SharedEvidenceAbstraction

/-!
# Least-cost scales from a common ledger

Source feasibility is checked once, before projecting evidence. A required
fine experiment must have its own ledger entry, even when an entailment
certificate allows other unrecorded interventions into a derived inverse
problem. The old selector then compares the exact sharp widths on the
derived specifications.
-/

namespace Thesis.Causality.ExactExperimentLedger

open CausalScaleSelection

variable {fine : ObservedSignature.{0}} {ledger : Ledger fine}

def Plan.Admissible (plan : Plan ledger) : Prop :=
  match plan.derive with
  | .derived _ => True
  | _ => False

theorem Plan.admissible_preserves_source (plan : Plan ledger) (admissible : plan.Admissible) :
    ∀ model, ledger.Fits model → plan.specification.Fits model := by
  unfold Plan.Admissible at admissible
  cases built : plan.derive with
  | derived preserves => exact preserves
  | conflict _ => simp only [built] at admissible
  | unrecorded _ _ => simp only [built] at admissible

private def Plan.admit (plan : Plan ledger) : Option (Candidate fine) :=
  match plan.derive with
  | .derived _ => some plan.candidate
  | _ => none

def admittedCandidates (plans : List (Plan ledger)) : List (Candidate fine) :=
  plans.filterMap Plan.admit

theorem admittedCandidates_iff (plans : List (Plan ledger)) (candidate : Candidate fine) :
    candidate ∈ admittedCandidates plans ↔
      ∃ plan ∈ plans, plan.Admissible ∧ plan.candidate = candidate := by
  rw [admittedCandidates, List.mem_filterMap]
  constructor
  · rintro ⟨plan, listed, admitted⟩
    refine ⟨plan, listed, ?_⟩
    unfold Plan.admit at admitted
    unfold Plan.Admissible
    cases built : plan.derive with
    | derived _ =>
      simp only [built] at admitted ⊢
      exact ⟨True.intro, Option.some.inj admitted⟩
    | conflict _ => simp only [built] at admitted; contradiction
    | unrecorded _ _ => simp only [built] at admitted; contradiction
  · rintro ⟨plan, listed, admissible, same⟩
    refine ⟨plan, listed, ?_⟩
    unfold Plan.admit
    unfold Plan.Admissible at admissible
    cases built : plan.derive with
    | derived _ => simp only [built]; exact congrArg some same
    | conflict _ => simp only [built] at admissible
    | unrecorded _ _ => simp only [built] at admissible

def Ledger.CoversWorkload (ledger : Ledger fine) (workload : Workload fine) : Prop :=
  ∀ action ∈ workload.requiredExperiments, ledger.Recorded action

instance (ledger : Ledger fine) (workload : Workload fine) :
    Decidable (ledger.CoversWorkload workload) := by
  unfold Ledger.CoversWorkload
  infer_instance

/-- The winning candidate must pass both provenance and the existing
coverage, compatibility and width checks. -/
def Plan.Accepted (plan : Plan ledger) (workload : Workload fine) : Prop :=
  plan.Admissible ∧ plan.candidate.Accepted workload

inductive Comparison (ledger : Ledger fine) (workload : Workload fine)
    (plans : List (Plan ledger)) where
  | incompatibleSource (excluded : ¬ ∃ model, ledger.Fits model)
  | missingSourceExperiment (missing : ¬ ledger.CoversWorkload workload)
  | noScale (model : ExactModel fine) (fits : ledger.Fits model)
      (excluded : ∀ plan ∈ plans, ¬ plan.Accepted workload)
  | leastCost (winner : Candidate fine) (accepted : winner.Accepted workload)
      (origin : ∃ plan ∈ plans, plan.Accepted workload ∧ plan.candidate = winner)
      (preservesSource : ∀ model, ledger.Fits model → winner.specification.Fits model)
      (sourceModel : ExactModel fine) (fitsSource : ledger.Fits sourceModel)
      (least : ∀ other ∈ plans, other.Accepted workload → winner.cost ≤ other.cost)

/-- Select a winning scale against one feasible source record. The
original selector checks the information retained by each derived plan. -/
def Ledger.compareScales (ledger : Ledger fine) (workload : Workload fine) (plans : List (Plan ledger)) :
    Comparison ledger workload plans :=
  match ledger.check with
  | .incompatible excluded => .incompatibleSource excluded
  | .feasible model fits =>
    if recorded : ledger.CoversWorkload workload then
      match CausalScaleSelection.select workload (admittedCandidates plans) with
      | .none excluded => .noScale model fits (fun plan listed accepted =>
        excluded plan.candidate ((admittedCandidates_iff _ _).mpr
          ⟨plan, listed, accepted.1, rfl⟩) accepted.2)
      | .best winner listed accepted least => .leastCost winner accepted (by
          obtain ⟨plan, member, admissible, same⟩ := (admittedCandidates_iff _ _).mp listed
          exact ⟨plan, member, ⟨admissible, same.symm ▸ accepted⟩, same⟩)
          (by
            obtain ⟨plan, _, admissible, same⟩ := (admittedCandidates_iff _ _).mp listed
            exact same ▸ plan.admissible_preserves_source admissible)
          model fits (fun other member accepted =>
            least other.candidate ((admittedCandidates_iff _ _).mpr
              ⟨other, member, accepted.1, rfl⟩) accepted.2)
    else .missingSourceExperiment recorded

end Thesis.Causality.ExactExperimentLedger
