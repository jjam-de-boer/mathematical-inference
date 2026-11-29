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

/-- Distinguish a failed projection of the ledger from a failed
coverage, compatibility or query test on a successfully derived scale. -/
inductive PlanFailure (plan : Plan ledger) (workload : Workload fine) where
  | conflictingLaws (different : ¬ plan.Agrees)
  | missingEntailment (missing : ¬ plan.RecordsRepresentatives) (noCertificate : plan.unrecorded = none)
  | workloadFailure (reason : CandidateFailure plan.candidate workload)

inductive PlanCheck (plan : Plan ledger) (workload : Workload fine) where
  | pass (accepted : plan.Accepted workload)
  | fail (failure : PlanFailure plan workload) (excluded : ¬ plan.Accepted workload)

def Plan.check (plan : Plan ledger) (workload : Workload fine) : PlanCheck plan workload :=
  match built : plan.derive with
  | .conflict different => .fail (.conflictingLaws different) (by
    intro accepted
    have admissible := accepted.1
    simp only [Plan.Admissible, built] at admissible)
  | .unrecorded missing noCertificate => .fail (.missingEntailment missing noCertificate) (by
    intro accepted
    have admissible := accepted.1
    simp only [Plan.Admissible, built] at admissible)
  | .derived _ =>
    match plan.candidate.check workload with
    | .pass accepted => .pass ⟨by simp only [Plan.Admissible, built], accepted⟩
    | .fail reason => .fail (.workloadFailure reason) (fun accepted => reason.excludes accepted.2)

/-- Materialize a concrete reason only when a client requests one. -/
def Plan.rejection (plan : Plan ledger) (workload : Workload fine) (excluded : ¬ plan.Accepted workload) :
    PlanFailure plan workload :=
  match plan.check workload with
  | .pass accepted => False.elim (excluded accepted)
  | .fail failure _ => failure

inductive Comparison (ledger : Ledger fine) (workload : Workload fine)
    (plans : List (Plan ledger)) where
  | incompatibleSource (excluded : ¬ ∃ model, ledger.Fits model)
  | missingSourceExperiment (missing : ¬ ledger.CoversWorkload workload)
  | noScale (model : ExactModel fine) (fits : ledger.Fits model)
      (excluded : ∀ plan ∈ plans, ¬ plan.Accepted workload)
      (diagnose : ∀ plan ∈ plans, PlanFailure plan workload)
  | leastCost (winner : Plan ledger) (listed : winner ∈ plans) (accepted : winner.Accepted workload)
      (preservesSource : ∀ model, ledger.Fits model → winner.specification.Fits model)
      (sourceModel : ExactModel fine) (fitsSource : ledger.Fits sourceModel)
      (least : ∀ other ∈ plans, other.Accepted workload → winner.cost ≤ other.cost)
      (diagnoseCheaper : ∀ other ∈ plans, other.cost < winner.cost → PlanFailure other workload)

/-- Select a winning scale against one feasible source record. The
same cost selector works directly on plans, so the returned winner
retains its provenance. Each cheaper rejection has a checked reason. -/
def Ledger.compareScales (ledger : Ledger fine) (workload : Workload fine) (plans : List (Plan ledger)) :
    Comparison ledger workload plans :=
  match ledger.check with
  | .incompatible excluded => .incompatibleSource excluded
  | .feasible model fits =>
    if recorded : ledger.CoversWorkload workload then
      let check plan :=
        match Plan.check plan workload with
        | .pass accepted => isTrue accepted
        | .fail _ excluded => isFalse excluded
      match selectBy Plan.cost (fun plan => plan.Accepted workload) check plans with
      | .none excluded => .noScale model fits excluded
          (fun plan listed => plan.rejection workload (excluded plan listed))
      | .best winner listed accepted least => .leastCost winner listed accepted
          (winner.admissible_preserves_source accepted.1) model fits least
          (fun other member cheaper => other.rejection workload
            (fun qualifies => (Nat.not_lt_of_ge (least other member qualifies)) cheaper))
    else .missingSourceExperiment recorded

end Thesis.Causality.ExactExperimentLedger
