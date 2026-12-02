import Thesis.CausalTransport.LedgerScaleSelection
import Thesis.CausalTransport.CausalAbstractionSynthesis

/-!
# Executable coarse models from retained experimental laws

The inverse workload tests constrain fine SCMs. This additional check
solves the forward realization problem on the declared coarse signature.
Its intervention domain includes every fine representative of a retained
law, including representatives separately entailed by the ledger. An
optional coarse setting with no retained law contributes no equation.
-/

namespace Thesis.Causality.ExactExperimentLedger

open Probability Probability.Distros CausalAbstractionInverse CausalScaleSelection
open CausalAbstractionSynthesis (Protocol interventionDecidableEq)

variable {fine : ObservedSignature.{0}} {ledger : Ledger fine}

/-- The macro SCM generates every retained joint law at its own setting. -/
def Plan.MacroFits (plan : Plan ledger) (model : ExactModel plan.coarse) : Prop :=
  ∀ measured ∈ plan.specification.measurements, ∀ event : Event plan.coarse.Assignment,
    QProb.Equiv (model.interventionalValue measured.action.value event) (measured.law.probVal event)

structure Plan.MacroRealization (plan : Plan ledger) where
  model : ExactModel plan.coarse
  fits : plan.MacroFits model

/-- The same coarse model agrees with all compatible fine SCMs at every
fine representative of a retained setting. -/
theorem Plan.MacroRealization.agrees {plan : Plan ledger} (witness : plan.MacroRealization)
    (admissible : plan.Admissible) (source : ExactModel fine) (fits : ledger.Fits source)
    (action : HardIntervention fine) (measurement : Measurement plan.coarse)
    (listed : measurement ∈ plan.specification.measurements)
    (mapped : plan.protocol.omega action = some measurement.action)
    (event : Event plan.coarse.Assignment) :
    QProb.Equiv (witness.model.interventionalValue measurement.action.value event)
      (source.interventionalValue action.value (event ∘ plan.protocol.aggregation.assignmentMap)) :=
  QProb.equiv_trans (witness.fits measurement listed event)
    (QProb.equiv_symm (plan.admissible_preserves_source admissible source fits (action, measurement)
      ((plan.specification.comparison_iff _ _).mpr ⟨listed, mapped⟩) event))

/-- The plan supplies an experimental law at this exact macro setting. -/
def Plan.Retains (plan : Plan ledger) (target : HardIntervention plan.coarse) : Prop :=
  ∃ measured ∈ plan.specification.measurements, measured.action = target

instance (plan : Plan ledger) (target : HardIntervention plan.coarse) :
    Decidable (plan.Retains target) := by
  unfold Plan.Retains
  infer_instance

/-- Reuse forward synthesis with its domain restricted to the retained
measurements, so a witness fine model cannot supply extra numerical rows. -/
private def Plan.forward (plan : Plan ledger) (source : ExactModel fine) :
    CausalAbstractionSynthesis.Specification fine plan.coarse where
  toProtocol :=
    { plan.protocol with
      omega := fun action =>
        match plan.protocol.omega action with
        | none => none
        | some target => if plan.Retains target then some target else none }
  microModel := source

private theorem Plan.forward_omega (plan : Plan ledger) (source : ExactModel fine)
    (action : HardIntervention fine) (target : HardIntervention plan.coarse) :
    (plan.forward source).omega action = some target ↔
      plan.protocol.omega action = some target ∧ plan.Retains target := by
  cases mapped : plan.protocol.omega action with
  | none => simp [Plan.forward, mapped]
  | some mappedTarget =>
    by_cases found : plan.Retains mappedTarget
    · constructor
      · intro same
        have targets : mappedTarget = target := by simpa [Plan.forward, mapped, found] using same
        exact ⟨congrArg some targets, targets ▸ found⟩
      · rintro ⟨same, _⟩
        simpa [Plan.forward, mapped, found] using same
    · constructor
      · intro impossible
        simp [Plan.forward, mapped, found] at impossible
      · rintro ⟨same, retained⟩
        exact False.elim (found ((Option.some.inj same).symm ▸ retained))

private theorem Plan.forward_valid (plan : Plan ledger) (valid : plan.specification.Valid)
    (source : ExactModel fine) : (plan.forward source).Valid := by
  have retained action (required : action ∈ plan.protocol.required) : plan.Retains action :=
    valid.2.1 action required
  refine ⟨valid.1.1, (plan.forward_omega source _ _).mpr
    ⟨valid.1.2.1, retained _ valid.1.1⟩, ?_, ?_⟩
  · intro pair listed state stateListed forces
    have mapped := ((plan.forward_omega source pair.1 pair.2).mp
      ((plan.forward source).comparison_iff _ _ |>.mp listed)).1
    exact valid.1.2.2.1 pair (plan.protocol.comparison_iff _ _ |>.mpr mapped) state stateListed forces
  · intro action required
    obtain ⟨pair, listed, same⟩ := valid.1.2.2.2 action required
    have mapped := (plan.protocol.comparison_iff _ _).mp listed
    exact ⟨pair, ((plan.forward source).comparison_iff _ _).mpr
      ((plan.forward_omega source _ _).mpr ⟨mapped, same.symm ▸ retained action required⟩), same⟩

private theorem Plan.forward_fits_iff (plan : Plan ledger) (valid : plan.specification.Valid)
    (source : ExactModel fine) (sourceFits : plan.specification.Fits source)
    (witness : ExactModel plan.coarse) : (plan.forward source).Fits witness ↔ plan.MacroFits witness := by
  constructor
  · intro forward measurement listed event
    obtain ⟨pair, compared, same⟩ := valid.2.2 measurement listed
    have representative := ((plan.protocol.comparison_iff _ _).mp compared).trans (congrArg some same)
    have mapped := (plan.forward_omega source pair.1 measurement.action).mpr
      ⟨representative, ⟨measurement, listed, rfl⟩⟩
    exact QProb.equiv_trans (forward _ _ mapped event)
      (sourceFits (pair.1, measurement)
        ((plan.specification.comparison_iff _ _).mpr ⟨listed, representative⟩) event)
  · intro fits action target mapped event
    obtain ⟨rep, measurement, listed, same⟩ := (plan.forward_omega source _ _).mp mapped
    subst target
    exact QProb.equiv_trans (fits measurement listed event)
      (QProb.equiv_symm (sourceFits (action, measurement)
        ((plan.specification.comparison_iff _ _).mpr ⟨listed, rep⟩) event))

inductive Plan.MacroCheck (plan : Plan ledger) where
  | realized (witness : plan.MacroRealization)
  | infeasible (excluded : ¬ Nonempty plan.MacroRealization)

/-- Check the declared directed signature with arbitrary finite shared
latent dependence, as in the existing forward synthesis. -/
def Plan.checkMacro (plan : Plan ledger) (valid : plan.specification.Valid)
    (source : ExactModel fine) (sourceFits : plan.specification.Fits source) : plan.MacroCheck :=
  let forward := plan.forward source
  match forward.problem.solveZeroSupport with
  | .ok law =>
    let solution : forward.Solution := ⟨plan.forward_valid valid source, law⟩
    .realized ⟨solution.macroModel, (plan.forward_fits_iff valid source sourceFits _).mp solution.fits⟩
  | .error excluded => .infeasible (by
    rintro ⟨witness⟩
    let law : Distro (SharedResponse.Table plan.coarse) := ⟨SharedResponse.lawOf plan.coarse witness.model⟩
    have fits := (plan.forward_fits_iff valid source sourceFits _).mpr witness.fits
    apply excluded
    exact ⟨forward.problem.completeLaw law (fun atom _ _ =>
      SharedResponse.enumeration_complete plan.coarse atom.1)
      ((forward.moments_iff_responseFits law).mpr (forward.responseFits_of_fits witness.model fits))⟩)

def Plan.RealizablyAccepted (plan : Plan ledger) (workload : Workload fine) : Prop :=
  plan.Accepted workload ∧ Nonempty plan.MacroRealization

inductive RealizableFailure (plan : Plan ledger) (workload : Workload fine) where
  | evidence (reason : PlanFailure plan workload)
  | macroInfeasible (excluded : ¬ Nonempty plan.MacroRealization)

private inductive RealizableCheck (plan : Plan ledger) (workload : Workload fine) where
  | pass (accepted : plan.Accepted workload) (witness : plan.MacroRealization)
  | fail (reason : RealizableFailure plan workload) (excluded : ¬ plan.RealizablyAccepted workload)

private def Plan.checkRealizable (plan : Plan ledger) (workload : Workload fine)
    (source : ExactModel fine) (sourceFits : ledger.Fits source) : RealizableCheck plan workload :=
  match plan.check workload with
  | .fail reason excluded => .fail (.evidence reason) (fun claimed => excluded claimed.1)
  | .pass accepted =>
    match plan.checkMacro accepted.2.valid source
        (plan.admissible_preserves_source accepted.1 source sourceFits) with
    | .realized witness => .pass accepted witness
    | .infeasible excluded => .fail (.macroInfeasible excluded) (fun claimed => excluded claimed.2)

private def RealizableCheck.rejection {plan : Plan ledger} {workload : Workload fine}
    (check : RealizableCheck plan workload) (excluded : ¬ plan.RealizablyAccepted workload) :
    RealizableFailure plan workload :=
  match check with
  | .pass accepted witness => False.elim (excluded ⟨accepted, ⟨witness⟩⟩)
  | .fail reason _ => reason

inductive RealizableComparison (ledger : Ledger fine) (workload : Workload fine)
    (plans : List (Plan ledger)) where
  | incompatibleSource (excluded : ¬ ∃ model, ledger.Fits model)
  | missingSourceExperiment (missing : ¬ ledger.CoversWorkload workload)
  | noScale (source : ExactModel fine) (fitsSource : ledger.Fits source)
      (excluded : ∀ plan ∈ plans, ¬ plan.RealizablyAccepted workload)
      (diagnose : ∀ plan ∈ plans, RealizableFailure plan workload)
  | leastCost (winner : Plan ledger) (listed : winner ∈ plans) (accepted : winner.Accepted workload)
      (witness : winner.MacroRealization) (source : ExactModel fine) (fitsSource : ledger.Fits source)
      (least : ∀ other ∈ plans, other.RealizablyAccepted workload → winner.cost ≤ other.cost)
      (diagnoseCheaper : ∀ other ∈ plans, other.cost < winner.cost → RealizableFailure other workload)

/-- In executable mode a candidate needs both the ordinary evidence and
workload certificate and a coarse SCM. The original selector remains
available when the client only needs fine-query bounds. -/
def Ledger.compareRealizableScales (ledger : Ledger fine) (workload : Workload fine)
    (plans : List (Plan ledger)) : RealizableComparison ledger workload plans :=
  match ledger.check with
  | .incompatible excluded => .incompatibleSource excluded
  | .feasible source fits =>
    if recorded : ledger.CoversWorkload workload then
      let inspect plan := Plan.checkRealizable plan workload source fits
      let decidePlan plan :=
        match inspect plan with
        | .pass accepted witness => isTrue (show plan.RealizablyAccepted workload from ⟨accepted, ⟨witness⟩⟩)
        | .fail _ excluded => isFalse excluded
      match selectBy Plan.cost (fun plan => plan.RealizablyAccepted workload) decidePlan plans with
      | .none excluded => .noScale source fits excluded
          (fun plan listed => (inspect plan).rejection (excluded plan listed))
      | .best winner listed accepted least =>
        match inspect winner with
        | .fail _ excluded => False.elim (excluded accepted)
        | .pass workloadOK witness => .leastCost winner listed workloadOK witness source fits least
            (fun other member cheaper => (inspect other).rejection
              (fun qualifies => (Nat.not_lt_of_ge (least other member qualifies)) cheaper))
    else .missingSourceExperiment recorded

end Thesis.Causality.ExactExperimentLedger
