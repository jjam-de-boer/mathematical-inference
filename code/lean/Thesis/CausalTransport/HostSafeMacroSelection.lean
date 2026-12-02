import Thesis.CausalTransport.HostMacroCoverage
import Thesis.CausalTransport.LedgerMacroRealization

/-!
# Least-cost executable installations

Select among a finite list of plans paired with particular executable
installations. A rejected installation does not rule out every possible
realization of the same plan. The common baseline is checked once, and
the winning installation must retain every compatible original joint law.
-/

namespace Thesis.Causality.HostMacroInstallation

open Probability Probability.Distros CausalScaleSelection ExactExperimentLedger CoupledSerialHost

variable {I O V J P W E : Type} {firstWorlds nextWorlds : Nat}
variable {base : Baseline I O V J P W E firstWorlds nextWorlds}
variable {fine : ObservedSignature.{0}} {ledger : ExactExperimentLedger.Ledger fine}

structure Choice (ledger : ExactExperimentLedger.Ledger fine)
    (base : Baseline I O V J P W E firstWorlds nextWorlds) where
  plan : ExactExperimentLedger.Plan ledger
  install : Installation base plan.coarse
  coverage : Option (CoverageCertificate install)

abbrev Suite (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) :=
  List (Test I O V J P W E firstWorlds nextWorlds)

/-- The default policy continues to require the caller's proof. Automatic
selection can also accept a coverage proof produced by the checker. -/
def CoverageAccepted (choice : Choice ledger base) (automatic : Bool) : Prop :=
  if automatic then choice.install.Covers else choice.coverage.isSome = true

/-- The macro returned by the installation and the one checked against
the plan's experimental laws are definitionally the same SCM. -/
structure Qualified (choice : Choice ledger base) (workload : Workload fine)
    (tolerance : QProb) (tests : Suite I O V J P W E firstWorlds nextWorlds)
    (automatic : Bool := false) : Prop where
  workloadOK : choice.plan.Accepted workload
  macroFits : choice.plan.MacroFits choice.install.model
  coverageOK : CoverageAccepted choice automatic
  jointFeasible : ∃ host, choice.install.ledger.Fits host
  safe : ∀ test ∈ tests, ∀ host, choice.install.ledger.Fits host → Within tolerance (host.change test)

def Qualified.macroModel {choice : Choice ledger base} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds} {automatic : Bool}
    (qualified : Qualified choice workload tolerance tests automatic) : choice.plan.MacroRealization :=
  ⟨choice.install.model, qualified.macroFits⟩

theorem Qualified.coverageSupplied {choice : Choice ledger base} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds}
    (qualified : Qualified choice workload tolerance tests) : choice.coverage.isSome = true :=
  qualified.coverageOK

theorem Qualified.covers {choice : Choice ledger base} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds} {automatic : Bool}
    (qualified : Qualified choice workload tolerance tests automatic) : choice.install.Covers := by
  cases automatic with
  | true => exact qualified.coverageOK
  | false =>
    cases supplied : choice.coverage with
    | none =>
      have present := qualified.coverageOK
      simp [CoverageAccepted, supplied] at present
    | some certificate => exact certificate.covers

inductive Failure (choice : Choice ledger base) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) where
  | evidence (reason : PlanFailure choice.plan workload)
  | macroInfeasible (excluded : ¬ Nonempty choice.plan.MacroRealization)
  | suppliedModelDoesNotFit (excluded : ¬ choice.plan.MacroFits choice.install.model)
  | missingCoverage (absent : choice.coverage = none)
  | uncovered (witness : CoverageFailure choice.install)
  | jointInfeasible (excluded : ¬ ∃ host, choice.install.ledger.Fits host)
  | unsafeTest (test : Test I O V J P W E firstWorlds nextWorlds) (listed : test ∈ tests)
      (host : Host choice.install.setup) (fits : choice.install.ledger.Fits host)
      (violates : ¬ Within tolerance (host.change test))

/-- A single candidate's qualification, including a proof of exclusion
and a native diagnostic when it fails. -/
inductive QualificationCheck (choice : Choice ledger base) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) (automatic : Bool) where
  | pass (certificate : Qualified choice workload tolerance tests automatic)
  | fail (reason : Failure choice workload tolerance tests)
      (excluded : ¬ Qualified choice workload tolerance tests automatic)

private def MacroCells (choice : Choice ledger base) : Prop :=
  ∀ measured ∈ choice.plan.specification.measurements,
    ∀ state ∈ choice.plan.coarse.assignmentEnumeration,
      let event := FiniteProbRecord.singletonEvent state
      QProb.Equiv (choice.install.model.interventionalValue measured.action.value event)
        (measured.law.probVal event)

private instance (choice : Choice ledger base) : Decidable (MacroCells choice) := by
  unfold MacroCells
  infer_instance

private theorem macroCells_iff (choice : Choice ledger base) :
    MacroCells choice ↔ choice.plan.MacroFits choice.install.model := by
  constructor
  · intro cells measurement listed
    exact FiniteProbRecord.probVal_extensional_of_singletons
      (choice.install.model.interventionalDist measurement.action.value) measurement.law
      choice.plan.coarse.assignmentEnumeration choice.plan.coarse.assignmentEnumeration_nodup
      choice.plan.coarse.assignmentEnumeration_complete (fun state =>
        cells measurement listed state (choice.plan.coarse.assignmentEnumeration_complete state))
  · intro fits measurement listed state _
    exact fits measurement listed (FiniteProbRecord.singletonEvent state)

/-- Share the candidate check with callers that already certified the
common evidence and constructed a compatible original population. -/
def checkChoice (choice : Choice ledger base) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) (source : ExactModel fine)
    (sourceFits : ledger.Fits source) (baseFits : ∃ host, base.ledger.Fits host)
    (automatic : Bool) : QualificationCheck choice workload tolerance tests automatic :=
  match choice.plan.check workload with
  | .fail reason excluded => .fail (.evidence reason) (fun accepted => excluded accepted.workloadOK)
  | .pass workloadOK =>
    if matchesCells : MacroCells choice then
      let verified (coverage : CoverageAccepted choice automatic) :
          QualificationCheck choice workload tolerance tests automatic :=
        match choice.install.ledger.checkReplacement tolerance tests with
        | .infeasible excluded => .fail (.jointInfeasible excluded) (fun accepted => excluded accepted.jointFeasible)
        | .safe host fits _ safe =>
          .pass ⟨workloadOK, (macroCells_iff choice).mp matchesCells, coverage, ⟨host, fits⟩, safe⟩
        | .counterexample test listed host fits violates _ =>
          .fail (.unsafeTest test listed host fits violates) (fun accepted => violates (accepted.safe test listed host fits))
      match supplied : choice.coverage with
      | some certificate => verified (by simp [CoverageAccepted, supplied, certificate.covers])
      | none =>
        if enabled : automatic = true then
          match choice.install.ledger.checkReplacement tolerance [] with
          | .infeasible excluded => .fail (.jointInfeasible excluded) (fun accepted => excluded accepted.jointFeasible)
          | .counterexample _ listed .. => False.elim (List.not_mem_nil listed)
          | .safe .. =>
            match choice.install.checkCoverage with
            | .incompatibleBaseline excludes => False.elim (excludes baseFits)
            | .covered certificate _ => verified (by simp [CoverageAccepted, enabled, certificate.covers])
            | .fails witness => .fail (.uncovered witness) (fun accepted => witness.refutes accepted.covers)
        else .fail (.missingCoverage supplied) (fun accepted => by
          have present := accepted.coverageOK
          simp [CoverageAccepted, enabled, supplied] at present)
    else
      let mismatch := fun fits => matchesCells ((macroCells_iff choice).mpr fits)
      -- A failure of the supplied model is a graph refutation only when
      -- complete forward synthesis also excludes every model.
      match choice.plan.checkMacro workloadOK.2.valid source
          (choice.plan.admissible_preserves_source workloadOK.1 source sourceFits) with
      | .realized _ => .fail (.suppliedModelDoesNotFit mismatch) (fun accepted =>
          mismatch accepted.macroFits)
      | .infeasible excluded => .fail (.macroInfeasible excluded) (fun accepted =>
          excluded ⟨accepted.macroModel⟩)

private def QualificationCheck.failure {choice : Choice ledger base} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds} {automatic : Bool}
    (result : QualificationCheck choice workload tolerance tests automatic)
    (excluded : ¬ Qualified choice workload tolerance tests automatic) : Failure choice workload tolerance tests :=
  match result with
  | .pass proved => False.elim (excluded proved)
  | .fail reason _ => reason

inductive Selection (ledger : ExactExperimentLedger.Ledger fine)
    (base : Baseline I O V J P W E firstWorlds nextWorlds)
    (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) (choices : List (Choice ledger base))
    (automatic : Bool := false) where
  | incompatibleFine (excluded : ¬ ∃ model, ledger.Fits model)
  | missingWorkloadExperiment (excluded : ¬ ledger.CoversWorkload workload)
  | incompatibleBaseline (excluded : ¬ ∃ host, base.ledger.Fits host)
  | noChoice (excluded : ∀ choice ∈ choices, ¬ Qualified choice workload tolerance tests automatic)
      (reason : ∀ choice ∈ choices, Failure choice workload tolerance tests)
  | leastCost (winner : Choice ledger base) (listed : winner ∈ choices)
      (qualified : Qualified winner workload tolerance tests automatic)
      (least : ∀ other ∈ choices, Qualified other workload tolerance tests automatic → winner.plan.cost ≤ other.plan.cost)
      (reason : ∀ other ∈ choices, other.plan.cost < winner.plan.cost → Failure other workload tolerance tests)

/-- Verify common fine evidence and baseline host feasibility before
ranking the supplied executable options. -/
def select (ledger : ExactExperimentLedger.Ledger fine)
    (base : Baseline I O V J P W E firstWorlds nextWorlds)
    (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) (choices : List (Choice ledger base))
    (automatic : Bool := false) :
    Selection ledger base workload tolerance tests choices automatic :=
  match ledger.check with
  | .incompatible excluded => .incompatibleFine excluded
  | .feasible source fits =>
    if recorded : ledger.CoversWorkload workload then
      match base.ledger.checkReplacement tolerance [] with
      | .infeasible excluded => .incompatibleBaseline excluded
      | .counterexample _ listed .. => False.elim (List.not_mem_nil listed)
      | .safe original originalFits _ _ =>
        let run choice := checkChoice choice workload tolerance tests source fits ⟨original, originalFits⟩ automatic
        let decideChoice choice :=
          match run choice with
          | .pass certificate => isTrue certificate
          | .fail _ excluded => isFalse excluded
        match selectBy (fun choice => choice.plan.cost) (fun choice => Qualified choice workload tolerance tests automatic)
            decideChoice choices with
        | .none excluded => .noChoice excluded (fun choice listed => (run choice).failure (excluded choice listed))
        | .best winner listed qualified least =>
          .leastCost winner listed qualified least (fun other member cheaper =>
            (run other).failure (fun accepted => (Nat.not_lt_of_ge (least other member accepted)) cheaper))
    else .missingWorkloadExperiment recorded

end Thesis.Causality.HostMacroInstallation
