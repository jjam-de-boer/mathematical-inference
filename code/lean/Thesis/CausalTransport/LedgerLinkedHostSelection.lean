import Thesis.CausalTransport.HostSafeMacroSelection

/-!
# Host-safe selection for fine models that fit one ledger

The original host component is compiled from each declared fine model.
The setting and readout maps are checked against the very plan whose
retained-law certificate is used by the selector. The same candidate macro
is installed in every host. Its visible signals, coupling link, and
extra joint observations remain explicit data of the installation.
-/

namespace Thesis.Causality.HostMacroInstallation.LedgerLinked

open Probability Probability.Distros FeedForwardSCM PartialAccessSCM CoupledSerialHost
open HostMacroInstallation ExactExperimentLedger CausalScaleSelection CausalAbstractionSynthesis

variable {fine : ObservedSignature.{0}} {ledger : ExactExperimentLedger.Ledger fine}
variable {I O V J P W E : Type} {firstWorlds nextWorlds : Nat}

/-- The guarantee ranges over the supplied fine models, each of which
must fit the same fine experiment ledger. -/
structure Family (ledger : ExactExperimentLedger.Ledger fine) where
  size : Nat
  nonempty : 0 < size
  model : Fin size → ExactModel fine
  fits : ∀ i, ledger.Fits (model i)

structure Original (family : Family ledger) (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) where
  face : SerialInterface I O V J P W E
  setting : I → HardIntervention fine
  readout : fine.Assignment → O
  signal : (i : Fin family.size) → (family.model i).latent.Assignment → V
  originalDefault : (i : Fin family.size) → (family.model i).latent.Assignment
  downstream : Component J P W
  downstreamUnits : Alphabet downstream.UnitState
  outsideDefault : E
  evidence : List (Entry (Test I O V J P W E firstWorlds nextWorlds))
  uniqueIds : (evidence.map Entry.id).Nodup

variable {family : Family ledger}

/-- There is no independent field from which a caller could substitute a
different original mechanism or latent law. -/
def Original.baseline (original : Original family I O V J P W E firstWorlds nextWorlds)
    (i : Fin family.size) : Baseline I O V J P W E firstWorlds nextWorlds :=
  let model := family.model i
  { face := original.face
    original := Component.ofModel model (original.signal i) original.setting original.readout
    downstream := original.downstream
    originalUnits := ⟨FiniteProduct.finiteWitness model.latent.count model.latent.Value model.latent.valueEnumeration
      model.latent.value_complete model.latent.valueDecidableEq, original.originalDefault i⟩
    downstreamUnits := original.downstreamUnits
    outsideDefault := original.outsideDefault
    evidence := original.evidence
    uniqueIds := original.uniqueIds }

variable {original : Original family I O V J P W E firstWorlds nextWorlds}

/-- The coupling contract can depend on the fine member, whose latent
alphabet need not be shared by other fine models. -/
structure Link (original : Original family I O V J P W E firstWorlds nextWorlds)
    (i : Fin family.size) (target : ExactModel coarse) where
  Carrier : Type
  alphabet : Alphabet Carrier
  oldUnit : Carrier → (family.model i).latent.Assignment
  newUnit : Carrier → target.latent.Assignment
  constraints : List (Entry (Run I O V J P W E firstWorlds nextWorlds))
  uniqueIds : (original.evidence.map Entry.id ++ constraints.map Entry.id).Nodup

structure Candidate (original : Original family I O V J P W E firstWorlds nextWorlds) where
  plan : ExactExperimentLedger.Plan ledger
  model : ExactModel plan.coarse
  setting : Option (I → HardIntervention plan.coarse)
  readout : plan.coarse.Assignment → O
  signal : Fin family.size → model.latent.Assignment → V
  link : (i : Fin family.size) → Link original i model

def Candidate.at (candidate : Candidate original) (setting : I → HardIntervention candidate.plan.coarse)
    (i : Fin family.size) : HostMacroInstallation.Choice ledger (original.baseline i) :=
  let link := candidate.link i
  ⟨candidate.plan, {
    model := candidate.model
    setting := setting
    readout := candidate.readout
    signal := candidate.signal i
    Link := link.Carrier
    links := link.alphabet
    oldUnit := link.oldUnit
    newUnit := link.newUnit
    constraints := link.constraints
    uniqueIds := link.uniqueIds }, none⟩

def Candidate.SettingsAgree (candidate : Candidate original)
    (setting : I → HardIntervention candidate.plan.coarse) : Prop :=
  ∀ input ∈ original.face.first.settings.labels.enumeration,
    candidate.plan.protocol.omega (original.setting input) = some (setting input)

def Candidate.SettingsRetained (candidate : Candidate original)
    (setting : I → HardIntervention candidate.plan.coarse) : Prop :=
  ∀ input ∈ original.face.first.settings.labels.enumeration, candidate.plan.Retains (setting input)

def Candidate.ReadoutAgrees (candidate : Candidate original) : Prop :=
  ∀ state ∈ fine.assignmentEnumeration,
    original.readout state = candidate.readout (candidate.plan.protocol.aggregation.assignmentMap state)

private instance (candidate : Candidate original) (setting : I → HardIntervention candidate.plan.coarse) :
    Decidable (candidate.SettingsAgree setting) := by
  letI := interventionDecidableEq candidate.plan.coarse
  unfold Candidate.SettingsAgree
  infer_instance

private instance (candidate : Candidate original) (setting : I → HardIntervention candidate.plan.coarse) :
    Decidable (candidate.SettingsRetained setting) := by
  unfold Candidate.SettingsRetained
  infer_instance

private instance (candidate : Candidate original) : Decidable candidate.ReadoutAgrees := by
  letI := original.face.first.outputs.labels.decidableEq
  unfold Candidate.ReadoutAgrees
  infer_instance

/-- The wrapper records both the setting/readout connection and the
existing native qualifications over the compiled installations. -/
structure Connected (candidate : Candidate original)
    (setting : I → HardIntervention candidate.plan.coarse) (workload : Workload fine)
    (tolerance : QProb) (tests : Suite I O V J P W E firstWorlds nextWorlds) : Prop where
  settings : candidate.SettingsAgree setting
  retained : candidate.SettingsRetained setting
  readouts : candidate.ReadoutAgrees
  hosts : ∀ i, HostMacroInstallation.Qualified (candidate.at setting i) workload tolerance tests true

def Qualified (candidate : Candidate original) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) : Prop :=
  ∃ setting, candidate.setting = some setting ∧ Connected candidate setting workload tolerance tests

/-- Recover the host certificates at the candidate's declared setting. -/
theorem Qualified.connection {candidate : Candidate original}
    {setting : I → HardIntervention candidate.plan.coarse} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds}
    (qualified : Qualified candidate workload tolerance tests) (declared : candidate.setting = some setting) :
    Connected candidate setting workload tolerance tests := by
  obtain ⟨other, present, proof⟩ := qualified
  have equal := Option.some.inj (declared.symm.trans present)
  cases equal
  exact proof

/-- Retention applies to the actual macro used in the host, at every
connected setting, for every fine member of the declared family. -/
theorem Connected.settingLaw {candidate : Candidate original}
    {setting : I → HardIntervention candidate.plan.coarse} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds}
    (connected : Connected candidate setting workload tolerance tests)
    (i : Fin family.size) (input : I) (event : Event candidate.plan.coarse.Assignment) :
    QProb.Equiv (candidate.model.interventionalValue (setting input).value event)
      ((family.model i).interventionalValue (original.setting input).value
        (event ∘ candidate.plan.protocol.aggregation.assignmentMap)) := by
  have allowed := original.face.first.settings.labels.enumeration_complete input
  obtain ⟨measurement, listed, action⟩ := connected.retained input allowed
  have matched : candidate.plan.protocol.omega (original.setting input) = some measurement.action := by
    rw [action]
    exact connected.settings input allowed
  have agreed := (connected.hosts i).macroModel.agrees (connected.hosts i).workloadOK.1
    (family.model i) (family.fits i) (original.setting input) measurement listed matched event
  simpa only [action] using agreed

theorem Connected.readoutAt {candidate : Candidate original}
    {setting : I → HardIntervention candidate.plan.coarse} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds}
    (connected : Connected candidate setting workload tolerance tests) (state : fine.Assignment) :
    original.readout state = candidate.readout (candidate.plan.protocol.aggregation.assignmentMap state) :=
  connected.readouts state (fine.assignmentEnumeration_complete state)

/-- In every compiled host the installation is feasible and all
installed laws satisfy the declared tests. Every compatible original law
has an extension retaining its full joint response law. -/
theorem Connected.replacement {candidate : Candidate original}
    {setting : I → HardIntervention candidate.plan.coarse} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds}
    (connected : Connected candidate setting workload tolerance tests) (i : Fin family.size) :
    let base := original.baseline i
    let install := (candidate.at setting i).install
    (∃ installed, install.ledger.Fits installed) ∧
    (∀ before : Host base.setup, base.ledger.Fits before →
      ∃ installed, install.ledger.Fits installed ∧
        (install.project installed).responseLaw.SameLaw before.responseLaw) ∧
    (∀ test ∈ tests, ∀ installed, install.ledger.Fits installed → Within tolerance (installed.change test)) :=
  ⟨(connected.hosts i).jointFeasible, (connected.hosts i).covers, (connected.hosts i).safe⟩

/-- Replay the coverage proof as an executable lift of any compatible
original population of the indicated fine member. -/
def Connected.lift {candidate : Candidate original}
    {setting : I → HardIntervention candidate.plan.coarse} {workload : Workload fine}
    {tolerance : QProb} {tests : Suite I O V J P W E firstWorlds nextWorlds}
    (connected : Connected candidate setting workload tolerance tests) (i : Fin family.size)
    (before : Host (original.baseline i).setup) (fits : (original.baseline i).ledger.Fits before) :
    let install := (candidate.at setting i).install
    {after : Host install.setup // install.ledger.Fits after ∧
      (install.project after).responseLaw.SameLaw before.responseLaw} :=
  (candidate.at setting i).install.liftOfCovers (connected.hosts i).covers before fits

inductive Failure (candidate : Candidate original) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) where
  | missingConnection (missing : candidate.setting = none)
  | settingMismatch (setting : I → HardIntervention candidate.plan.coarse)
      (declared : candidate.setting = some setting) (failed : ¬ candidate.SettingsAgree setting)
  | unretainedSetting (setting : I → HardIntervention candidate.plan.coarse)
      (declared : candidate.setting = some setting) (failed : ¬ candidate.SettingsRetained setting)
  | readoutMismatch (failed : ¬ candidate.ReadoutAgrees)
  | incompatibleHost (i : Fin family.size) (excluded : ¬ ∃ before, (original.baseline i).ledger.Fits before)
  | hostFailure (setting : I → HardIntervention candidate.plan.coarse)
      (declared : candidate.setting = some setting) (i : Fin family.size)
      (reason : HostMacroInstallation.Failure (candidate.at setting i) workload tolerance tests)

private inductive FamilyCheck (candidate : Candidate original)
    (setting : I → HardIntervention candidate.plan.coarse) (workload : Workload fine)
    (tolerance : QProb) (tests : Suite I O V J P W E firstWorlds nextWorlds)
    (members : List (Fin family.size)) where
  | pass (qualified : ∀ i ∈ members,
      HostMacroInstallation.Qualified (candidate.at setting i) workload tolerance tests true)
  | fail (reason : Failure candidate workload tolerance tests)
      (excluded : ¬ ∀ i ∈ members,
        HostMacroInstallation.Qualified (candidate.at setting i) workload tolerance tests true)

private def checkFamily (candidate : Candidate original) (setting : I → HardIntervention candidate.plan.coarse)
    (declared : candidate.setting = some setting) (workload : Workload fine)
    (tolerance : QProb) (tests : Suite I O V J P W E firstWorlds nextWorlds) :
    (members : List (Fin family.size)) → FamilyCheck candidate setting workload tolerance tests members
  | [] => .pass (fun _ member => False.elim (List.not_mem_nil member))
  | i :: rest =>
    let base := original.baseline i
    match base.ledger.checkReplacement tolerance [] with
    | .infeasible excluded =>
      .fail (.incompatibleHost i excluded) (fun qualified => by
        let accepted := qualified i (List.mem_cons_self ..)
        obtain ⟨joint, fits⟩ := accepted.jointFeasible
        exact excluded ⟨_, (candidate.at setting i).install.project_fits joint fits⟩)
    | .counterexample _ listed .. => False.elim (List.not_mem_nil listed)
    | .safe host fits .. =>
      match HostMacroInstallation.checkChoice (candidate.at setting i) workload tolerance tests
          (family.model i) (family.fits i) ⟨host, fits⟩ true with
      | .fail reason excluded => .fail (.hostFailure setting declared i reason)
          (fun qualified => excluded (qualified i (List.mem_cons_self ..)))
      | .pass accepted =>
        match checkFamily candidate setting declared workload tolerance tests rest with
        | .fail reason excluded => .fail reason (fun qualified => excluded (fun other member =>
            qualified other (List.mem_cons_of_mem _ member)))
        | .pass remaining => .pass (fun other member =>
            (List.mem_cons.mp member).elim (fun equal => equal ▸ accepted) (remaining other))

private inductive Check (candidate : Candidate original) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) where
  | pass (qualified : Qualified candidate workload tolerance tests)
  | fail (reason : Failure candidate workload tolerance tests)
      (excluded : ¬ Qualified candidate workload tolerance tests)

private def check (candidate : Candidate original) (workload : Workload fine) (tolerance : QProb)
    (tests : Suite I O V J P W E firstWorlds nextWorlds) : Check candidate workload tolerance tests :=
  match declared : candidate.setting with
  | none => .fail (.missingConnection declared) (fun ⟨_, present, _⟩ => by
      rw [declared] at present
      contradiction)
  | some setting =>
    if settings : candidate.SettingsAgree setting then
      if retained : candidate.SettingsRetained setting then
        if readouts : candidate.ReadoutAgrees then
          match checkFamily candidate setting declared workload tolerance tests (List.finRange family.size) with
          | .pass hosts => .pass ⟨setting, declared,
              ⟨settings, retained, readouts, fun i => hosts i (List.mem_finRange i)⟩⟩
          | .fail reason excluded => .fail reason (fun qualified => excluded (fun i _ =>
              (qualified.connection declared).hosts i))
        else .fail (.readoutMismatch readouts) (fun qualified => readouts (qualified.connection declared).readouts)
      else .fail (.unretainedSetting setting declared retained)
        (fun qualified => retained (qualified.connection declared).retained)
    else .fail (.settingMismatch setting declared settings)
      (fun qualified => settings (qualified.connection declared).settings)

inductive Selection (original : Original family I O V J P W E firstWorlds nextWorlds)
    (workload : Workload fine) (tolerance : QProb) (tests : Suite I O V J P W E firstWorlds nextWorlds)
    (candidates : List (Candidate original)) where
  | missingWorkloadExperiment (excluded : ¬ ledger.CoversWorkload workload)
  | noChoice (excluded : ∀ candidate ∈ candidates, ¬ Qualified candidate workload tolerance tests)
      (reason : ∀ candidate ∈ candidates, Failure candidate workload tolerance tests)
  | leastCost (winner : Candidate original) (listed : winner ∈ candidates)
      (qualified : Qualified winner workload tolerance tests)
      (least : ∀ other ∈ candidates, Qualified other workload tolerance tests → winner.plan.cost ≤ other.plan.cost)
      (reason : ∀ other ∈ candidates, other.plan.cost < winner.plan.cost → Failure other workload tolerance tests)

/-- Rank only the declared macro installations, and require each winner
to pass the same contract for every member of the declared fine family. -/
def select (original : Original family I O V J P W E firstWorlds nextWorlds)
    (workload : Workload fine) (tolerance : QProb) (tests : Suite I O V J P W E firstWorlds nextWorlds)
    (candidates : List (Candidate original)) : Selection original workload tolerance tests candidates :=
  if recorded : ledger.CoversWorkload workload then
    let run candidate := check candidate workload tolerance tests
    let decideCandidate candidate :=
      match run candidate with
      | .pass certificate => isTrue certificate
      | .fail _ excluded => isFalse excluded
    let diagnose candidate (excluded : ¬ Qualified candidate workload tolerance tests) :=
      match run candidate with
      | .pass certificate => False.elim (excluded certificate)
      | .fail reason _ => reason
    match selectBy (fun candidate => candidate.plan.cost) (fun candidate => Qualified candidate workload tolerance tests)
        decideCandidate candidates with
    | .none excluded => .noChoice excluded (fun candidate member => diagnose candidate (excluded candidate member))
    | .best winner listed qualified least =>
      .leastCost winner listed qualified least (fun other member cheaper =>
        diagnose other (fun accepted => (Nat.not_lt_of_ge (least other member accepted)) cheaper))
  else .missingWorkloadExperiment recorded

end Thesis.Causality.HostMacroInstallation.LedgerLinked
