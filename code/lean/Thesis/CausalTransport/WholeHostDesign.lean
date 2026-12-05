import Thesis.CausalTransport.WholeHostConditioning
import Thesis.CausalTransport.CausalScaleSelection
import Thesis.Probability.Distros.RationalHostDesign

/-!
# Pre-installation measurements for whole-class macro synthesis

Each feasible reading vector consists of exact probabilities of all
categories of the declared trials. A paired trial has a joint alphabet.
Readings are taken from the old host and constrain the installed law only
through its old projection. The intervention protocol remains fixed.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse
open CoupledSerialHost ReplacementExperimentDesign CausalAbstractionSynthesis
open LinearFormula

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {install : Installation base coarse}

structure BeforeTrial (RunType : Type) where
  id : Nat
  experiment : Experiment RunType

structure ObservationDesign (install : Installation base coarse) where
  trials : List (BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds))
  unique : ((base.evidence.map IntervalEntry.id ++ trials.map BeforeTrial.id) ++ install.evidence.map IntervalEntry.id).Nodup
  cost : Nat

namespace ObservationDesign

variable (design : ObservationDesign install)

def readout (trial : BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds)) : List (Event base.Cell) :=
  letI := trial.experiment.labels.decidableEq
  trial.experiment.labels.enumeration.map (fun entry =>
    FiniteProbRecord.singletonEvent entry ∘ trial.experiment.read base.verdict)

def readings : List (Event base.Cell) := design.trials.flatMap (fun trial => readout (base := base) trial)

def measuredEntry (reference : Distro base.Cell)
    (trial : BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds)) :
    IntervalEntry (BeforeRun I O V J U W E firstWorlds nextWorlds) :=
  IntervalEntry.ofExact ⟨trial.id, trial.experiment, (reference.map (trial.experiment.read base.verdict)).record⟩

def exactEvidence (reference : Distro base.Cell) : BeforeEvidence install where
  entries := design.trials.map (measuredEntry reference)
  unique := by
    simpa only [List.map_append, List.map_map, Function.comp_def, measuredEntry, IntervalEntry.ofExact] using design.unique

private theorem measured_iff (reference candidate : Distro base.Cell)
    (trial : BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds)) :
    (measuredEntry reference trial).Fits base.verdict candidate ↔
      ∀ event ∈ readout (base := base) trial,
        QProb.Equiv (reference.record.probVal event) (candidate.record.probVal event) := by
  letI := trial.experiment.labels.decidableEq
  let read := trial.experiment.read base.verdict
  have cell (label : trial.experiment.Outcome) :
      ((measuredEntry reference trial).bands label).Contains
        (candidate.record.probVal (FiniteProbRecord.singletonEvent label ∘ read)) ↔
      QProb.Equiv (reference.record.probVal (FiniteProbRecord.singletonEvent label ∘ read))
        (candidate.record.probVal (FiniteProbRecord.singletonEvent label ∘ read)) := by
    refine (ProbabilityBand.exact_contains _ _).trans ?_
    have moved := reference.map_probVal read (FiniteProbRecord.singletonEvent label)
    exact ⟨fun h => QProb.equiv_symm (QProb.equiv_trans h moved), fun h =>
      QProb.equiv_trans (QProb.equiv_symm h) (QProb.equiv_symm moved)⟩
  constructor
  · intro fits event listed
    obtain ⟨label, _, rfl⟩ := List.mem_map.mp listed
    exact (cell label).mp (fits label)
  · intro same label
    exact (cell label).mpr (same _ (List.mem_map_of_mem (trial.experiment.labels.enumeration_complete label)))

def exactReading (reference : Distro base.Cell) (i : Fin design.readings.length) : SignedRatio :=
  (reference.record.probVal (design.readings.getD i.val (fun _ => false))).toSignedRatio

theorem exactEvidence_iff (reference candidate : Distro base.Cell) :
    (design.exactEvidence reference).original.Fits candidate ↔
      base.Fits candidate ∧ ∀ i, Equiv (design.exactReading reference i) (design.exactReading candidate i) := by
  refine ((design.exactEvidence reference).original_iff candidate).trans (and_congr Iff.rfl ?_)
  constructor
  · intro fits i
    have member : design.readings.getD i.val (fun _ => false) ∈ design.readings := by
      rw [← List.getElem_eq_getD (h := i.isLt) (fun _ => false)]
      exact List.getElem_mem i.isLt
    obtain ⟨trial, listed, event⟩ := List.mem_flatMap.mp member
    exact QProb.toSignedRatio_congr ((measured_iff reference candidate trial).mp
      (fits _ (List.mem_map_of_mem listed)) _ event)
  · intro same entry listed
    obtain ⟨trial, member, rfl⟩ := List.mem_map.mp listed
    apply (measured_iff reference candidate trial).mpr
    intro event generated
    have readListed : event ∈ design.readings := List.mem_flatMap.mpr ⟨trial, member, generated⟩
    obtain ⟨i, bound, found⟩ := List.getElem_of_mem readListed
    have cell := same ⟨i, bound⟩
    unfold exactReading at cell
    change Equiv ((reference.record.probVal (design.readings.getD i (fun _ => false))).toSignedRatio)
      ((candidate.record.probVal (design.readings.getD i (fun _ => false))).toSignedRatio) at cell
    rw [← List.getElem_eq_getD (h := bound) (fun _ => false), found] at cell
    exact (QProb.toSignedRatio_equiv_iff _ _).mp cell

def readingRows (i : Fin design.readings.length) : Fin base.problem.cells.length → Int :=
  base.problem.objectiveCoefficients (eventResponse (design.readings.getD i.val (fun _ => false)))

theorem readingRows_exact (reference : Distro base.Cell) (i : Fin design.readings.length) :
    Equiv (design.exactReading reference i) (dot _ (design.readingRows i) (base.masses reference)) := by
  letI := base.cells.labels.decidableEq
  let event := design.readings.getD i.val (fun _ => false)
  exact equiv_trans (equiv_symm (eventResponse_expectation reference event))
    (gridMasses_integer_expectation reference _ _ base.problem.distinct (grid_support base.cells base.moments reference) _)

def candidateProblem (install : Installation base coarse) : PartialMomentProblem (TaggedUnit coarse V) :=
  grid install.port.alphabet []

def candidateMasses (install : Installation base coarse) (target : Distro (TaggedUnit coarse V)) :
    Fin (candidateProblem install).cells.length → SignedRatio :=
  letI := install.port.alphabet.labels.decidableEq
  gridMasses target (candidateProblem install).cells (candidateProblem install).default

def Matches (install : Installation base coarse) (protocol : Protocol fine coarse)
    (target : Distro (TaggedUnit coarse V)) (old : Distro base.Cell) : Prop :=
  ∀ comparison ∈ protocol.comparisons, ∀ event,
    QProb.Equiv ((install.macroModel target).interventionalValue comparison.2.value event)
      ((base.retainedLaw protocol old comparison.1).probVal event)

private def retainedRows (protocol : Protocol fine coarse) :
    List ((Fin (candidateProblem install).cells.length → Int) × (Fin base.problem.cells.length → Int)) :=
  let labels := assignmentLabels coarse
  letI := labels.decidableEq
  protocol.comparisons.flatMap (fun (fineSetting, coarseSetting) =>
    labels.enumeration.map (fun label =>
      let singleton := FiniteProbRecord.singletonEvent label
      ((candidateProblem install).objectiveCoefficients
          (eventResponse (fun unit => singleton (eval coarse coarseSetting.value unit.1))),
        base.problem.objectiveCoefficients (eventResponse (singleton ∘ base.coarseRead protocol fineSetting)))))

def linear (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    HostDesignProblem design.readings.length (candidateProblem install).cells.length base.problem.cells.length
      install.problem.cells.length :=
  letI := base.cells.labels.decidableEq
  letI := install.port.alphabet.labels.decidableEq
  { original := base.problem.rows
    candidates := (candidateProblem install).rows
    installed := install.problem.rows
    oldMap := install.problem.massMap base.problem install.forget
    newMap := install.problem.massMap (candidateProblem install) install.macroUnit
    safety := install.safetyRows tolerance tests
    readings := design.readingRows
    retainedRows := retainedRows (install := install) protocol }

theorem retains_iff (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (target : Distro (TaggedUnit coarse V)) (old : Distro base.Cell) :
    (design.linear protocol tolerance tests).Retains (candidateMasses install target) (base.masses old) ↔
      Matches install protocol target old := by
  let labels := assignmentLabels coarse
  letI := labels.decidableEq
  letI := install.port.alphabet.labels.decidableEq
  letI := base.cells.labels.decidableEq
  let row (comparison : HardIntervention fine × HardIntervention coarse) (state : coarse.Assignment) :=
    let event := FiniteProbRecord.singletonEvent state
    ((candidateProblem install).objectiveCoefficients
      (eventResponse (fun unit => event (eval coarse comparison.2.value unit.1))),
     base.problem.objectiveCoefficients (eventResponse (event ∘ base.coarseRead protocol comparison.1)))
  have compare (comparison : HardIntervention fine × HardIntervention coarse) (state : coarse.Assignment) :
      let pair := row comparison state
      Equiv (dot _ pair.1 (candidateMasses install target)) (dot _ pair.2 (base.masses old)) ↔
        QProb.Equiv ((install.macroModel target).interventionalValue comparison.2.value (FiniteProbRecord.singletonEvent state))
          ((base.retainedLaw protocol old comparison.1).probVal (FiniteProbRecord.singletonEvent state)) := by
    let event := FiniteProbRecord.singletonEvent state
    let newEvent := fun unit : TaggedUnit coarse V => event (eval coarse comparison.2.value unit.1)
    let oldEvent := event ∘ base.coarseRead protocol comparison.1
    have new := equiv_trans (QProb.toSignedRatio_congr (taggedModel_interventionalValue coarse
      install.port.tags.labels target.record comparison.2.value event))
      (equiv_trans (equiv_symm (eventResponse_expectation target newEvent))
        (gridMasses_integer_expectation target (candidateProblem install).cells (candidateProblem install).default
          (candidateProblem install).distinct (grid_support install.port.alphabet [] target) (eventResponse newEvent)))
    have previous := equiv_trans (QProb.toSignedRatio_congr (old.map_probVal (base.coarseRead protocol comparison.1) event))
      (equiv_trans (equiv_symm (eventResponse_expectation old oldEvent))
        (gridMasses_integer_expectation old base.problem.cells base.problem.default base.problem.distinct
          (grid_support base.cells base.moments old) (eventResponse oldEvent)))
    exact ⟨fun equal => (QProb.toSignedRatio_equiv_iff _ _).mp
      (equiv_trans new (equiv_trans equal (equiv_symm previous))), fun equal =>
        equiv_trans (equiv_symm new) (equiv_trans (QProb.toSignedRatio_congr equal) previous)⟩
  change (∀ pair ∈ protocol.comparisons.flatMap (fun comparison => labels.enumeration.map (row comparison)), _) ↔ _
  constructor
  · intro retained comparison listed event
    let read := fun unit : TaggedUnit coarse V => eval coarse comparison.2.value unit.1
    have each (state : coarse.Assignment) := (compare comparison state).mp (retained _
      (List.mem_flatMap.mpr ⟨comparison, listed, List.mem_map_of_mem (labels.enumeration_complete state)⟩))
    have all := FiniteProbRecord.probVal_extensional_of_singletons (target.map read).record
      (base.retainedLaw protocol old comparison.1) (deduplicate labels.enumeration) (deduplicate_nodup _)
      (fun state => (mem_deduplicate _ _).mpr (labels.enumeration_complete state)) (fun state =>
        QProb.equiv_trans (QProb.equiv_trans (target.map_probVal read _)
          (QProb.equiv_symm (taggedModel_interventionalValue coarse install.port.tags.labels target.record comparison.2.value _)))
          (each state)) event
    exact QProb.equiv_trans (taggedModel_interventionalValue coarse install.port.tags.labels target.record comparison.2.value event)
      (QProb.equiv_trans (QProb.equiv_symm (target.map_probVal read event)) all)
  · intro agrees pair listed
    obtain ⟨comparison, inProtocol, generated⟩ := List.mem_flatMap.mp listed
    obtain ⟨state, _, rfl⟩ := List.mem_map.mp generated
    exact (compare comparison state).mpr (agrees comparison inProtocol _)

/-- This bridge uses the complete old law reconstructed by exact linear
projection. It never substitutes a readout vector for an old joint law. -/
def realizes (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (answer : Fin design.readings.length → SignedRatio)
    (attained : (design.linear protocol tolerance tests).compiled.attainable.Holds answer) :
    {old : Distro base.Cell // base.Fits old ∧ ∀ i, Equiv (answer i) (design.exactReading old i)} := by
  letI := base.cells.labels.decidableEq
  let valid : Satisfies (imageRows base.problem.rows design.readingRows) answer :=
    (ofClosed_iff _ _).mp attained
  let lifted := liftImage base.problem.rows design.readingRows answer valid
  let law := (base.problem.decode lifted.val lifted.property.1).distro
  refine ⟨law, base.decoded_fits lifted.val lifted.property.1, fun i => ?_⟩
  exact equiv_trans (lifted.property.2 i) (equiv_symm (equiv_trans (design.readingRows_exact law i)
    (dot_congr _ _ _ _ (base.problem.decodedMasses lifted.val lifted.property.1))))

theorem sees_exact (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (answer : Fin design.readings.length → SignedRatio)
    (reference candidate : Distro base.Cell) (referenceReads : ∀ i, Equiv (answer i) (design.exactReading reference i)) :
    (design.exactEvidence reference).original.Fits candidate ↔
      Satisfies (design.linear protocol tolerance tests).original (base.masses candidate) ∧
        (design.linear protocol tolerance tests).Sees answer (base.masses candidate) := by
  rw [design.exactEvidence_iff]
  constructor
  · intro ⟨fits, same⟩
    exact ⟨base.masses_fit candidate fits, fun i => equiv_trans (referenceReads i)
      (equiv_trans (same i) (design.readingRows_exact candidate i))⟩
  · intro ⟨fits, sees⟩
    letI := base.cells.labels.decidableEq
    refine ⟨?_, fun i => equiv_trans (equiv_symm (referenceReads i))
      (equiv_trans (sees i) (equiv_symm (design.readingRows_exact candidate i)))⟩
    apply (base.moments_iff candidate).mp
    intro row listed
    have bounds := ((base.problem.rows_iff _).mp fits).2 row listed
    have observed := gridMasses_integer_expectation candidate base.problem.cells base.problem.default base.problem.distinct
      (grid_support base.cells base.moments candidate) row.response
    exact ⟨(le_congr (equiv_refl _) observed).mpr bounds.1, (le_congr observed (equiv_refl _)).mpr bounds.2⟩

variable (protocol : Protocol fine coarse) (tolerance : QProb)
variable (tests : Tests I O V J U W E firstWorlds nextWorlds)

def Answer := Fin design.readings.length → SignedRatio

def Attainable (answer : design.Answer) : Prop :=
  (design.linear protocol tolerance tests).compiled.attainable.Holds answer

def Deciding : Prop :=
  ∀ answer : design.Answer, design.Attainable protocol tolerance tests answer →
    ∃ target, (design.linear protocol tolerance tests).Serves answer target

structure Obstruction (design : ObservationDesign install) where
  answer : design.Answer
  attained : design.Attainable protocol tolerance tests answer
  noMacro : ∀ target, ¬ (design.linear protocol tolerance tests).Serves answer target

variable {design protocol tolerance tests} in
def Obstruction.population (failure : Obstruction protocol tolerance tests design) :
    {old : Distro base.Cell // base.Fits old ∧ ∀ i, Equiv (failure.answer i) (design.exactReading old i)} :=
  design.realizes protocol tolerance tests failure.answer failure.attained

inductive Check (design : ObservationDesign install) where
  | invalid (refutes : ¬ protocol.Valid)
  | incompatiblePorts (refutes : ¬ install.PortsAgree protocol)
  | empty (excludes : ¬ ∃ old : Distro base.Cell, base.Fits old)
  | succeeds (valid : protocol.Valid) (ports : install.PortsAgree protocol)
      (proof : design.Deciding protocol tolerance tests)
  | obstructed (failure : Obstruction protocol tolerance tests design)

private def checkValid (valid : protocol.Valid) (ports : install.PortsAgree protocol) :
    Check protocol tolerance tests design :=
  let solver := design.linear protocol tolerance tests
  match solver.compiled.check with
  | .empty excludes => .empty (fun ⟨old, fits⟩ => excludes (design.exactReading old)
      ((solver.attainable_iff _).mpr ⟨base.masses old, base.masses_fit old fits, design.readingRows_exact old⟩))
  | .succeeds uniform => .succeeds valid ports (fun answer attained => by
      obtain ⟨target, works⟩ := uniform answer attained
      exact ⟨target, (solver.qualifies_iff _ _).mp works⟩)
  | .obstructed answer attained excludes => .obstructed ⟨answer, attained,
      fun target works => excludes target ((solver.qualifies_iff _ _).mpr works)⟩

/-- Validate the structural contract before testing attainable readings. -/
def check : Check protocol tolerance tests design :=
  if valid : protocol.Valid then
    if ports : install.PortsAgree protocol then design.checkValid protocol tolerance tests valid ports
    else .incompatiblePorts ports
  else .invalid valid

variable {design protocol tolerance tests} in
theorem Obstruction.excludes (failure : Obstruction protocol tolerance tests design) :
    ¬ design.Deciding protocol tolerance tests := by
  intro uniform
  obtain ⟨target, works⟩ := uniform failure.answer failure.attained
  exact failure.noMacro target works

inductive Selection (options : List (ObservationDesign install)) where
  | invalid (refutes : ¬ protocol.Valid)
  | incompatiblePorts (refutes : ¬ install.PortsAgree protocol)
  | empty (excludes : ¬ ∃ old : Distro base.Cell, base.Fits old)
  | leastCost (chosen : ObservationDesign install) (listed : chosen ∈ options)
      (works : chosen.Deciding protocol tolerance tests)
      (least : ∀ other ∈ options, other.Deciding protocol tolerance tests → chosen.cost ≤ other.cost)
      (valid : protocol.Valid) (ports : install.PortsAgree protocol)
  | noDesign (obstruct : ∀ option ∈ options, Obstruction protocol tolerance tests option)

private def selectValid (options : List (ObservationDesign install))
    (valid : protocol.Valid) (ports : install.PortsAgree protocol) : Selection protocol tolerance tests options :=
  match solvePruned _ base.problem.rows with
  | .infeasible excludes => .empty (fun ⟨old, valid⟩ => excludes.not_exists ⟨_, base.masses_fit old valid⟩)
  | .feasible point fitted =>
    let compatible : ∃ old : Distro base.Cell, base.Fits old :=
      ⟨(base.problem.decode point fitted).distro, base.decoded_fits point fitted⟩
    let accepts (option : ObservationDesign install) := option.Deciding protocol tolerance tests
    let decideOption (option : ObservationDesign install) : Decidable (accepts option) :=
      match option.checkValid protocol tolerance tests valid ports with
      | .invalid excludes => False.elim (excludes valid)
      | .incompatiblePorts excludes => False.elim (excludes ports)
      | .empty excludes => False.elim (excludes compatible)
      | .succeeds _ _ uniform => isTrue uniform
      | .obstructed failure => isFalse (failure.excludes)
    match CausalScaleSelection.selectBy ObservationDesign.cost accepts decideOption options with
    | .best option listed works least => .leastCost option listed works least valid ports
    | .none rejected => .noDesign (fun option listed =>
      match option.checkValid protocol tolerance tests valid ports with
      | .invalid excludes => False.elim (excludes valid)
      | .incompatiblePorts excludes => False.elim (excludes ports)
      | .empty excludes => False.elim (excludes compatible)
      | .succeeds _ _ uniform => False.elim (rejected option listed uniform)
      | .obstructed failure => failure)

/-- Validate the contract once, then compare the declared finite menu.
Empty compatibility is checked even when the menu itself is empty. -/
def select (options : List (ObservationDesign install)) : Selection protocol tolerance tests options :=
  if valid : protocol.Valid then
    if ports : install.PortsAgree protocol then selectValid protocol tolerance tests options valid ports
    else .incompatiblePorts ports
  else .invalid valid

end ObservationDesign

end Thesis.Causality.WholeHost
