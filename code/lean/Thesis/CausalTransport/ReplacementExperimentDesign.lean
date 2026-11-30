import Thesis.CausalTransport.CoupledReplacementBounds
import Thesis.Probability.Distros.TwoCopyLinearRows

/-!
# Exact experiments for deciding a replacement tolerance

A collectable trial records one verdict or two readouts of one execution.
The two readouts share the routing, the component phase, and the unit.
The supplied runs determine which settings and transcripts are available
to the experimenter. Separate cohorts do not provide paired outcomes.

A design settles the decision when the laws it measures separate every
safe compatible coupling from every unsafe compatible coupling. Safety
includes equality at either tolerance boundary.
-/

namespace Thesis.Causality.ReplacementExperimentDesign

open Probability Probability.Distros CoupledSerialHost PartialAccessSCM
open Probability.Distros.RationalLinear

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}

abbrev Verdict (O P V W E : Type) (firstWorlds nextWorlds : Nat) :=
  V → W → E → Transcript O firstWorlds → Event (Transcript P nextWorlds)

/-- The caller registers an executable run and its cost. An optional
second readout may inspect precisely the same execution. -/
structure Trial (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) where
  id : Nat
  cost : Nat
  run : Run I O V J P W E firstWorlds nextWorlds
  second : Option (Verdict O P V W E firstWorlds nextWorlds) := none

abbrev Trials (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) :=
  List (Trial I O V J P W E firstWorlds nextWorlds)

abbrev Tests (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) :=
  List (Test I O V J P W E firstWorlds nextWorlds)

def Trial.experiment (trial : Trial I O V J P W E firstWorlds nextWorlds) :
    Experiment (Run I O V J P W E firstWorlds nextWorlds) :=
  match trial.second with
  | none => .single trial.run
  | some readout => .paired trial.run (trial.run.1, { trial.run.2 with test := readout })

def Trial.prediction (trial : Trial I O V J P W E firstWorlds nextWorlds) (host : Host setup) :
    Distro trial.experiment.Outcome :=
  host.responseLaw.map (trial.experiment.read setup.verdict)

/-- The recorded joint law can equally be obtained from the compiled
native host, using one unit for both readouts. -/
theorem Trial.prediction_native (trial : Trial I O V J P W E firstWorlds nextWorlds)
    (host : Host setup) :
    (trial.prediction host).SameLaw (host.law.map (trial.experiment.read host.unitVerdict)) := by
  intro event
  refine QProb.equiv_trans (host.responseLaw.map_probVal _ _) ?_
  refine QProb.equiv_trans (host.law.map_probVal host.response _) ?_
  refine QProb.equiv_trans (host.law.record.probVal_congr _ _ ?_)
    (QProb.equiv_symm (host.law.map_probVal _ _))
  intro unit
  rw [host.read_eq_response trial.experiment unit]

def Safe (tolerance : QProb) (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (host : Host setup) : Prop :=
  ∀ test ∈ tests, Within tolerance (host.change test)

def Indistinguishable (trials : Trials I O V J P W E firstWorlds nextWorlds)
    (left right : Host setup) : Prop :=
  ∀ trial ∈ trials, (trial.prediction left).SameLaw (trial.prediction right)

def Settles (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (trials : Trials I O V J P W E firstWorlds nextWorlds) : Prop :=
  ∀ left right, ledger.Fits left → ledger.Fits right → Indistinguishable trials left right →
    (Safe tolerance tests left ↔ Safe tolerance tests right)

structure Ambiguity (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (trials : Trials I O V J P W E firstWorlds nextWorlds) where
  safeHost : Host setup
  unsafeHost : Host setup
  safeFits : ledger.Fits safeHost
  unsafeFits : ledger.Fits unsafeHost
  same : Indistinguishable trials safeHost unsafeHost
  safe : Safe tolerance tests safeHost
  violatedTest : Test I O V J P W E firstWorlds nextWorlds
  listed : violatedTest ∈ tests
  violation : ¬ Within tolerance (unsafeHost.change violatedTest)

theorem Ambiguity.refutes
    {ledger : Ledger setup firstWorlds nextWorlds} {tolerance : QProb}
    {tests : Tests I O V J P W E firstWorlds nextWorlds}
    {trials : Trials I O V J P W E firstWorlds nextWorlds}
    (witness : Ambiguity ledger tolerance tests trials) : ¬ Settles ledger tolerance tests trials :=
  fun settles => witness.violation ((settles witness.safeHost witness.unsafeHost
    witness.safeFits witness.unsafeFits witness.same).mp witness.safe witness.violatedTest witness.listed)

def trialEvents (trial : Trial I O V J P W E firstWorlds nextWorlds) (setup : Setup I O V J P W E) :
    List (Event setup.Cell) :=
  let labels := trial.experiment.labels
  letI := labels.decidableEq
  labels.enumeration.map fun outcome =>
    FiniteProbRecord.singletonEvent outcome ∘ trial.experiment.read setup.verdict

def designEvents (setup : Setup I O V J P W E)
    (trials : Trials I O V J P W E firstWorlds nextWorlds) : List (Event setup.Cell) :=
  trials.flatMap (fun trial => trialEvents trial setup)

theorem indistinguishable_iff_events (trials : Trials I O V J P W E firstWorlds nextWorlds)
    (left right : Host setup) :
    Indistinguishable trials left right ↔
      ∀ event ∈ designEvents setup trials,
        QProb.Equiv (left.responseLaw.record.probVal event) (right.responseLaw.record.probVal event) := by
  constructor
  · intro same event member
    obtain ⟨trial, listed, row⟩ := List.mem_flatMap.mp member
    obtain ⟨outcome, _, rfl⟩ := List.mem_map.mp row
    letI := trial.experiment.labels.decidableEq
    let read := trial.experiment.read setup.verdict
    let cell := FiniteProbRecord.singletonEvent outcome
    exact QProb.equiv_trans (QProb.equiv_symm (left.responseLaw.map_probVal read cell))
      (QProb.equiv_trans (same trial listed cell) (right.responseLaw.map_probVal read cell))
  · intro same trial listed
    let labels := trial.experiment.labels
    letI := labels.decidableEq
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ (deduplicate labels.enumeration)
      (deduplicate_nodup _) (fun outcome => (mem_deduplicate _ _).mpr (labels.enumeration_complete outcome))
    intro outcome
    let read := trial.experiment.read setup.verdict
    let cell := FiniteProbRecord.singletonEvent outcome
    exact QProb.equiv_trans (left.responseLaw.map_probVal read cell)
      (QProb.equiv_trans (same (cell ∘ read) (List.mem_flatMap.mpr ⟨trial, listed,
        List.mem_map_of_mem (labels.enumeration_complete outcome)⟩))
        (QProb.equiv_symm (right.responseLaw.map_probVal read cell)))

def safetyMoment (setup : Setup I O V J P W E) (tolerance : QProb)
    (test : Test I O V J P W E firstWorlds nextWorlds) : MomentInterval setup.Cell :=
  ⟨setup.changeResponse test, SignedRatio.neg tolerance.toSignedRatio, tolerance.toSignedRatio⟩

def safeProblem (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds) : PartialMomentProblem setup.Cell :=
  { ledger.problem with intervals := ledger.problem.intervals ++ tests.map (safetyMoment setup tolerance) }

theorem safetyMoment_iff (host : Host setup) (tolerance : QProb)
    (test : Test I O V J P W E firstWorlds nextWorlds) :
    (safetyMoment setup tolerance test).LawHolds host.responseLaw ↔ Within tolerance (host.change test) := by
  have same := host.change_eq_expectation test
  exact and_congr (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm same))
    (SignedRatio.le_congr (SignedRatio.equiv_symm same) (SignedRatio.equiv_refl _))

theorem ofLaw_expected_change (law : Distro setup.Cell)
    (test : Test I O V J P W E firstWorlds nextWorlds) :
    SignedRatio.Equiv ((Host.ofLaw law).change test)
      (law.rationalExpectation (integerResponse (setup.changeResponse test))) := by
  have same := (Host.ofLaw law).change_eq_expectation test
  simpa only [Host.ofLaw, Host.responseLaw, Distro.rationalExpectation_map, id_eq] using same

theorem safeMoments_of_host (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (host : Host setup) (fits : ledger.Fits host) (safe : Safe tolerance tests host) :
    ∀ constraint ∈ (safeProblem ledger tolerance tests).intervals, constraint.LawHolds host.responseLaw := by
  intro constraint listed
  rcases List.mem_append.mp listed with base | added
  · exact (ledger.moments_iff host.responseLaw).mpr ((ledger.fits_iff_responseFits host).mp fits) constraint base
  · obtain ⟨test, member, rfl⟩ := List.mem_map.mp added
    exact (safetyMoment_iff host tolerance test).mpr (safe test member)

theorem host_of_safeMoments (ledger : Ledger setup firstWorlds nextWorlds)
    (tolerance : QProb) (tests : Tests I O V J P W E firstWorlds nextWorlds) (law : Distro setup.Cell)
    (moments : ∀ constraint ∈ (safeProblem ledger tolerance tests).intervals, constraint.LawHolds law) :
    ledger.Fits (Host.ofLaw law) ∧ Safe tolerance tests (Host.ofLaw law) := by
  refine ⟨ledger.ofLaw_fits law ((ledger.moments_iff law).mp (fun row listed =>
    moments row (List.mem_append_left _ listed))), ?_⟩
  intro test member
  have bound := moments (safetyMoment setup tolerance test)
    (List.mem_append_right _ (List.mem_map_of_mem member))
  have same := ofLaw_expected_change law test
  exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) same).mpr bound.1,
    (SignedRatio.le_congr same (SignedRatio.equiv_refl _)).mpr bound.2⟩

end Thesis.Causality.ReplacementExperimentDesign
