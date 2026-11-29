import Thesis.CausalTransport.CoupledSerialHost
import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Exact marginal and paired evidence about a shared unit

The outside, old and new local, and downstream marginal laws are fixed
by the setup. Ledger entries can constrain extra observable verdicts
from one or two declared runs. A pair samples one shared unit, so its
joint law can rule out couplings that survive both marginal tests.
-/

namespace Thesis.Causality.CoupledSerialHost

open Probability Probability.Distros

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}

structure Entry (RunType : Type) where
  id : Nat
  experiment : Experiment RunType
  law : FiniteProbRecord experiment.Outcome

structure Ledger (setup : Setup I O V J P W E) (firstWorlds nextWorlds : Nat) where
  entries : List (Entry (Run I O V J P W E firstWorlds nextWorlds))
  uniqueIds : (entries.map Entry.id).Nodup

private structure Measurement (A : Type) where
  Outcome : Type
  labels : FiniteWitness Outcome
  read : A → Outcome
  law : FiniteProbRecord Outcome

private def Measurement.pull (measurement : Measurement B) (f : A → B) : Measurement A :=
  ⟨measurement.Outcome, measurement.labels, measurement.read ∘ f, measurement.law⟩

private def Measurement.Fits (measurement : Measurement A) (law : Distro A) : Prop :=
  ∀ event : Event measurement.Outcome,
    QProb.Equiv (law.record.probVal (event ∘ measurement.read)) (measurement.law.probVal event)

private def Measurement.moments (measurement : Measurement A) : List (MomentInterval A) :=
  letI := measurement.labels.decidableEq
  (deduplicate measurement.labels.enumeration).map
    (MomentInterval.exactPushforward measurement.read measurement.law)

private theorem Measurement.moments_iff (measurement : Measurement A) (law : Distro A) :
    (∀ row ∈ measurement.moments, row.LawHolds law) ↔ measurement.Fits law := by
  letI := measurement.labels.decidableEq
  exact MomentInterval.exactPushforward_iff law measurement.read measurement.law _ (deduplicate_nodup _)
    (fun value => (mem_deduplicate _ _).mpr (measurement.labels.enumeration_complete value))

private def Entry.measurement (entry : Entry RunType) (verdict : RunType → A → Bool) :
    Measurement A :=
  ⟨entry.experiment.Outcome, entry.experiment.labels, entry.experiment.read verdict, entry.law⟩

private def Ledger.measurements (ledger : Ledger setup firstWorlds nextWorlds)
    (response : A → setup.Cell) (verdict : Run I O V J P W E firstWorlds nextWorlds → A → Bool) :
    List (Measurement A) :=
  ⟨E, setup.face.first.outsideLabels, fun unit => (response unit).1, setup.face.first.outside.record⟩ ::
  ⟨setup.original.UnitState, setup.originalUnits,
    fun unit => setup.originalUnit (response unit).2.1, setup.original.law.record⟩ ::
  ⟨setup.replacement.UnitState, setup.replacementUnits,
    fun unit => setup.replacementUnit (response unit).2.1, setup.replacement.law.record⟩ ::
  ⟨setup.downstream.UnitState, setup.downstreamUnits.labels,
    fun unit => (response unit).2.2, setup.downstream.law.record⟩ ::
  ledger.entries.map (fun entry => entry.measurement verdict)

private theorem Ledger.measurements_pull (ledger : Ledger setup firstWorlds nextWorlds)
    (host : Host setup) :
    ledger.measurements host.response host.unitVerdict =
      (ledger.measurements id setup.verdict).map (fun measurement => measurement.pull host.response) := by
  unfold Ledger.measurements
  simp only [List.map_cons, List.cons.injEq, Measurement.pull, Function.comp_def, id_eq, true_and]
  rw [List.map_map]
  apply congrArg (fun f => ledger.entries.map f)
  funext entry
  have read : entry.experiment.read host.unitVerdict =
      entry.experiment.read setup.verdict ∘ host.response :=
    funext (host.read_eq_response entry.experiment)
  simp only [Entry.measurement, Function.comp_def] at *
  rw [read]

/-- Fit is stated using the native per-unit SCM verdicts, including the
joint observations in the ledger and all four prescribed marginals. -/
def Ledger.Fits (ledger : Ledger setup firstWorlds nextWorlds) (host : Host setup) : Prop :=
  ∀ measurement ∈ ledger.measurements host.response host.unitVerdict, measurement.Fits host.law

/-- An exact readout of a population, on the original common unit. -/
def Host.ReadsLaw (host : Host setup) (read : host.UnitState → A)
    (law : FiniteProbRecord A) : Prop :=
  ∀ event : Event A, QProb.Equiv (host.law.record.probVal (event ∘ read)) (law.probVal event)

theorem Ledger.fits_iff_reads (ledger : Ledger setup firstWorlds nextWorlds) (host : Host setup) :
    ledger.Fits host ↔
      host.ReadsLaw (fun unit => (host.response unit).1) setup.face.first.outside.record ∧
      host.ReadsLaw (fun unit => setup.originalUnit (host.response unit).2.1) setup.original.law.record ∧
      host.ReadsLaw (fun unit => setup.replacementUnit (host.response unit).2.1) setup.replacement.law.record ∧
      host.ReadsLaw (fun unit => (host.response unit).2.2) setup.downstream.law.record ∧
      ∀ entry ∈ ledger.entries, host.ReadsLaw (entry.experiment.read host.unitVerdict) entry.law := by
  simp [Ledger.Fits, Ledger.measurements, Measurement.Fits, Entry.measurement, Host.ReadsLaw]

def Ledger.ResponseFits (ledger : Ledger setup firstWorlds nextWorlds) (law : Distro setup.Cell) : Prop :=
  ∀ measurement ∈ ledger.measurements id setup.verdict, measurement.Fits law

/-- The finite response law loses no evidence constraints, even when the
actual exogenous unit has further information outside the interface. -/
theorem Ledger.fits_iff_responseFits (ledger : Ledger setup firstWorlds nextWorlds)
    (host : Host setup) : ledger.Fits host ↔ ledger.ResponseFits host.responseLaw := by
  unfold Fits ResponseFits
  rw [ledger.measurements_pull host]
  constructor
  · intro fits measurement listed event
    exact QProb.equiv_trans (host.law.map_probVal host.response (event ∘ measurement.read))
      (fits (measurement.pull host.response) (List.mem_map_of_mem listed) event)
  · intro fits measurement listed event
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact QProb.equiv_trans
      (QProb.equiv_symm (host.law.map_probVal host.response (event ∘ source.read)))
      (fits source member event)

/-- Each admissible finite coupling builds the corresponding native pair
of hosts. It fits exactly the same data as its response law. -/
theorem Ledger.ofLaw_fits (ledger : Ledger setup firstWorlds nextWorlds)
    (law : Distro setup.Cell) (fits : ledger.ResponseFits law) : ledger.Fits (Host.ofLaw law) := by
  apply (ledger.fits_iff_responseFits (Host.ofLaw law)).mpr
  intro measurement listed event
  exact QProb.equiv_trans (law.map_probVal id (event ∘ measurement.read)) (fits measurement listed event)

def Ledger.problem (ledger : Ledger setup firstWorlds nextWorlds) : PartialMomentProblem setup.Cell :=
  let alphabet := setup.cellAlphabet
  letI := alphabet.labels.decidableEq
  { cells := deduplicate alphabet.labels.enumeration
    default := alphabet.default
    nonempty := by
      have member := (mem_deduplicate alphabet.default _).mpr
        (alphabet.labels.enumeration_complete alphabet.default)
      exact List.length_pos_of_mem member
    distinct := deduplicate_nodup _
    intervals := (ledger.measurements id setup.verdict).flatMap Measurement.moments }

theorem Ledger.full_support (ledger : Ledger setup firstWorlds nextWorlds) (law : Distro setup.Cell) :
    law.AlmostSurely (fun cell => cell ∈ ledger.problem.cells) := by
  letI := setup.cellAlphabet.labels.decidableEq
  intro atom _ _
  exact (mem_deduplicate _ _).mpr (setup.cellAlphabet.labels.enumeration_complete atom.1)

theorem Ledger.moments_iff (ledger : Ledger setup firstWorlds nextWorlds) (law : Distro setup.Cell) :
    (∀ row ∈ ledger.problem.intervals, row.LawHolds law) ↔ ledger.ResponseFits law := by
  constructor
  · intro all measurement listed
    exact (measurement.moments_iff law).mp (fun row member =>
      all row (List.mem_flatMap.mpr ⟨measurement, listed, member⟩))
  · intro fits row member
    obtain ⟨measurement, listed, belongs⟩ := List.mem_flatMap.mp member
    exact (measurement.moments_iff law).mpr (fits measurement listed) row belongs

def Ledger.realize (ledger : Ledger setup firstWorlds nextWorlds)
    (law : ledger.problem.CompatibleLaw) : Host setup := Host.ofLaw law.distro

theorem Ledger.realize_fits (ledger : Ledger setup firstWorlds nextWorlds)
    (law : ledger.problem.CompatibleLaw) : ledger.Fits (ledger.realize law) :=
  ledger.ofLaw_fits law.distro ((ledger.moments_iff _).mp law.moments)

end Thesis.Causality.CoupledSerialHost
