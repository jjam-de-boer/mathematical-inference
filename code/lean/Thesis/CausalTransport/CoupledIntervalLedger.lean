import Thesis.CausalTransport.CoupledExperimentLedger
import Thesis.Probability.Distros.ProbabilityBands

/-!
# Interval evidence about the native common unit

Single and paired observations constrain one host population. Each
paired band bounds a joint outcome from two runs on that same unit.
Existing exact ledger rows, including all fixed component marginals,
remain in the solver problem.
-/

namespace Thesis.Causality.CoupledSerialHost

open Probability Probability.Distros

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}

structure IntervalEntry (RunType : Type) where
  id : Nat
  experiment : Experiment RunType
  bands : experiment.Outcome → ProbabilityBand

namespace IntervalEntry

def Fits (entry : IntervalEntry RunType) (verdict : RunType → A → Bool) (law : Distro A) : Prop :=
  ProbabilityBand.Fits entry.experiment.labels (entry.experiment.read verdict) entry.bands law

def moments (entry : IntervalEntry RunType) (verdict : RunType → A → Bool) : List (MomentInterval A) :=
  ProbabilityBand.moments entry.experiment.labels (entry.experiment.read verdict) entry.bands

theorem moments_iff (entry : IntervalEntry RunType) (verdict : RunType → A → Bool) (law : Distro A) :
    (∀ row ∈ entry.moments verdict, row.LawHolds law) ↔ entry.Fits verdict law :=
  ProbabilityBand.moments_iff _ _ _ _

theorem fits_congr_reading (entry : IntervalEntry RunType) (left right : RunType → A → Bool) (law : Distro A)
    (same : ∀ unit, entry.experiment.read left unit = entry.experiment.read right unit) :
    entry.Fits left law ↔ entry.Fits right law := by
  letI := entry.experiment.labels.decidableEq
  apply forall_congr'
  intro outcome
  exact (entry.bands outcome).contains_congr
    (law.record.probVal_congr _ _ (fun unit => congrArg (FiniteProbRecord.singletonEvent outcome) (same unit)))

def ofExact (entry : Entry RunType) : IntervalEntry RunType :=
  ⟨entry.id, entry.experiment, ProbabilityBand.exactBands entry.experiment.labels entry.law⟩

theorem ofExact_iff (entry : Entry RunType) (verdict : RunType → A → Bool) (law : Distro A) :
    (ofExact entry).Fits verdict law ↔
      ∀ event, QProb.Equiv (law.record.probVal (event ∘ entry.experiment.read verdict))
        (entry.law.probVal event) := by
  refine (ProbabilityBand.exactBands_iff _ _ _ _).trans ?_
  constructor
  · intro same event
    exact QProb.equiv_trans (QProb.equiv_symm (law.map_probVal (entry.experiment.read verdict) event)) (same event)
  · intro reads event
    exact QProb.equiv_trans (law.map_probVal (entry.experiment.read verdict) event) (reads event)

theorem fits_host_iff (entry : IntervalEntry (Run I O V J P W E firstWorlds nextWorlds))
    (host : Host setup) : entry.Fits host.unitVerdict host.law ↔ entry.Fits setup.verdict host.responseLaw := by
  letI := entry.experiment.labels.decidableEq
  refine forall_congr' (fun outcome => (entry.bands outcome).contains_congr ?_)
  let event := FiniteProbRecord.singletonEvent outcome
  refine QProb.equiv_trans (host.law.record.probVal_congr _ _ ?_)
    (QProb.equiv_symm (host.law.map_probVal host.response (event ∘ entry.experiment.read setup.verdict)))
  intro unit
  exact congrArg event (host.read_eq_response entry.experiment unit)

end IntervalEntry

structure IntervalLedger (setup : Setup I O V J P W E) (firstWorlds nextWorlds : Nat) where
  exactPart : Ledger setup firstWorlds nextWorlds
  bands : List (IntervalEntry (Run I O V J P W E firstWorlds nextWorlds))
  uniqueIds : (exactPart.entries.map Entry.id ++ bands.map IntervalEntry.id).Nodup

namespace IntervalLedger

def Fits (ledger : IntervalLedger setup firstWorlds nextWorlds) (host : Host setup) : Prop :=
  ledger.exactPart.Fits host ∧ ∀ entry ∈ ledger.bands, entry.Fits host.unitVerdict host.law

def ResponseFits (ledger : IntervalLedger setup firstWorlds nextWorlds) (law : Distro setup.Cell) : Prop :=
  ledger.exactPart.ResponseFits law ∧ ∀ entry ∈ ledger.bands, entry.Fits setup.verdict law

theorem fits_iff_responseFits (ledger : IntervalLedger setup firstWorlds nextWorlds) (host : Host setup) :
    ledger.Fits host ↔ ledger.ResponseFits host.responseLaw := by
  refine (and_congr (ledger.exactPart.fits_iff_responseFits host) ?_)
  exact forall_congr' (fun entry => imp_congr_right (fun _ => entry.fits_host_iff host))

def problem (ledger : IntervalLedger setup firstWorlds nextWorlds) : PartialMomentProblem setup.Cell :=
  { ledger.exactPart.problem with
    intervals := ledger.exactPart.problem.intervals ++ ledger.bands.flatMap (fun entry => entry.moments setup.verdict) }

theorem moments_iff (ledger : IntervalLedger setup firstWorlds nextWorlds) (law : Distro setup.Cell) :
    (∀ row ∈ ledger.problem.intervals, row.LawHolds law) ↔ ledger.ResponseFits law := by
  constructor
  · intro holds
    refine ⟨(ledger.exactPart.moments_iff law).mp (fun row mem => holds row (List.mem_append_left _ mem)), ?_⟩
    intro entry listed
    exact (entry.moments_iff _ law).mp (fun row mem => holds row
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry, listed, mem⟩)))
  · intro ⟨exactFit, bandFit⟩ row mem
    rcases List.mem_append.mp mem with exactRow | intervalRow
    · exact (ledger.exactPart.moments_iff law).mpr exactFit row exactRow
    · obtain ⟨entry, listed, generated⟩ := List.mem_flatMap.mp intervalRow
      exact (entry.moments_iff _ law).mpr (bandFit entry listed) row generated

/-- All recorded experiments can be converted to bands while leaving the
native marginals and the observation identifiers intact. -/
def ofExact (ledger : Ledger setup firstWorlds nextWorlds) :
    IntervalLedger setup firstWorlds nextWorlds :=
  ⟨⟨[], by simp⟩, ledger.entries.map IntervalEntry.ofExact, by
    simpa [List.map_map, Function.comp_def, IntervalEntry.ofExact] using ledger.uniqueIds⟩

theorem ofExact_fits_iff (ledger : Ledger setup firstWorlds nextWorlds) (host : Host setup) :
    (ofExact ledger).Fits host ↔ ledger.Fits host := by
  constructor
  · intro ⟨marginals, bands⟩
    obtain ⟨outside, old, new, downstream, _⟩ :=
      ((ofExact ledger).exactPart.fits_iff_reads host).mp marginals
    refine (ledger.fits_iff_reads host).mpr ⟨outside, old, new, downstream, ?_⟩
    intro entry listed
    exact (IntervalEntry.ofExact_iff entry host.unitVerdict host.law).mp
      (bands _ (List.mem_map_of_mem listed))
  · intro fits
    obtain ⟨outside, old, new, downstream, events⟩ := (ledger.fits_iff_reads host).mp fits
    refine ⟨((ofExact ledger).exactPart.fits_iff_reads host).mpr
      ⟨outside, old, new, downstream, fun _ mem => False.elim (List.not_mem_nil mem)⟩, ?_⟩
    intro band listed
    obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp listed
    exact (IntervalEntry.ofExact_iff entry host.unitVerdict host.law).mpr (events entry mem)

end IntervalLedger

end Thesis.Causality.CoupledSerialHost
