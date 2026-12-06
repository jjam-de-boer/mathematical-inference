import Thesis.CausalTransport.WholeHostDesignPrecision
import Thesis.CausalTransport.WholeHostDesignSampling
import Thesis.Probability.Distros.IIDCountSymmetricBands

/-!
# A fixed-cohort success-and-validity guarantee

For one predeclared categorical experiment, the validated histogram
gives a center in the declared simplex. Its count bands and the
precision check describe the same original laws. On coverage of the
true original law, certified precision ensures that synthesis returns
a macro and that this macro serves the original population.
-/

namespace Thesis.Causality.WholeHost.ObservationDesign

open Probability Probability.Distros RationalLinear SignedRatio
open CoupledSerialHost ReplacementExperimentDesign CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {install : Installation base coarse} (design : ObservationDesign install)
variable (trial : BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds))
variable (single : design.trials = [trial]) (cohort : IIDCount.Design)

def fixedStudy : SampledSynthesis install :=
  design.sampleTrial trial (by rw [single]; exact List.mem_singleton_self _) cohort

def empiricalCenter (report : (design.fixedStudy trial single cohort).plan.CountReport) : design.Answer :=
  fun i => (cohort.fraction (report.counts (design.singleCategory trial single i))).toSignedRatio

private theorem deduplicate_of_distinct [DecidableEq A] (values : List A) (distinct : values.Nodup) :
    deduplicate values = values := by
  induction values with
  | nil => rfl
  | cons value tail ih =>
    obtain ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    rw [deduplicate, ih tailDistinct, if_neg fresh]

private theorem empirical_normalized (report : (design.fixedStudy trial single cohort).plan.CountReport) :
    QProb.Equiv (QProb.listSum (trial.experiment.labels.enumeration.map (fun x => cohort.fraction (report.counts x))))
      QProb.one := by
  let alphabet := trial.experiment.labels
  letI := alphabet.decidableEq
  have distinct : alphabet.enumeration.Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_nodup alphabet.card).imp
    intro a b different same
    apply different
    simpa only [alphabet.encode_decode] using congrArg alphabet.encode same
  have total := report.total
  change ((deduplicate alphabet.enumeration).map report.counts).sum = cohort.trials at total
  rw [deduplicate_of_distinct _ distinct] at total
  have summed := QProb.listSum_mk_same_den cohort.trials cohort.nonempty (alphabet.enumeration.map report.counts)
  rw [total, List.map_map] at summed
  exact QProb.equiv_trans summed (by simp [QProb.Equiv, QProb.one])

private theorem originalFits_iff_band (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (report : (design.fixedStudy trial single cohort).plan.CountReport) (old : Distro base.Cell) :
    ((design.fixedStudy trial single cohort).evidence report).original.Fits old ↔
      Satisfies base.problem.rows (base.masses old) ∧
      (design.linear protocol tolerance tests).InBand (design.empiricalCenter trial single cohort report)
        (fun _ => cohort.precision) (base.masses old) := by
  let study := design.fixedStudy trial single cohort
  let host := design.linear protocol tolerance tests
  letI := trial.experiment.labels.decidableEq
  let more := study.evidence report
  have reportIff : (∀ entry ∈ more.entries, entry.Fits base.verdict old) ↔ report.entry.Fits base.verdict old := by
    exact ⟨fun h => h _ (List.mem_singleton_self _), fun h entry member => by
      cases List.mem_singleton.mp member
      exact h⟩
  have countBound (label : trial.experiment.Outcome) : report.counts label ≤ cohort.trials := by
    have total : (study.plan.categories.map report.counts).sum = cohort.trials := report.total
    rw [← total]
    exact natList_mem_le_sum _ _ (List.mem_map_of_mem (study.plan.mem_categories label))
  have cell (i : Fin design.readings.length) :=
    cohort.band_symmetric (report.counts (design.singleCategory trial single i)) (countBound _)
      (old.record.probVal (design.readings.getD i.val (fun _ => false)))
      (old.record.probVal_le_one _)
  have value (i : Fin design.readings.length) := design.readingRows_exact old i
  have same :
      report.entry.Fits base.verdict old ↔
      host.InBand (design.empiricalCenter trial single cohort report) (fun _ => cohort.precision) (base.masses old) := by
    constructor
    · intro ledger i
      have atCell := ledger (design.singleCategory trial single i)
      change (cohort.band (report.counts (design.singleCategory trial single i))).Contains
        (old.record.probVal (FiniteProbRecord.singletonEvent (design.singleCategory trial single i) ∘
          trial.experiment.read base.verdict)) at atCell
      rw [← design.singleCategory_readout trial single i] at atCell
      obtain ⟨upper, lower⟩ := (cell i).mp atCell
      exact ⟨(le_congr (value i) (equiv_refl _)).mp upper,
        (le_congr (neg_congr (value i)) (equiv_refl _)).mp lower⟩
    · intro band label
      obtain ⟨i, reads⟩ := design.singleCategory_complete trial single label
      have atCell := (cell i).mpr ⟨(le_congr (value i) (equiv_refl _)).mpr (band i).1,
        (le_congr (neg_congr (value i)) (equiv_refl _)).mpr (band i).2⟩
      rw [design.singleCategory_readout trial single i, reads] at atCell
      exact atCell
  refine (more.original_iff old).trans (and_congr ?_ (reportIff.trans same))
  let reading := design.exactReading old
  exact ⟨base.masses_fit old, fun fits =>
    (design.exactEvidence_iff old old).mp
      ((design.sees_exact protocol tolerance tests reading old old (fun _ => equiv_refl _)).mpr
        ⟨fits, design.readingRows_exact old⟩) |>.1⟩

variable (protocol : Protocol fine coarse) (tolerance : QProb)
variable (tests : Tests I O V J U W E firstWorlds nextWorlds)

set_option maxHeartbeats 500000 in
/-- In repeated independent cohorts from this fixed population, the
failure event has probability at most the predeclared budget. On every
covered cohort of the specified size, the actual histogram checker
returns a valid macro and that macro serves the population. -/
theorem fixedCohortGuarantee
    (valid : protocol.Valid) (ports : install.PortsAgree protocol)
    (certifiedRadius : SignedRatio) (radiusFits : LE cohort.precision certifiedRadius)
    (passes : (design.precision protocol tolerance tests).Passes certifiedRadius)
    (budget : QProb) (affordable : QProb.LE (design.fixedStudy trial single cohort).plan.failureBound budget)
    (population : Distro base.Cell) (prior : base.Fits population) :
    let study := design.fixedStudy trial single cohort
    ∃ failure : Event (List base.Cell),
      QProb.LE ((iidWordDistro population cohort.trials).record.probVal failure) budget ∧
      ∀ units weight, (units, weight) ∈ (iidWordDistro population cohort.trials).record.atoms →
        failure units = false →
        ∃ report selected,
          study.check protocol tolerance tests (study.plan.labelledCounts (study.plan.recordedCounts base.verdict units)) =
            some ⟨report, .synthesized selected⟩ ∧
          Matches install protocol selected.law population ∧
          SampledSynthesis.ServesAt (install := install) tolerance tests selected.law population := by
  let study := design.fixedStudy trial single cohort
  refine ⟨study.plan.misses base.verdict population,
    QProb.le_trans (study.plan.simultaneous _ _) affordable, ?_⟩
  intro units weight sampled covered
  have size := iidWordDistro_atom_length population cohort.trials units weight sampled
  let report := study.plan.recordedReport base.verdict units size
  have covers : report.entry.Fits base.verdict population :=
    (study.plan.recordedReport_fits _ _ _ size).mpr covered
  let more := study.evidence report
  have fitted : more.original.Fits population := (more.original_iff _).mpr ⟨prior, fun entry listed => by
    cases List.mem_singleton.mp listed
    exact covers⟩
  let center := design.empiricalCenter trial single cohort report
  let problem := design.precision protocol tolerance tests
  have normalized := design.empirical_normalized trial single cohort report
  have centerFits : Satisfies problem.centerRows center :=
    design.singleCenter_fits protocol tolerance tests trial single
      (fun label => cohort.fraction (report.counts label)) normalized
  have planPasses := problem.passes_mono radiusFits passes
  have interpretation := design.originalFits_iff_band trial single cohort protocol tolerance tests report
  let selected : SuccessfulSynthesis (install := install) protocol tolerance tests more :=
    design.chooseBand protocol tolerance tests valid ports cohort.precision center more
      interpretation planPasses centerFits ⟨population, fitted⟩
  refine ⟨report, selected.found, ?_, ?_,
    study.serves_on_coverage protocol tolerance tests report population prior covers selected.found⟩
  · unfold SampledSynthesis.check
    rw [study.plan.checkReport_labelled, study.plan.checkCounts_recorded _ _ size]
    let pack (result : MacroCheck more.condition protocol tolerance tests) :
        Option (Sigma fun checked : study.plan.CountReport =>
          MacroCheck (study.evidence checked).condition protocol tolerance tests) := some ⟨report, result⟩
    exact congrArg pack selected.output
  · intro comparison listed event
    exact QProb.equiv_trans (selected.found.agrees comparison listed event)
      (QProb.equiv_symm (selected.found.retained.entailed population fitted comparison listed event))

end Thesis.Causality.WholeHost.ObservationDesign
