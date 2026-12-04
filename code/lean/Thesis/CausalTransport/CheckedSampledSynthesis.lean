import Thesis.CausalTransport.CheckedSampleReport
import Thesis.CausalTransport.WholeHostConditioning

/-!
# Statistical validity for macros selected from original populations

The cohort comes from the original host, with one response cell per
unit. Selection can change with the sample. On simultaneous coverage,
the actual original law belongs to the selected macro's certified
class. The installed law in the conclusion may be any admissible
extension of that actual population under the declared link.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros CoupledSerialHost SharedResponse ReplacementExperimentDesign
open CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {install : Installation base coarse}

structure SampledSynthesis (install : Installation base coarse) where
  plan : SamplePlan (BeforeRun I O V J U W E firstWorlds nextWorlds)
  fresh : plan.id ∉ base.evidence.map IntervalEntry.id ++ install.evidence.map IntervalEntry.id

namespace SampledSynthesis

variable (study : SampledSynthesis install)
variable (protocol : Protocol fine coarse) (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)

def evidence (report : study.plan.CountReport) : BeforeEvidence install where
  entries := [report.entry]
  unique := by
    simp only [List.map_append, List.map_cons, List.map_nil]
    obtain ⟨prior, installed, separate⟩ := List.nodup_append.mp install.uniqueIds
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨prior, by simp, ?_⟩, installed, ?_⟩
    · intro a listed b singleton equal
      have same : a = study.plan.id := equal.trans (List.mem_singleton.mp singleton)
      exact study.fresh (List.mem_append_left _ (same ▸ listed))
    · intro a listed b later equal
      rcases List.mem_append.mp listed with earlier | singleton
      · exact separate a earlier b later equal
      · have same : a = study.plan.id := List.mem_singleton.mp singleton
        exact study.fresh (List.mem_append_right _ ((same.symm.trans equal).symm ▸ later))

def decideReport (report : study.plan.CountReport) :
    MacroCheck (study.evidence report).condition protocol tolerance tests :=
  (study.evidence report).condition.synthesize protocol tolerance tests

/-- `none` is malformed. With a valid report, empty compatibility and
undetermined retained laws are the ordinary synthesis outcomes. -/
def check (histogram : List (study.plan.experiment.Outcome × Nat)) :
    Option (Sigma fun report : study.plan.CountReport =>
      MacroCheck (study.evidence report).condition protocol tolerance tests) :=
  (study.plan.checkReport histogram).map (fun report => ⟨report, study.decideReport protocol tolerance tests report⟩)

def ServesAt (law : Distro (TaggedUnit coarse V)) (population : Distro base.Cell) : Prop :=
  (∃ joint : Distro install.Cell, install.FixedFits law joint ∧ (install.project joint).SameLaw population) ∧
    ∀ joint : Distro install.Cell, install.FixedFits law joint → (install.project joint).SameLaw population →
      Safe tolerance tests (install.replay population law joint)

theorem serves_on_coverage (report : study.plan.CountReport) (population : Distro base.Cell)
    (prior : base.Fits population) (covered : report.entry.Fits base.verdict population)
    (selected : HostSafeMacro (study.evidence report).condition protocol tolerance tests) :
    ServesAt (install := install) tolerance tests selected.law population := by
  let more := study.evidence report
  have bands : ∀ entry ∈ more.entries, entry.Fits base.verdict population := by
    intro entry listed
    cases List.mem_singleton.mp listed
    exact covered
  let extension := selected.certificate.lift population ((more.original_iff population).mpr ⟨prior, bands⟩)
  refine ⟨⟨extension.val, ((more.installation_iff extension.val selected.law).mp extension.property.1).1,
    extension.property.2⟩, ?_⟩
  intro joint fits keeps
  have entries : ∀ row ∈ more.entries, row.Fits base.verdict (install.project joint) := by
    intro row listed
    exact (beforeFits_congr keeps row).mpr (bands row listed)
  exact selected.certificate.safe_replay population joint ((more.installation_iff joint selected.law).mpr ⟨fits, entries⟩)

/-- One event of probability at most the confidence budget contains
every error of any selected macro. This guarantee is unconditional over
the cohort, including the randomness used to choose the macro. -/
theorem deploymentGuarantee (population : Distro base.Cell) (prior : base.Fits population) :
    ∃ failure : Event (List base.Cell),
      QProb.LE ((iidWordDistro population study.plan.design.trials).record.probVal failure) study.plan.failureBound ∧
      ∀ cohort, failure cohort = false →
        ∀ report selected,
          study.check protocol tolerance tests (study.plan.labelledCounts (study.plan.recordedCounts base.verdict cohort)) =
            some ⟨report, .synthesized selected⟩ →
          ServesAt (install := install) tolerance tests selected.law population := by
  refine ⟨study.plan.misses base.verdict population, study.plan.simultaneous _ _, ?_⟩
  intro cohort success report selected chosen
  have covered := (study.plan.covered_iff base.verdict population cohort).mp success
  unfold check at chosen
  rw [study.plan.checkReport_labelled] at chosen
  unfold SamplePlan.checkCounts at chosen
  split at chosen
  · have same : report.counts = study.plan.recordedCounts base.verdict cohort := by
      have reports := congrArg Sigma.fst (Option.some.inj chosen)
      exact (congrArg SamplePlan.CountReport.counts reports).symm
    have reportCovers : report.entry.Fits base.verdict population := by
      unfold SamplePlan.CountReport.entry
      rw [same]
      exact covered
    exact study.serves_on_coverage protocol tolerance tests report population prior reportCovers selected
  · contradiction

end SampledSynthesis

end Thesis.Causality.WholeHost
