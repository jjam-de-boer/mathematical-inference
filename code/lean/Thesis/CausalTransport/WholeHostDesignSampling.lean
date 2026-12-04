import Thesis.CausalTransport.WholeHostDesignCertificate
import Thesis.CausalTransport.CheckedSampledSynthesis

/-!
# Execute a declared pre-installation design on checked counts

Each fixed cohort is indexed by the experiment in the selected design.
Only complete, size-checked histograms become ledger entries. All bands
constrain the original host, with their dependence on installed hosts
through the old projection. The sample-based checker can leave exact
retention or installation safety undetermined.
-/

namespace Thesis.Causality.WholeHost.ObservationDesign

open Probability Probability.Distros CoupledSerialHost ReplacementExperimentDesign
open CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {install : Installation base coarse} (design : ObservationDesign install)

def BeforeTrial.plan (trial : BeforeTrial RunType) (cohort : IIDCount.Design) : SamplePlan RunType :=
  ⟨trial.id, trial.experiment, cohort⟩

/-- Start one cohort for a listed trial. The trial identifier is fresh
on both sides of the installation. `SampledSynthesis.deploymentGuarantee`
applies when this is the only new report. -/
def sampleTrial (trial : BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds))
    (listed : trial ∈ design.trials) (cohort : IIDCount.Design) : SampledSynthesis install where
  plan := BeforeTrial.plan trial cohort
  fresh := by
    have known : trial.id ∈ design.trials.map BeforeTrial.id := List.mem_map_of_mem listed
    have ⟨old, _, separate⟩ := List.nodup_append.mp design.unique
    have oldApart := (List.nodup_append.mp old).2.2
    intro conflict
    rcases List.mem_append.mp conflict with oldId | recent
    · exact oldApart trial.id oldId trial.id known rfl
    · exact separate trial.id (List.mem_append_right _ known) trial.id recent rfl

/-- Raw cohorts for all trials. Their types ensure a paired outcome stays
a single ordered-pair category and cannot be passed as two marginal lists. -/
inductive Reports {RunType : Type} : List (BeforeTrial RunType) → Type where
  | nil : Reports []
  | cons {trial : BeforeTrial RunType} {rest : List (BeforeTrial RunType)}
      (cohort : IIDCount.Design) (counts : List (trial.experiment.Outcome × Nat)) (later : Reports rest) :
      Reports (trial :: rest)

def Reports.checked {trials : List (BeforeTrial RunType)} (reports : Reports trials) :
    Option {entries : List (IntervalEntry RunType) // entries.map IntervalEntry.id = trials.map BeforeTrial.id} :=
  match reports with
  | .nil => some ⟨[], rfl⟩
  | .cons cohort counts later => do
    let report ← (BeforeTrial.plan _ cohort).checkReport counts
    let rest ← later.checked
    pure ⟨report.entry :: rest.val, congrArg (List.cons _) rest.property⟩

def checkedEvidence (reports : Reports design.trials) : Option (BeforeEvidence install) := do
  let entries ← reports.checked
  pure ⟨entries.val, by rw [List.map_append, entries.property]; exact design.unique⟩

/-- Malformed data yield no synthesis result. An accepted report may
produce inconsistent evidence, disagreement, or failure of robust
coverage and safety. The exact design decision gives no finite-sample
promise of returning a macro. -/
def synthesizeFromReports (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (reports : Reports design.trials) :
    Option (Sigma fun evidence : BeforeEvidence install => MacroCheck evidence.condition protocol tolerance tests) :=
  (design.checkedEvidence reports).map (fun evidence => ⟨evidence, evidence.condition.synthesize protocol tolerance tests⟩)

end Thesis.Causality.WholeHost.ObservationDesign
