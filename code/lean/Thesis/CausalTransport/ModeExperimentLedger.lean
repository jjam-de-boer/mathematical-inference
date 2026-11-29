import Thesis.CausalTransport.LedgerScaleSelection
import Thesis.Causality.CurrentBelief

/-!
# Comparing scales under a current epistemic state

The schedule declares the experiments the modeller wants to compare.
Each record is an exact prediction under the current finite latent
belief of one SCM. Such a record is model-conditional input to the
scale selector. Observed sample frequencies have a different type
and play no role in this construction.
-/

namespace Thesis.Causality.ExactExperimentLedger

open Probability

variable {fine : ObservedSignature.{0}}

structure Schedule (fine : ObservedSignature.{0}) where
  settings : List (Nat × HardIntervention fine)
  uniqueIds : (settings.map Prod.fst).Nodup

private def predicted (mode : ExtensionalMode fine)
    (entry : Nat × HardIntervention fine) : Experiment fine :=
  ⟨entry.1, entry.2, mode.belief.map (mode.model.evalUnder entry.2.value)⟩

def modeLedger (mode : ExtensionalMode fine) (schedule : Schedule fine) : Ledger fine where
  experiments := schedule.settings.map (predicted mode)
  uniqueIds := by
    rw [List.map_map]
    exact schedule.uniqueIds

/-- A mode supplies a single actual fine model fitting its whole scheduled
family. The realization keeps the arbitrary dependence of current belief. -/
theorem currentModel_fits (mode : ExtensionalMode fine) (schedule : Schedule fine) :
    (modeLedger mode schedule).Fits mode.currentModel := by
  intro entry listed event
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp listed
  exact mode.currentModel_preserves row.2 event

/-- Every certified coarse candidate preserves the actual mode's scheduled
experimental predictions after their declared projections. -/
theorem mode_fits_candidate (mode : ExtensionalMode fine) (schedule : Schedule fine)
    (plan : Plan (modeLedger mode schedule)) (accepted : plan.Admissible) :
    plan.specification.Fits mode.currentModel :=
  plan.admissible_preserves_source accepted _ (currentModel_fits mode schedule)

end Thesis.Causality.ExactExperimentLedger
