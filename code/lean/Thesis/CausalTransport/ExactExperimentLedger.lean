import Thesis.CausalTransport.CausalAbstractionInverse

/-!
# One source of exact experimental evidence

An entry records a law on the declared fine assignment alphabet at one
actual fine intervention. IDs distinguish experiments even if the settings
coincide. Every recorded law has to fit the same model. Compatibility is
checked before any candidate can discard coordinates or experiment rows.
-/

namespace Thesis.Causality.ExactExperimentLedger

open Probability Probability.Distros CausalAbstractionInverse
open CausalAbstractionSynthesis (Aggregation interventionDecidableEq)

variable {fine : ObservedSignature.{0}}

structure Experiment (fine : ObservedSignature.{0}) where
  id : Nat
  action : HardIntervention fine
  law : FiniteProbRecord fine.Assignment

structure Ledger (fine : ObservedSignature.{0}) where
  experiments : List (Experiment fine)
  uniqueIds : (experiments.map Experiment.id).Nodup

def Ledger.Recorded (ledger : Ledger fine) (action : HardIntervention fine) : Prop :=
  ∃ entry ∈ ledger.experiments, entry.action = action

instance (ledger : Ledger fine) (action : HardIntervention fine) :
    Decidable (ledger.Recorded action) := by
  unfold Ledger.Recorded
  infer_instance

def Ledger.Fits (ledger : Ledger fine) (model : ExactModel fine) : Prop :=
  ∀ entry ∈ ledger.experiments, ∀ event : Event fine.Assignment,
    QProb.Equiv (model.interventionalValue entry.action.value event) (entry.law.probVal event)

/-- The unchanged fine resolution can be used as an abstraction candidate. -/
def identityAggregation (fine : ObservedSignature.{0}) : Aggregation fine fine where
  cluster := NodeSet.singleton
  cluster_nonempty i := ⟨i, (NodeSet.singleton_eq_true_iff _ _).mpr rfl⟩
  cluster_disjoint _ _ different := NodeSet.disjoint_singletons_of_ne different
  assignmentMap := id
  coordinate_local node _ _ agrees := agrees node ((NodeSet.singleton_eq_true_iff _ _).mpr rfl)

private def experimentMeasurement (entry : Experiment fine) : Measurement fine :=
  ⟨entry.action, entry.law⟩

/-- Only the comparisons of this identity specification are used to
validate the source data. Observation is a separate candidate requirement. -/
private def Ledger.reference (ledger : Ledger fine) : Specification fine fine where
  aggregation := identityAggregation fine
  omega := some
  required := []
  measurements := ledger.experiments.map experimentMeasurement

private theorem Ledger.reference_fits_iff (ledger : Ledger fine) (model : ExactModel fine) :
    ledger.reference.Fits model ↔ ledger.Fits model := by
  constructor
  · intro reference entry listed event
    exact reference (entry.action, experimentMeasurement entry)
      ((ledger.reference.comparison_iff _ _).mpr ⟨List.mem_map_of_mem listed, rfl⟩) event
  · intro source pair listed event
    obtain ⟨measured, action⟩ := (ledger.reference.comparison_iff _ _).mp listed
    obtain ⟨entry, recorded, projected⟩ := List.mem_map.mp measured
    have setting : pair.1 = entry.action := Option.some.inj (action.trans (congrArg (some ∘ Measurement.action) projected.symm))
    have law : pair.2.law = entry.law := congrArg Measurement.law projected.symm
    change QProb.Equiv (model.interventionalValue pair.1.value (fun state => event state))
      (pair.2.law.probVal event)
    rw [setting, law]
    exact source entry recorded event

inductive SourceCheck (ledger : Ledger fine) where
  | feasible (model : ExactModel fine) (fits : ledger.Fits model)
  | incompatible (excluded : ¬ ∃ model, ledger.Fits model)

/-- Exact feasibility with a fine-model witness, or a refutation of every
model of the given fine signature. -/
def Ledger.check (ledger : Ledger fine) : SourceCheck ledger :=
  match ledger.reference.problem.solvePruned with
  | .infeasible certificate => .incompatible (fun ⟨model, fits⟩ =>
      ledger.reference.infeasible_not_exists certificate
        ⟨model, (ledger.reference_fits_iff model).mpr fits⟩)
  | .feasible evidence =>
      let model := ledger.reference.fittedModel evidence
      .feasible model ((ledger.reference_fits_iff model).mp (ledger.reference.fittedModel_fits evidence))

end Thesis.Causality.ExactExperimentLedger
