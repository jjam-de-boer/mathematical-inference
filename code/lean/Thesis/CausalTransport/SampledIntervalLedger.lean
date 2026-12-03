import Thesis.CausalTransport.CoupledIntervalLedger
import Thesis.Probability.Distros.IIDCountBands

/-!
# Sample interval entries from fixed same-unit experiments

The design chooses the experiment and the cohort size and radius in
advance. Each unit is sampled independently from the same population.
For a paired experiment the sampling map returns both readings of that
unit as one categorical outcome.
-/

namespace Thesis.Causality.CoupledSerialHost

open Probability Probability.Distros

structure SamplePlan (RunType : Type) where
  id : Nat
  experiment : Experiment RunType
  design : IIDCount.Design

namespace SamplePlan

variable {RunType A : Type} (plan : SamplePlan RunType)

def entry (counts : plan.experiment.Outcome → Nat) : IntervalEntry RunType :=
  ⟨plan.id, plan.experiment, fun outcome => plan.design.band (counts outcome)⟩

def recordedCounts (verdict : RunType → A → Bool) (cohort : List A) : plan.experiment.Outcome → Nat :=
  letI := plan.experiment.labels.decidableEq
  fun outcome => (cohort.map (plan.experiment.read verdict)).count outcome

def failureBound : QProb := plan.design.failureBound plan.experiment.labels.enumeration.length

def misses (verdict : RunType → A → Bool) (population : Distro A) : Event (List A) :=
  letI := plan.experiment.labels.decidableEq
  let read := plan.experiment.read verdict
  fun units => plan.design.anyMiss (population.map read) plan.experiment.labels.enumeration (units.map read)

theorem covered_iff (verdict : RunType → A → Bool) (population : Distro A) (cohort : List A) :
    plan.misses verdict population cohort = false ↔
      (plan.entry (plan.recordedCounts verdict cohort)).Fits verdict population := by
  letI := plan.experiment.labels.decidableEq
  rw [misses, IIDCount.Design.anyMiss_false_iff]
  constructor
  · intro holds outcome
    apply (((plan.entry (plan.recordedCounts verdict cohort)).bands outcome).contains_congr
      (population.map_probVal (plan.experiment.read verdict) (FiniteProbRecord.singletonEvent outcome))).mp
    exact holds outcome (plan.experiment.labels.enumeration_complete outcome)
  · intro holds outcome _
    exact (((plan.entry (plan.recordedCounts verdict cohort)).bands outcome).contains_congr
      (population.map_probVal (plan.experiment.read verdict) (FiniteProbRecord.singletonEvent outcome))).mpr (holds outcome)

/-- In repeated independent cohorts from this population, the event
that the resulting entry misses the true law has the stated bound. -/
theorem simultaneous (verdict : RunType → A → Bool) (population : Distro A) :
    QProb.LE ((iidWordDistro population plan.design.trials).record.probVal (plan.misses verdict population))
      plan.failureBound := by
  letI := plan.experiment.labels.decidableEq
  let read := plan.experiment.read verdict
  let event := plan.design.anyMiss (population.map read) plan.experiment.labels.enumeration
  have equivalent := QProb.equiv_trans ((iidWordDistro_map population read plan.design.trials) event)
    ((iidWordDistro population plan.design.trials).map_probVal (List.map read) event)
  exact QProb.le_congr equivalent (QProb.equiv_refl _) (plan.design.simultaneous (population.map read) _)

end SamplePlan

end Thesis.Causality.CoupledSerialHost
