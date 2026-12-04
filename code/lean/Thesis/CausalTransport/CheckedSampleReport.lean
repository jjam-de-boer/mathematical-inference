import Thesis.CausalTransport.SampledIntervalLedger

/-!
# Checked categorical sample reports

A report is indexed by the experiment, observation identifier, and
planned sample size and radius. A labelled input must supply every
category once, including categories with count zero. The check concerns
the histogram itself. Fixed-design IID sampling and, for paired runs,
recording both values on one unit are assumptions of the sampling law.
-/

namespace Thesis.Causality.CoupledSerialHost.SamplePlan

open Probability Probability.Distros

variable {RunType A : Type} (plan : SamplePlan RunType)

def categories : List plan.experiment.Outcome :=
  letI := plan.experiment.labels.decidableEq
  deduplicate plan.experiment.labels.enumeration

theorem mem_categories (outcome : plan.experiment.Outcome) : outcome ∈ plan.categories := by
  letI := plan.experiment.labels.decidableEq
  exact (mem_deduplicate _ _).mpr (plan.experiment.labels.enumeration_complete outcome)

structure CountReport where
  counts : plan.experiment.Outcome → Nat
  total : (plan.categories.map counts).sum = plan.design.trials

def CountReport.entry {plan : SamplePlan RunType} (report : plan.CountReport) : IntervalEntry RunType :=
  plan.entry report.counts

def checkCounts (counts : plan.experiment.Outcome → Nat) : Option plan.CountReport :=
  if total : (plan.categories.map counts).sum = plan.design.trials then
    some ⟨counts, total⟩
  else none

/-- Read a labelled report in any order. Require exactly one count for
every category, including categories with count zero. The outcome type
itself excludes labels outside the declared alphabet. -/
def checkReport (histogram : List (plan.experiment.Outcome × Nat)) : Option plan.CountReport :=
  letI := plan.experiment.labels.decidableEq
  let labels := histogram.map Prod.fst
  if plan.categories.all (fun label => decide (labels.count label = 1)) then
    plan.checkCounts (fun label => ((histogram.find? (fun row => decide (row.1 = label))).map Prod.snd).getD 0)
  else none

def labelledCounts (counts : plan.experiment.Outcome → Nat) : List (plan.experiment.Outcome × Nat) :=
  plan.categories.map (fun label => (label, counts label))

private theorem find_labelled {Outcome : Type} [DecidableEq Outcome] (labels : List Outcome)
    (counts : Outcome → Nat) (label : Outcome) (listed : label ∈ labels) :
    (((labels.map (fun a => (a, counts a))).find? (fun row => decide (row.1 = label))).map Prod.snd).getD 0 =
      counts label := by
  induction labels with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons head rest ih =>
    by_cases same : head = label
    · subst head
      simp
    · have tail : label ∈ rest := (List.mem_cons.mp listed).resolve_left (Ne.symm same)
      simpa [same] using ih tail

theorem checkReport_labelled (counts : plan.experiment.Outcome → Nat) :
    plan.checkReport (plan.labelledCounts counts) = plan.checkCounts counts := by
  letI := plan.experiment.labels.decidableEq
  unfold checkReport labelledCounts
  simp only [List.map_map, Function.comp_def, List.map_id']
  have unique : plan.categories.Nodup := deduplicate_nodup _
  have present : (plan.categories.all fun label => decide (plan.categories.count label = 1)) = true :=
    List.all_eq_true.mpr (fun label inCategories => decide_eq_true (by rw [unique.count, if_pos inCategories]))
  rw [if_pos present]
  apply congrArg plan.checkCounts
  exact funext (fun label => find_labelled _ counts label (plan.mem_categories label))

private theorem sum_counts_cons {Outcome : Type} [DecidableEq Outcome] (labels word : List Outcome)
    (value : Outcome) :
    (labels.map (fun label => (value :: word).count label)).sum =
      (labels.map (fun label => word.count label)).sum + labels.count value := by
  induction labels with
  | nil => rfl
  | cons label rest ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [List.count_cons]
    by_cases same : value = label
    · subst label
      simp
      omega
    · simp [same, Ne.symm same]
      omega

private theorem sum_counts {Outcome : Type} [DecidableEq Outcome] (labels : List Outcome)
    (unique : labels.Nodup) (complete : ∀ a, a ∈ labels) (word : List Outcome) :
    (labels.map (fun label => word.count label)).sum = word.length := by
  induction word with
  | nil =>
    change (labels.map (Function.const Outcome 0)).sum = 0
    simp [List.map_const]
  | cons value rest ih =>
    rw [sum_counts_cons, ih, unique.count, if_pos (complete value)]
    rfl

/-- Summing the recorded counts counts every unit exactly once, with
the joint alphabet used for paired recordings. -/
theorem recordedCounts_total (verdict : RunType → A → Bool) (cohort : List A) :
    (plan.categories.map (plan.recordedCounts verdict cohort)).sum = cohort.length := by
  letI := plan.experiment.labels.decidableEq
  calc
    _ = (cohort.map (plan.experiment.read verdict)).length := by
      exact sum_counts plan.categories (deduplicate_nodup _) (fun outcome =>
        (mem_deduplicate _ _).mpr (plan.experiment.labels.enumeration_complete outcome)) _
    _ = cohort.length := List.length_map _

def recordedReport (verdict : RunType → A → Bool) (cohort : List A)
    (size : cohort.length = plan.design.trials) : plan.CountReport :=
  ⟨plan.recordedCounts verdict cohort, (plan.recordedCounts_total verdict cohort).trans size⟩

theorem checkCounts_recorded (verdict : RunType → A → Bool) (cohort : List A)
    (size : cohort.length = plan.design.trials) :
    plan.checkCounts (plan.recordedCounts verdict cohort) = some (plan.recordedReport verdict cohort size) := by
  simp [checkCounts, recordedReport, plan.recordedCounts_total, size]

theorem recordedReport_fits (verdict : RunType → A → Bool) (population : Distro A)
    (cohort : List A) (size : cohort.length = plan.design.trials) :
    (plan.recordedReport verdict cohort size).entry.Fits verdict population ↔
      plan.misses verdict population cohort = false :=
  (plan.covered_iff verdict population cohort).symm

/-- Observe a cohort by its counts and record whether a decision made
from a checked report is wrong for the fixed underlying population. -/
def decisionError (verdict : RunType → A → Bool) (wrong : plan.CountReport → Bool) : Event (List A) :=
  fun cohort => ((plan.checkReport (plan.labelledCounts (plan.recordedCounts verdict cohort))).map wrong).getD false

/-- Any decision correct on every report whose bands cover the law has
error probability at most the simultaneous failure bound. -/
theorem decisionError_le (verdict : RunType → A → Bool) (population : Distro A)
    (wrong : plan.CountReport → Bool)
    (correct : ∀ report, report.entry.Fits verdict population → wrong report = false) :
    QProb.LE ((iidWordDistro population plan.design.trials).record.probVal (plan.decisionError verdict wrong))
      plan.failureBound := by
  refine QProb.le_trans ((iidWordDistro population plan.design.trials).record.probVal_mono _ _ ?_)
    (plan.simultaneous verdict population)
  intro cohort error
  cases missed : plan.misses verdict population cohort with
  | true => rfl
  | false =>
    have covered := (plan.covered_iff verdict population cohort).mp missed
    simp only [decisionError, checkReport_labelled, checkCounts] at error
    split at error
    · rename_i total
      have noError := correct ⟨plan.recordedCounts verdict cohort, total⟩ covered
      simp [noError] at error
    · contradiction

end Thesis.Causality.CoupledSerialHost.SamplePlan
