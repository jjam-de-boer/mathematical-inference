import Thesis.Probability.Distros.CohortReport
import Thesis.Probability.Distros.ConditionedCohort
import Thesis.Probability.Distros.TotalVariation
import Thesis.Probability.FiniteRecordSlicing

/-!
# Checked predictions from a histogram report

A report restricts the actual word law through its occupancy map. The
positive reference probability is checked before conditioning. After a
report with several possible histograms, predictions integrate over the
whole conditioned cohort. The selected minimum-KL histogram supplies
an independent approximation whose exact worst event error is checked.
-/

namespace Thesis.Probability.Distros.CohortReport

open FiniteProbRecord

variable (R : CohortReport)

/-- The report sees the histogram and forgets the order of the draws. -/
def wordReport : Event (List Nat) := fun word => R.accepts (colourCounts R.weights.length word)

theorem wordReport_positive_iff :
    (categoricalWordDistro R.weights R.weightsPositive R.draws).record.EventPositive R.wordReport ↔
      R.law.record.EventPositive R.accepts := by
  let base := categoricalWordDistro R.weights R.weightsPositive R.draws
  have same := multinomial_categorical_correspondence R.draws R.weights R.weightsPositive
  exact ((base.record.map_eventPositive_iff (colourCounts R.weights.length) R.accepts).symm).trans
    (QProb.equiv_num_pos_iff (same R.accepts))

/-- The actual ordered word law after the report, with the original
sampling protocol and its supported evidence. -/
def conditionedWords (live : R.law.record.EventPositive R.accepts) : Distro (List Nat) :=
  (categoricalWordDistro R.weights R.weightsPositive R.draws).conditionOn R.wordReport
    (R.wordReport_positive_iff.mpr live)

theorem conditionedWords_counts (live : R.law.record.EventPositive R.accepts) :
    ((R.conditionedWords live).map (colourCounts R.weights.length)).SameLaw (R.law.conditionOn R.accepts live) := by
  let base := categoricalWordDistro R.weights R.weightsPositive R.draws
  let key := colourCounts R.weights.length
  have same := multinomial_categorical_correspondence R.draws R.weights R.weightsPositive
  have support := (QProb.equiv_num_pos_iff (same R.accepts)).mpr live
  intro event
  refine QProb.equiv_trans ((R.conditionedWords live).map_probVal key event) ?_
  exact QProb.equiv_trans (QProb.equiv_symm (base.record.map_conditionOn_probVal key R.accepts event support))
    ((same.conditionOn R.accepts support live) event)

/-- Conditional concentration for the actual IID report, rather than a
statement solely about the multinomial presentation. -/
theorem conditional_words_KL_tail (best : R.Fit) (factor : PositiveRatio) :
    let power := factor.pow R.draws
    QProb.LE ((R.conditionedWords (Fit.evidence_positive R best)).record.probVal
      (fun word => R.separated best factor (colourCounts R.weights.length word)))
      ⟨((R.draws + 1) ^ R.weights.length * (R.draws + 1) ^ R.weights.length) * power.den,
        power.num, power.num_pos⟩ := by
  let live := Fit.evidence_positive R best
  let words := R.conditionedWords live
  have same := QProb.equiv_trans (QProb.equiv_symm (words.map_probVal _ _))
    (R.conditionedWords_counts live (R.separated best factor))
  exact QProb.le_congr (QProb.equiv_symm same) (QProb.equiv_refl _) (R.conditional_KL_tail best factor)

/-- Exact and approximate ordered-prefix laws on the full cohort. The
prediction uses the chosen empirical masses, with replacement. -/
def actualPrefix (live : R.law.record.EventPositive R.accepts) (draws : Nat) : Distro (List Nat) :=
  (R.conditionedWords live).map (List.take draws)

def Fit.predict (fit : R.Fit) (draws : Nat) : Distro (List Nat) :=
  categoricalWordDistro fit.counts (fit.size.symm ▸ R.drawsPositive) draws

private def predictionGrid (actual estimate : Distro (List Nat)) : EntropyGrid (List Nat) :=
  let labels := ((actual.record.atoms ++ estimate.record.atoms).map Prod.fst)
  ⟨deduplicate labels, deduplicate_nodup labels⟩

private theorem grid_covers (actual estimate : Distro (List Nat)) :
    (actual.AlmostSurely (fun word => word ∈ (predictionGrid actual estimate).cells)) ∧
    (estimate.AlmostSurely (fun word => word ∈ (predictionGrid actual estimate).cells)) := by
  constructor
  · intro atom listed _
    exact (mem_deduplicate _ _).mpr (List.mem_map_of_mem (List.mem_append_left _ listed))
  · intro atom listed _
    exact (mem_deduplicate _ _).mpr (List.mem_map_of_mem (List.mem_append_right _ listed))

/-- A sharp per-cohort error certificate for every event of the first
`draws` observations. The exact computation can enumerate full words.
It requires a supported report and a prefix within the original size. -/
structure PrefixPrediction (draws : Nat) (within : draws ≤ R.draws) (fit : R.Fit) where
  error : QProb
  covers : ∀ event : Event (List Nat),
    let exactLaw := R.actualPrefix (Fit.evidence_positive R fit) draws
    let approx := Fit.predict R fit draws
    QProb.LE (exactLaw.record.probVal event) (QProb.add (approx.record.probVal event) error) ∧
      QProb.LE (approx.record.probVal event) (QProb.add (exactLaw.record.probVal event) error)
  attainingEvent : Event (List Nat)
  attained :
    let exactLaw := R.actualPrefix (Fit.evidence_positive R fit) draws
    let approx := Fit.predict R fit draws
    QProb.Equiv (exactLaw.record.probVal attainingEvent) (QProb.add (approx.record.probVal attainingEvent) error)

def Fit.prefixPrediction (fit : R.Fit) (draws : Nat) (within : draws ≤ R.draws) :
    R.PrefixPrediction draws within fit := by
  let actual := R.actualPrefix (Fit.evidence_positive R fit) draws
  let estimate := Fit.predict R fit draws
  let grid := predictionGrid actual estimate
  have covered := grid_covers actual estimate
  exact ⟨actual.totalVariation estimate grid,
    actual.event_change_le_totalVariation estimate grid covered.1 covered.2,
    actual.variationEvent estimate, actual.totalVariation_attained estimate grid covered.1 covered.2⟩

inductive PredictionResult (draws : Nat) (within : draws ≤ R.draws) where
  | unsupported (null : ¬ R.law.record.EventPositive R.accepts)
  | predicted (fit : R.Fit) (best : ∀ other : R.Fit, ExactLog.LE (Fit.kl R fit) (Fit.kl R other))
      (certificate : R.PrefixPrediction draws within fit)

/-- Optimize the histogram criterion and evaluate the approximation on
the actual conditioned word law at the declared cohort size. -/
def predict (draws : Nat) (within : draws ≤ R.draws) : R.PredictionResult draws within :=
  match R.select with
  | .unsupported null => .unsupported null
  | .minimum best optimal => .predicted best optimal (Fit.prefixPrediction R best draws within)

end Thesis.Probability.Distros.CohortReport
