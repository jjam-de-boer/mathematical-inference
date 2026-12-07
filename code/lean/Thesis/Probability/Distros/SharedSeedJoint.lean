import Thesis.Probability.Distros.SharedSeedAcceptance

/-!
# Keep the seed label in the proposal record

This finite joint record permits deductions about the unconditional seed
cost and the acceptance rate on the same probability space. Every
seed-output event is evaluated against the actual mixture, so bounds
relate to aggregated label probabilities even when a label carries
several separate ticket entries.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

/-- Attach the actual seed label to each proposal. All the counts in this
joint record have one common positive denominator. -/
def Protocol.tagged [DecidableEq Z] (model : Protocol Z n) : FiniteProbRecord (Z × Word n) :=
  (RecordMixture.ofSelector model.seed.record
    (fun z => (model.component z).map (fun word => (z, word)))).law

private theorem tagged_expectation [DecidableEq Z] (model : Protocol Z n)
    (event : Event (Z × Word n)) :
    SignedRatio.Equiv (model.tagged.probVal event).toSignedRatio
      (model.seed.rationalExpectation (fun z => ((model.component z).probVal
        (fun word => event (z, word))).toSignedRatio)) := by
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event model.seed.record _ event) ?_
  apply model.seed.rationalExpectation_congr
  intro z
  exact QProb.toSignedRatio_congr ((model.component z).map_probVal (fun word => (z, word)) event)

/-- An event may inspect both seed and output. Its probability is a
finite weighted sum of the sections at each distinct seed label. The
weights here are the aggregate masses of the labels, so this identity
also applies to split tickets and null outliers. -/
theorem Protocol.tagged_event [DecidableEq Z] (model : Protocol Z n)
    (event : Event (Z × Word n)) :
    QProb.Equiv (model.tagged.probVal event)
      (QProb.listSum (model.grid.cells.map (fun z =>
        QProb.mul (model.seed.pmf z) ((model.component z).probVal (fun word => event (z, word)))))) := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum]
  refine SignedRatio.equiv_trans (tagged_expectation model event) ?_
  refine SignedRatio.equiv_trans (model.seed.rationalExpectation_grid_pmf model.grid.cells
    model.grid.distinct model.support _) ?_
  rw [List.map_map]
  apply SignedRatio.listSum_map_congr
  intro z
  rw [Function.comp_apply, QProb.toSignedRatio_mul]
  exact SignedRatio.equiv_refl _

/-- An event that only inspects the seed has exactly its seed-law mass.
The assertion is for all Boolean events, including ones true at null
outliers outside the cost grid. -/
theorem Protocol.tagged_seed_marginal [DecidableEq Z] (model : Protocol Z n) (event : Event Z) :
    QProb.Equiv (model.tagged.probVal (fun pair => event pair.1)) (model.seed.record.probVal event) := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (tagged_expectation model _) ?_
  refine SignedRatio.equiv_trans (model.seed.rationalExpectation_congr _ _ (fun z => ?_))
    (model.seed.rationalExpectation_indicator event)
  cases selected : event z
  · simpa only [selected, Bool.false_eq_true, if_false, QProb.toSignedRatio_zero] using
      QProb.toSignedRatio_congr (model.component z).probVal_false
  · simpa only [selected, if_true, QProb.toSignedRatio_one] using
      QProb.toSignedRatio_congr (model.component z).normalization

/-- Erasing the tag preserves the proposal probability of every event. -/
theorem Protocol.tagged_output [DecidableEq Z] (model : Protocol Z n) (event : Event (Word n)) :
    QProb.Equiv (model.tagged.probVal (fun pair => event pair.2)) (model.proposal.probVal event) := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  exact SignedRatio.equiv_trans (tagged_expectation model _)
    (SignedRatio.equiv_symm (RecordMixture.ofSelector_event model.seed.record model.component event))

/-- Read an output event at a specified grid label. The product is
unconditional, so no support proof at that seed is necessary. -/
theorem Protocol.tagged_seed_event [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (listed : z ∈ model.grid.cells) (event : Event (Word n)) :
    QProb.Equiv (model.tagged.probVal (fun pair => singletonEvent z pair.1 && event pair.2))
      (QProb.mul (model.seed.pmf z) ((model.component z).probVal event)) := by
  let f := fun choice => ((model.component choice).probVal event).toSignedRatio
  let response := fun choice => ((model.component choice).probVal
    (fun word => singletonEvent z choice && event word)).toSignedRatio
  have pick (choice : Z) : SignedRatio.Equiv (response choice)
      (if choice = z then f z else SignedRatio.zero) := by
    by_cases same : choice = z
    · subst choice
      simp only [response, f, singletonEvent, decide_true, Bool.true_and, if_true]
      exact SignedRatio.equiv_refl _
    · simp only [response, singletonEvent, decide_eq_false same, Bool.false_and, if_neg same]
      exact QProb.toSignedRatio_congr ((model.component choice).probVal_false)
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (tagged_expectation model _) ?_
  refine SignedRatio.equiv_trans (model.seed.rationalExpectation_grid_pmf model.grid.cells
    model.grid.distinct model.support response) ?_
  rw [QProb.toSignedRatio_mul]
  let term := fun label => SignedRatio.mul (model.seed.pmf label).toSignedRatio (f label)
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr model.grid.cells _
    (fun choice => if choice = z then term z else SignedRatio.zero) (fun choice => ?_))
    (SignedRatio.listSum_list_select model.grid.cells z term model.grid.distinct listed)
  refine SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (pick choice)) ?_
  by_cases same : choice = z
  · subst choice
    simp only [if_true, term]
    exact SignedRatio.equiv_refl _
  · simp only [if_neg same]
    exact SignedRatio.mul_zero _

theorem Protocol.tagged_seed [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (listed : z ∈ model.grid.cells) :
    QProb.Equiv (model.tagged.probVal (fun pair => singletonEvent z pair.1)) (model.seed.pmf z) := by
  have factor := model.tagged_seed_event z listed topEvent
  simp only [topEvent, Bool.and_true] at factor
  exact QProb.equiv_trans factor
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (model.component z).normalization)
      (QProb.mul_one _))

end Thesis.Probability.Distros.SharedSeedAcceptance
