import Thesis.Probability.Distros.CatalogueLogSearch

/-!
# Coverage of every rational input profile

The input's support mask is explicitly represented in the search.
Among its evidence-supporting tuples we take a greatest raw product.
This comparison uses the unweighted products. The largest term of the
evidence-weighted sum would have a different role and need not bound
all relative products by one. Ties and exact bin boundaries cause no
loss because the search includes the chosen pivot and uses closed bins.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct RelativeLogBins

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)
variable (evidence : Event (Assignment n Value)) (grid : Grid)

theorem logCandidates_profile_cover (selectors : problem.CatalogueSelectors)
    (supported : 0 < (problem.catalogueWeightedMass selectors evidence).num) :
    ∃ candidate ∈ problem.logCandidates evidence grid,
      ∃ sourcePositive : 0 < (problem.rawProduct (problem.rawOfSelectors selectors) candidate.chart.pivot).num,
        ∀ s,
          let original := problem.relativeWeights evidence (problem.rawOfSelectors selectors) candidate.chart.pivot sourcePositive s
          let rebuilt := problem.relativeWeights evidence candidate.realizedWeights candidate.chart.pivot candidate.active_pivot.2 s
          QProb.LE original (QProb.add rebuilt grid.error) ∧ QProb.LE rebuilt (QProb.add original grid.error) := by
  letI : DecidableEq problem.CatalogueTuple :=
    assignmentDecidableEq n problem.CatalogueIndex (fun _ => inferInstance)
  let weights := problem.rawOfSelectors selectors
  let mask := problem.maskOf weights
  obtain ⟨found, available⟩ := problem.exists_activeTuple selectors evidence supported
  change found ∈ problem.activeTuples evidence mask at available
  cases all : problem.activeTuples evidence mask with
  | nil =>
    rw [all] at available
    exact (List.not_mem_nil available).elim
  | cons first later =>
    let best := maximizing (fun s => (problem.rawProduct weights s).toSignedRatio) first later
    have pivotActive : best.val ∈ problem.activeTuples evidence mask := by rw [all]; exact best.property.1
    let chart : problem.PivotChart evidence := ⟨mask, best.val, pivotActive⟩
    have sourcePivot := (problem.mem_activeTuples_weights evidence weights chart.pivot).mp chart.active
    let coordinates := problem.positiveCoordinates weights
    have sourceRatio (s : problem.CatalogueTuple) (active : s ∈ problem.activeTuples evidence mask) :
        QProb.Equiv ((problem.relativeTerm chart.pivot s).evaluate coordinates).toQProb
          (problem.relativeWeights evidence weights chart.pivot sourcePivot.2 s) :=
      problem.relativeTerm_matches evidence weights coordinates (problem.positiveCoordinates_at weights) chart.pivot s sourcePivot.2 active
    have bounded (i : Fin chart.others.length) :
        PositiveRatio.LE ((chart.terms i).evaluate coordinates) PositiveRatio.one := by
      let s := chart.others.get i
      have active := (chart.mem_others s).mp (List.get_mem _ i) |>.1
      have compared : QProb.LE (problem.rawProduct weights s) (problem.rawProduct weights chart.pivot) := by
        apply (SignedRatio.toSignedRatio_le_iff _ _).mp
        apply best.property.2
        rwa [← all]
      have ratioBound : QProb.LE (problem.relativeWeights evidence weights chart.pivot sourcePivot.2 s) QProb.one := by
        rw [relativeWeights, if_pos ((problem.mem_activeTuples_weights evidence weights s).mp active).1]
        exact QProb.div_le_one_of_le _ _ sourcePivot.2 compared
      exact QProb.le_congr (QProb.equiv_symm (sourceRatio s active)) (QProb.equiv_refl _) ratioBound
    obtain ⟨rep, listed, covers⟩ := chart_cover (grid := grid) chart coordinates bounded
    let candidate : problem.LogCandidate evidence grid := ⟨chart, rep⟩
    have sameActive : problem.activeTuples evidence (problem.maskOf candidate.realizedWeights) =
        problem.activeTuples evidence mask := by rw [candidate.realized_mask]
    have rebuiltRatio (s : problem.CatalogueTuple) (active : s ∈ problem.activeTuples evidence mask) :
        QProb.Equiv ((problem.relativeTerm chart.pivot s).evaluate candidate.realizedCoordinates).toQProb
          (problem.relativeWeights evidence candidate.realizedWeights chart.pivot candidate.active_pivot.2 s) := by
      apply problem.relativeTerm_matches evidence _ _ _ _ _ _ (by rw [sameActive]; exact active)
      exact problem.maskedWeights_at_positive chart.mask candidate.realizedCoordinates
    refine ⟨candidate, listed, sourcePivot.2, fun s => ?_⟩
    let original := problem.relativeWeights evidence weights chart.pivot sourcePivot.2 s
    let rebuilt := problem.relativeWeights evidence candidate.realizedWeights chart.pivot candidate.active_pivot.2 s
    have transport {x y : QProb} (left : QProb.Equiv x original) (right : QProb.Equiv y rebuilt)
        (nearFirst : QProb.LE x (QProb.add y grid.error)) (nearSecond : QProb.LE y (QProb.add x grid.error)) :
        QProb.LE original (QProb.add rebuilt grid.error) ∧ QProb.LE rebuilt (QProb.add original grid.error) :=
      ⟨QProb.le_congr left (QProb.add_congr right (QProb.equiv_refl _)) nearFirst,
        QProb.le_congr right (QProb.add_congr left (QProb.equiv_refl _)) nearSecond⟩
    by_cases atPivot : s = chart.pivot
    · subst s
      exact transport
        (QProb.equiv_symm (problem.relativeWeights_pivot evidence weights chart.pivot sourcePivot.2 sourcePivot.1))
        (QProb.equiv_symm (problem.relativeWeights_pivot evidence _ chart.pivot candidate.active_pivot.2 candidate.active_pivot.1))
        (QProb.le_add_left _ _) (QProb.le_add_left _ _)
    · by_cases active : s ∈ problem.activeTuples evidence mask
      · obtain ⟨i, equal⟩ := List.mem_iff_get.mp ((chart.mem_others s).mpr ⟨active, atPivot⟩)
        subst s
        let firstRatio := (chart.terms i).evaluate coordinates
        let secondRatio := (chart.terms i).evaluate candidate.realizedCoordinates
        have first := grid.le_add_error _ _ (rep.bins i) firstRatio secondRatio (covers i).1 (covers i).2
        have second := grid.le_add_error _ _ (rep.bins i) secondRatio firstRatio (covers i).2 (covers i).1
        exact transport (sourceRatio _ active) (rebuiltRatio _ active) first second
      · have rebuiltAbsent : s ∉ problem.activeTuples evidence (problem.maskOf candidate.realizedWeights) := by
          rwa [sameActive]
        exact transport
          (QProb.equiv_symm (problem.relativeWeights_zero evidence weights chart.pivot sourcePivot.2 s active))
          (QProb.equiv_symm (problem.relativeWeights_zero evidence _ chart.pivot candidate.active_pivot.2 s rebuiltAbsent))
          (QProb.zero_le _) (QProb.zero_le _)

end Thesis.Probability.Distros.IndependentMomentProblem
