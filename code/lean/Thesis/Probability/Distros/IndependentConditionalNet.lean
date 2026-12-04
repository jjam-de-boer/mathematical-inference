import Thesis.Probability.Distros.CatalogueLogTolerance

/-!
# A finite rational net of fitted supported conditional laws

Each net point comes from independent local selector records. A
feasible chart imposes constraints only on the ratios, and decoding
its scores never changes the local moment equalities. Coverage compares
conditional probabilities for all readout events at once using the
same fitted representative.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct FiniteProbRecord RelativeLogBins

variable {Value : Fin n → Type u}
variable {problem : IndependentMomentProblem Value} {evidence : Event (Assignment n Value)}
variable {grid : Grid}

def LogCandidate.selectors (candidate : problem.LogCandidate evidence grid) : problem.CatalogueSelectors :=
  problem.selectorsOfRaw candidate.realizedWeights candidate.chart.pivot ((qProduct_num_pos_iff _ _).mp candidate.active_pivot.2)

private theorem LogCandidate.selectors_scaled (candidate : problem.LogCandidate evidence grid) (s : problem.CatalogueTuple) :
    QProb.Equiv (QProb.mul (problem.rawScale candidate.realizedWeights) (problem.catalogueProductWeight candidate.selectors s))
      (problem.rawProduct candidate.realizedWeights s) :=
  problem.selectorsOfRaw_scaled _ _ _ _

def LogCandidate.supportedFactors (candidate : problem.LogCandidate evidence grid) : SupportedFactors evidence := by
  let fitted := problem.mixCatalogue candidate.selectors
  refine ⟨fitted, ?_⟩
  apply (QProb.equiv_num_pos_iff (problem.mixCatalogue_event candidate.selectors evidence)).mpr
  exact problem.catalogue_scaled_positive candidate.selectors _ _ candidate.selectors_scaled evidence candidate.chart.pivot
    candidate.active_pivot.2 candidate.active_pivot.1

theorem LogCandidate.fits (candidate : problem.LogCandidate evidence grid) : problem.Fits candidate.supportedFactors.val :=
  problem.mixCatalogue_fits candidate.selectors

variable (problem evidence)

private theorem conditionalValue_relative (point : SupportedFactors evidence) (selectors : problem.CatalogueSelectors)
    (same : ∀ event, QProb.Equiv ((record n Value (problem.mixCatalogue selectors)).probVal event)
      ((record n Value point.val).probVal event))
    (weights : problem.RawCatalogueWeights) (scale : QProb)
    (scaled : ∀ s, QProb.Equiv (QProb.mul scale (problem.catalogueProductWeight selectors s)) (problem.rawProduct weights s))
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (supported : 0 < (problem.catalogueEventMass evidence pivot).num)
    (event : Event (Assignment n Value)) :
    QProb.Equiv (point.conditionalValue event)
      (QProb.div (problem.relativeJoint evidence (fun s => evidence s && event s) weights pivot positive)
        (problem.relativeJoint evidence evidence weights pivot positive)
        (problem.relativeJoint_supported evidence weights pivot positive supported)) := by
  let joint := fun s => evidence s && event s
  have eventLaw (query : Event (Assignment n Value)) :=
    QProb.equiv_trans (QProb.equiv_symm (same query)) (problem.mixCatalogue_event selectors query)
  have weightedPositive := (QProb.equiv_num_pos_iff (eventLaw evidence)).mp point.property
  refine QProb.equiv_trans ((record n Value point.val).conditionOn_probVal evidence event point.property) ?_
  refine QProb.equiv_trans (QProb.div_congr (eventLaw joint) (eventLaw evidence) point.property weightedPositive) ?_
  exact problem.catalogue_relative_ratio selectors weights scale scaled evidence joint
    (fun s included => (Bool.and_eq_true_iff.mp included).1) pivot positive supported

/-- Every returned point is supported, and its factors fit the same
exact district moment rows. The list is computed independently of any
input law used in the coverage theorem. -/
def conditionalNet (tolerance : QProb) : List {point : SupportedFactors evidence // problem.Fits point.val} :=
  (problem.logCandidates evidence (problem.coverageGrid evidence tolerance)).map
    (fun candidate => ⟨candidate.supportedFactors, candidate.fits⟩)

/-- An arbitrary supported fit is close to some point in the actual net.
The witness compares every Boolean event of the conditional joint
record, which includes all singleton events of any finite readout. -/
theorem conditionalNet_covers (tolerance : QProb) (positive : 0 < tolerance.num)
    (point : SupportedFactors evidence) (fit : problem.Fits point.val) :
    ∃ candidate ∈ problem.conditionalNet evidence tolerance, ∀ event,
      QProb.LE (point.conditionalValue event) (QProb.add (candidate.val.conditionalValue event) tolerance) ∧
      QProb.LE (candidate.val.conditionalValue event) (QProb.add (point.conditionalValue event) tolerance) := by
  let selectors := problem.selectCatalogue point.val fit
  have same := problem.selectCatalogue_sameLaw point.val fit
  have supported := (QProb.equiv_num_pos_iff (QProb.equiv_trans (QProb.equiv_symm (same evidence))
    (problem.mixCatalogue_event selectors evidence))).mp point.property
  let grid := problem.coverageGrid evidence tolerance
  obtain ⟨candidate, listed, sourcePositive, close⟩ := problem.logCandidates_profile_cover evidence grid selectors supported
  let fitted := candidate.supportedFactors
  refine ⟨⟨fitted, candidate.fits⟩, List.mem_map.mpr ⟨candidate, listed, rfl⟩, fun event => ?_⟩
  let joint := fun s => evidence s && event s
  have included (s : Assignment n Value) (isJoint : joint s = true) : evidence s = true :=
    (Bool.and_eq_true_iff.mp isJoint).1
  let pivot := candidate.chart.pivot
  let original := problem.rawOfSelectors selectors
  let rebuilt := candidate.realizedWeights
  let repPositive := candidate.active_pivot.2
  let pivotEvidence := candidate.active_pivot.1
  have sourceRatio := problem.conditionalValue_relative evidence point selectors same original QProb.one
    (fun s => QProb.one_mul (problem.catalogueProductWeight selectors s)) pivot sourcePositive pivotEvidence event
  have testedRatio := problem.conditionalValue_relative evidence fitted candidate.selectors (fun _ => QProb.equiv_refl _)
    rebuilt (problem.rawScale rebuilt) candidate.selectors_scaled pivot repPositive pivotEvidence event
  have first := problem.relative_probability_le_add evidence joint included original rebuilt pivot sourcePositive repPositive
    pivotEvidence grid.error (fun s _ => (close s).1) (fun s _ => (close s).2)
  have second := problem.relative_probability_le_add evidence joint included rebuilt original pivot repPositive sourcePositive
    pivotEvidence grid.error (fun s _ => (close s).2) (fun s _ => (close s).1)
  have small := problem.coverageGrid_readout_error evidence tolerance positive pivot pivotEvidence
  exact ⟨QProb.le_congr (QProb.equiv_symm sourceRatio)
      (QProb.add_congr (QProb.equiv_symm testedRatio) (QProb.equiv_refl _))
      (QProb.le_trans first (QProb.add_le_add (QProb.le_refl _) small)),
    QProb.le_congr (QProb.equiv_symm testedRatio)
      (QProb.add_congr (QProb.equiv_symm sourceRatio) (QProb.equiv_refl _))
      (QProb.le_trans second (QProb.add_le_add (QProb.le_refl _) small))⟩

end Thesis.Probability.Distros.IndependentMomentProblem
