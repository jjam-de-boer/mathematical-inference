import Thesis.Probability.FiniteProductSupportLaw
import Thesis.Probability.Distros.CatalogueSelectorWeights
import Thesis.Probability.Distros.IndependentConditionalBounds
import Thesis.Probability.RelativeWeightNormalization
import Thesis.Probability.FiniteRecordConsistencyBounds

/-!
# Relative weights for supported conditional catalogue products

A conditional readout depends on the active tuple ratios and their fixed
evidence and joint coefficients. A pivot with positive evidence and
positive weight contributes its entire evidence coefficient after
rescaling. That coefficient stays fixed while either original evidence
probability may be arbitrarily close to zero.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct FiniteProbRecord RelativeWeightNormalization

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

abbrev PositiveMask := (i : Fin n) → problem.CatalogueIndex i → Bool

def maskOf (weights : problem.RawCatalogueWeights) : problem.PositiveMask :=
  fun i j => decide (0 < (weights i j).num)

def activeTuples (evidence : Event (Assignment n Value)) (mask : problem.PositiveMask) : List problem.CatalogueTuple :=
  problem.catalogueTuples.filter (fun s =>
    decide (0 < (problem.catalogueEventMass evidence s).num ∧ ∀ i, mask i (s i) = true))

theorem mem_activeTuples (evidence : Event (Assignment n Value)) (mask : problem.PositiveMask)
    (s : problem.CatalogueTuple) :
    s ∈ problem.activeTuples evidence mask ↔
      0 < (problem.catalogueEventMass evidence s).num ∧ ∀ i, mask i (s i) = true := by
  unfold activeTuples
  simp only [List.mem_filter, decide_eq_true_eq, problem.mem_catalogueTuples s, true_and]

theorem mem_activeTuples_weights (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (s : problem.CatalogueTuple) :
    s ∈ problem.activeTuples evidence (problem.maskOf weights) ↔
      0 < (problem.catalogueEventMass evidence s).num ∧ 0 < (problem.rawProduct weights s).num := by
  rw [mem_activeTuples, rawProduct, qProduct_num_pos_iff]
  simp only [maskOf, decide_eq_true_eq]

def rawOfSelectors (selectors : problem.CatalogueSelectors) : problem.RawCatalogueWeights :=
  fun i j => (selectors i).probVal (singletonEvent j)

private theorem positive_term_of_positive_sum (tuples : List A) (weights coefficient : A → QProb)
    (positive : 0 < (weightedSum tuples weights coefficient).num) :
    ∃ s ∈ tuples, 0 < (weights s).num ∧ 0 < (coefficient s).num := by
  induction tuples with
  | nil => exact (Nat.lt_irrefl 0 positive).elim
  | cons first rest ih =>
    change 0 < (weights first).num * (coefficient first).num * (weightedSum rest weights coefficient).den +
      (weightedSum rest weights coefficient).num * ((weights first).den * (coefficient first).den) at positive
    rcases Nat.eq_zero_or_pos (weightedSum rest weights coefficient).num with empty | nonempty
    · simp only [empty, Nat.zero_mul, Nat.add_zero] at positive
      have supported := Nat.pos_of_mul_pos_right positive
      exact ⟨first, List.mem_cons_self, Nat.pos_of_mul_pos_right supported, Nat.pos_of_mul_pos_left supported⟩
    · obtain ⟨s, listed, rawPositive, evidencePositive⟩ := ih nonempty
      exact ⟨s, List.mem_cons_of_mem _ listed, rawPositive, evidencePositive⟩

theorem exists_activeTuple (selectors : problem.CatalogueSelectors) (evidence : Event (Assignment n Value))
    (positive : 0 < (problem.catalogueWeightedMass selectors evidence).num) :
    ∃ s, s ∈ problem.activeTuples evidence (problem.maskOf (problem.rawOfSelectors selectors)) := by
  let weights := problem.rawOfSelectors selectors
  have found := positive_term_of_positive_sum problem.catalogueTuples (problem.rawProduct weights)
    (problem.catalogueEventMass evidence) positive
  obtain ⟨s, _, weight, supported⟩ := found
  exact ⟨s, (problem.mem_activeTuples_weights evidence weights s).mpr ⟨supported, weight⟩⟩

/-- Ratio to the pivot when the tuple can contribute to the evidence.
The precise convention at null coefficients keeps the profile bounded
and makes the positive-weight chart independent of irrelevant tuples. -/
def relativeWeights (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num) (s : problem.CatalogueTuple) : QProb :=
  if 0 < (problem.catalogueEventMass evidence s).num then
    QProb.div (problem.rawProduct weights s) (problem.rawProduct weights pivot) positive
  else QProb.zero

theorem relativeWeights_pivot (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (supported : 0 < (problem.catalogueEventMass evidence pivot).num) :
    QProb.Equiv (problem.relativeWeights evidence weights pivot positive pivot) QProb.one := by
  rw [relativeWeights, if_pos supported]
  exact QProb.div_self _ positive

theorem relativeWeights_zero (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (s : problem.CatalogueTuple) (excluded : s ∉ problem.activeTuples evidence (problem.maskOf weights)) :
    QProb.Equiv (problem.relativeWeights evidence weights pivot positive s) QProb.zero := by
  have absent := fun current => excluded ((problem.mem_activeTuples_weights evidence weights s).mpr current)
  unfold relativeWeights
  split
  · rename_i supported
    have zero : (problem.rawProduct weights s).num = 0 := by
      by_cases existsWeight : 0 < (problem.rawProduct weights s).num
      · exact (absent ⟨supported, existsWeight⟩).elim
      · omega
    simp only [QProb.Equiv, QProb.div, QProb.zero, zero, Nat.zero_mul]
  · exact QProb.equiv_refl _

def relativeJoint (evidence : Event (Assignment n Value)) (event : Event (Assignment n Value))
    (weights : problem.RawCatalogueWeights) (pivot : problem.CatalogueTuple)
    (positive : 0 < (problem.rawProduct weights pivot).num) : QProb :=
  weightedSum problem.catalogueTuples (problem.relativeWeights evidence weights pivot positive)
    (problem.catalogueEventMass event)

theorem evidence_le_relativeJoint (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (supported : 0 < (problem.catalogueEventMass evidence pivot).num) :
    QProb.LE (problem.catalogueEventMass evidence pivot) (problem.relativeJoint evidence evidence weights pivot positive) :=
  coefficient_le_weightedSum _ _ _ _ (problem.mem_catalogueTuples pivot)
    (problem.relativeWeights_pivot evidence weights pivot positive supported)

theorem relativeJoint_supported (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (supported : 0 < (problem.catalogueEventMass evidence pivot).num) :
    0 < (problem.relativeJoint evidence evidence weights pivot positive).num :=
  QProb.num_pos_of_le (problem.evidence_le_relativeJoint evidence weights pivot positive supported) supported

theorem catalogueEventMass_mono (first second : Event (Assignment n Value))
    (includes : ∀ s, first s = true → second s = true) (tuple : problem.CatalogueTuple) :
    QProb.LE (problem.catalogueEventMass first tuple) (problem.catalogueEventMass second tuple) :=
  (record n Value (fun i => problem.catalogueRecord i (tuple i))).probVal_mono first second includes

theorem relativeJoint_mono (evidence : Event (Assignment n Value)) (first second : Event (Assignment n Value))
    (includes : ∀ s, first s = true → second s = true)
    (weights : problem.RawCatalogueWeights) (pivot : problem.CatalogueTuple)
    (positive : 0 < (problem.rawProduct weights pivot).num) :
    QProb.LE (problem.relativeJoint evidence first weights pivot positive) (problem.relativeJoint evidence second weights pivot positive) :=
  weightedSum_mono_coefficient _ _ _ _ (fun s _ => problem.catalogueEventMass_mono first second includes s)

theorem scale_relativeJoint (evidence event : Event (Assignment n Value))
    (includes : ∀ s, event s = true → evidence s = true)
    (weights : problem.RawCatalogueWeights) (pivot : problem.CatalogueTuple)
    (positive : 0 < (problem.rawProduct weights pivot).num) :
    QProb.Equiv (QProb.mul (problem.rawProduct weights pivot) (problem.relativeJoint evidence event weights pivot positive))
      (weightedSum problem.catalogueTuples (problem.rawProduct weights) (problem.catalogueEventMass event)) := by
  apply scale_weightedSum
  intro s
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) ?_
  by_cases supported : 0 < (problem.catalogueEventMass evidence s).num
  · rw [relativeWeights, if_pos supported]
    exact QProb.mul_congr (QProb.mul_div_cancel _ _ positive) (QProb.equiv_refl _)
  · have evidenceNull : (problem.catalogueEventMass evidence s).num = 0 := by omega
    have jointNull : (problem.catalogueEventMass event s).num = 0 := by
      have bound := problem.catalogueEventMass_mono event evidence includes s
      by_cases present : 0 < (problem.catalogueEventMass event s).num
      · have absurd := QProb.num_pos_of_le bound present
        rw [evidenceNull] at absurd
        exact (Nat.lt_irrefl 0 absurd).elim
      · omega
    simp only [QProb.Equiv, QProb.mul, jointNull, Nat.mul_zero, Nat.zero_mul]

/-- Two selector presentations may be used here. For an input law,
the weights are its actual selector singleton masses and the scale
is one. For a chart representative, local normalization supplies
the product of the normalizing denominators. -/
theorem catalogue_scaled_weightedMass (selectors : problem.CatalogueSelectors)
    (weights : problem.RawCatalogueWeights) (scale : QProb)
    (scaled : ∀ s, QProb.Equiv (QProb.mul scale (problem.catalogueProductWeight selectors s)) (problem.rawProduct weights s))
    (event : Event (Assignment n Value)) :
    QProb.Equiv (QProb.mul scale (problem.catalogueWeightedMass selectors event))
      (weightedSum problem.catalogueTuples (problem.rawProduct weights) (problem.catalogueEventMass event)) := by
  apply scale_weightedSum
  intro s
  exact QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.mul_congr (scaled s) (QProb.equiv_refl _))

theorem catalogue_scaled_positive (selectors : problem.CatalogueSelectors)
    (weights : problem.RawCatalogueWeights) (scale : QProb)
    (scaled : ∀ s, QProb.Equiv (QProb.mul scale (problem.catalogueProductWeight selectors s)) (problem.rawProduct weights s))
    (evidence : Event (Assignment n Value)) (pivot : problem.CatalogueTuple)
    (positive : 0 < (problem.rawProduct weights pivot).num) (supported : 0 < (problem.catalogueEventMass evidence pivot).num) :
    0 < (problem.catalogueWeightedMass selectors evidence).num := by
  have rescaledPositive := problem.relativeJoint_supported evidence weights pivot positive supported
  have rawPositive := (QProb.equiv_num_pos_iff (problem.scale_relativeJoint evidence evidence (fun _ same => same)
    weights pivot positive)).mp (Nat.mul_pos positive rescaledPositive)
  have old := (QProb.equiv_num_pos_iff (problem.catalogue_scaled_weightedMass selectors weights scale scaled evidence)).mpr rawPositive
  exact Nat.pos_of_mul_pos_left old

theorem catalogue_relative_ratio (selectors : problem.CatalogueSelectors)
    (weights : problem.RawCatalogueWeights) (scale : QProb)
    (scaled : ∀ s, QProb.Equiv (QProb.mul scale (problem.catalogueProductWeight selectors s)) (problem.rawProduct weights s))
    (evidence event : Event (Assignment n Value)) (includes : ∀ s, event s = true → evidence s = true)
    (pivot : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (supported : 0 < (problem.catalogueEventMass evidence pivot).num) :
    QProb.Equiv
      (QProb.div (problem.catalogueWeightedMass selectors event) (problem.catalogueWeightedMass selectors evidence)
        (problem.catalogue_scaled_positive selectors weights scale scaled evidence pivot positive supported))
      (QProb.div (problem.relativeJoint evidence event weights pivot positive) (problem.relativeJoint evidence evidence weights pivot positive)
        (problem.relativeJoint_supported evidence weights pivot positive supported)) := by
  have rawPositive := (QProb.equiv_num_pos_iff (problem.scale_relativeJoint evidence evidence (fun _ same => same)
    weights pivot positive)).mp (Nat.mul_pos positive (problem.relativeJoint_supported evidence weights pivot positive supported))
  exact QProb.equiv_trans
    (div_equiv_of_scale scale _ _ _ _ _ rawPositive
      (problem.catalogue_scaled_weightedMass selectors weights scale scaled event)
      (problem.catalogue_scaled_weightedMass selectors weights scale scaled evidence))
    (QProb.equiv_symm (div_equiv_of_scale (problem.rawProduct weights pivot) _ _ _ _ _ rawPositive
      (problem.scale_relativeJoint evidence event includes weights pivot positive)
      (problem.scale_relativeJoint evidence evidence (fun _ same => same) weights pivot positive)))

/-- The profile controls both directions of the approximation because
it controls both unnormalized sums, and both rescaled evidence masses
have the pivot evidence coefficient as a common lower bound. -/
theorem relative_probability_le_add (evidence event : Event (Assignment n Value))
    (includes : ∀ s, event s = true → evidence s = true)
    (first second : problem.RawCatalogueWeights) (pivot : problem.CatalogueTuple)
    (firstPositive : 0 < (problem.rawProduct first pivot).num)
    (secondPositive : 0 < (problem.rawProduct second pivot).num)
    (supported : 0 < (problem.catalogueEventMass evidence pivot).num)
    (delta : QProb)
    (forward : ∀ s ∈ problem.catalogueTuples, QProb.LE (problem.relativeWeights evidence first pivot firstPositive s)
      (QProb.add (problem.relativeWeights evidence second pivot secondPositive s) delta))
    (backward : ∀ s ∈ problem.catalogueTuples, QProb.LE (problem.relativeWeights evidence second pivot secondPositive s)
      (QProb.add (problem.relativeWeights evidence first pivot firstPositive s) delta)) :
    let coefficient := problem.catalogueEventMass evidence
    let error := QProb.mul delta (QProb.listSum (problem.catalogueTuples.map coefficient))
    QProb.LE
      (QProb.div (problem.relativeJoint evidence event first pivot firstPositive) (problem.relativeJoint evidence evidence first pivot firstPositive)
        (problem.relativeJoint_supported evidence first pivot firstPositive supported))
      (QProb.add
        (QProb.div (problem.relativeJoint evidence event second pivot secondPositive) (problem.relativeJoint evidence evidence second pivot secondPositive)
          (problem.relativeJoint_supported evidence second pivot secondPositive supported))
        (QProb.div (QProb.add error error) (coefficient pivot) supported)) := by
  apply div_le_add_of_close
  · exact problem.evidence_le_relativeJoint evidence first pivot firstPositive supported
  · exact problem.relativeJoint_mono evidence _ _ includes second pivot secondPositive
  · exact weightedSum_le_add_of_close _ _ _ _ _ delta (fun s _ =>
      problem.catalogueEventMass_mono event evidence includes s) forward
  · exact weightedSum_le_add_of_close _ _ _ _ _ delta (fun _ _ => QProb.le_refl _) backward


end Thesis.Probability.Distros.IndependentMomentProblem
