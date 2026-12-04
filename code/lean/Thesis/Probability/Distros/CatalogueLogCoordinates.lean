import Thesis.Probability.Distros.CatalogueRelativeProfiles
import Thesis.Probability.RelativeLogFeasibility

/-!
# Catalogue tuples as linear log weight expressions

The feasibility solver takes coordinates indexed by a single finite
ordinal. The coordinate list below pairs each district with each one
of its own catalogue indices. It preserves the dependent local sizes.
Inactive coordinates can take arbitrary positive values internally:
no active monomial reads them, and decoding their mask writes exact
zero local weights.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

abbrev WeightCoordinate := Sigma problem.CatalogueIndex

def weightCoordinates : List problem.WeightCoordinate :=
  (List.finRange n).flatMap (fun i =>
    (List.finRange (problem.localProblem i).supportPoints.length).map (fun j => ⟨i, j⟩))

theorem mem_weightCoordinates (c : problem.WeightCoordinate) : c ∈ problem.weightCoordinates :=
  List.mem_flatMap.mpr ⟨c.1, List.mem_finRange _, List.mem_map.mpr ⟨c.2, List.mem_finRange _, rfl⟩⟩

abbrev CoordinateIndex := Fin problem.weightCoordinates.length

def coordinateIndex (c : problem.WeightCoordinate) : problem.CoordinateIndex :=
  ⟨problem.weightCoordinates.idxOf c, List.idxOf_lt_length_of_mem (problem.mem_weightCoordinates c)⟩

theorem weightCoordinates_get_index (c : problem.WeightCoordinate) :
    problem.weightCoordinates.get (problem.coordinateIndex c) = c := by
  apply eq_of_beq
  exact List.findIdx_getElem (p := (· == c)) (w := (problem.coordinateIndex c).isLt)

def positiveCoordinates (weights : problem.RawCatalogueWeights) (j : problem.CoordinateIndex) : PositiveRatio :=
  let c := problem.weightCoordinates.get j
  let weight := weights c.1 c.2
  if positive : 0 < weight.num then ⟨weight.num, weight.den, positive, weight.den_pos⟩ else PositiveRatio.one

theorem positiveCoordinates_at (weights : problem.RawCatalogueWeights) (i : Fin n) (j : problem.CatalogueIndex i)
    (positive : 0 < (weights i j).num) :
    QProb.Equiv ((problem.positiveCoordinates weights (problem.coordinateIndex ⟨i, j⟩)).toQProb) (weights i j) := by
  unfold positiveCoordinates
  rw [problem.weightCoordinates_get_index]
  simp only [dif_pos positive, PositiveRatio.toQProb, QProb.Equiv]

/-- Masked-off coordinates are zero in the recovered law even though
the integer-power map itself always yields positive numbers. -/
def maskedWeights (mask : problem.PositiveMask) (coordinates : problem.CoordinateIndex → PositiveRatio) :
    problem.RawCatalogueWeights :=
  fun i j => if mask i j then (coordinates (problem.coordinateIndex ⟨i, j⟩)).toQProb else QProb.zero

theorem maskedWeights_mask (mask : problem.PositiveMask) (coordinates : problem.CoordinateIndex → PositiveRatio) :
    problem.maskOf (problem.maskedWeights mask coordinates) = mask := by
  funext i j
  unfold maskOf maskedWeights
  cases mask i j with
  | false => rfl
  | true => exact decide_eq_true (coordinates (problem.coordinateIndex ⟨i, j⟩)).num_pos

private def productTerm (variables : Nat) :
    (count : Nat) → (Fin count → Fin variables) → PositiveMonomial variables
  | 0, _ => .one
  | count + 1, index => .times (.coordinate (index (Fin.last count)))
      (productTerm variables count (fun i => index i.castSucc))

private theorem productTerm_evaluate (variables count : Nat) (index : Fin count → Fin variables)
    (coordinates : Fin variables → PositiveRatio) :
    ((productTerm variables count index).evaluate coordinates).toQProb =
      qProduct count (fun i => (coordinates (index i)).toQProb) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [productTerm, PositiveMonomial.evaluate, qProduct]
    change QProb.mul ((coordinates (index (Fin.last count))).toQProb)
      (((productTerm variables count (fun i => index i.castSucc)).evaluate coordinates).toQProb) = _
    rw [ih]

def tupleTerm (s : problem.CatalogueTuple) : PositiveMonomial problem.weightCoordinates.length :=
  productTerm _ n (fun i => problem.coordinateIndex ⟨i, s i⟩)

def relativeTerm (pivot s : problem.CatalogueTuple) : PositiveMonomial problem.weightCoordinates.length :=
  .times (problem.tupleTerm s) (.inverse (problem.tupleTerm pivot))

private theorem tupleTerm_matches (s : problem.CatalogueTuple) (weights : problem.RawCatalogueWeights)
    (coordinates : problem.CoordinateIndex → PositiveRatio)
    (aligned : ∀ i, QProb.Equiv (coordinates (problem.coordinateIndex ⟨i, s i⟩)).toQProb (weights i (s i))) :
    QProb.Equiv ((problem.tupleTerm s).evaluate coordinates).toQProb (problem.rawProduct weights s) := by
  unfold tupleTerm rawProduct
  rw [productTerm_evaluate]
  exact qProduct_congr _ aligned

/-- At every active tuple the monomial is exactly its relative weight.
The pivot supplies a positive denominator and the inactive zeroes are
dealt with by the separate mask. -/
theorem relativeTerm_matches (evidence : Event (Assignment n Value)) (weights : problem.RawCatalogueWeights)
    (coordinates : problem.CoordinateIndex → PositiveRatio)
    (aligned : ∀ i j, 0 < (weights i j).num →
      QProb.Equiv (coordinates (problem.coordinateIndex ⟨i, j⟩)).toQProb (weights i j))
    (pivot s : problem.CatalogueTuple) (positive : 0 < (problem.rawProduct weights pivot).num)
    (active : s ∈ problem.activeTuples evidence (problem.maskOf weights)) :
    QProb.Equiv ((problem.relativeTerm pivot s).evaluate coordinates).toQProb
      (problem.relativeWeights evidence weights pivot positive s) := by
  have supported := (problem.mem_activeTuples_weights evidence weights s).mp active
  have numerator := problem.tupleTerm_matches s weights coordinates
    (fun i => aligned i (s i) ((qProduct_num_pos_iff _ _).mp supported.2 i))
  have denominator := problem.tupleTerm_matches pivot weights coordinates
    (fun i => aligned i (pivot i) ((qProduct_num_pos_iff _ _).mp positive i))
  rw [relativeWeights, if_pos supported.1]
  exact QProb.div_congr numerator denominator ((problem.tupleTerm pivot).evaluate coordinates).num_pos positive

theorem maskedWeights_at_positive (mask : problem.PositiveMask) (coordinates : problem.CoordinateIndex → PositiveRatio)
    (i : Fin n) (j : problem.CatalogueIndex i) (positive : 0 < (problem.maskedWeights mask coordinates i j).num) :
    QProb.Equiv (coordinates (problem.coordinateIndex ⟨i, j⟩)).toQProb (problem.maskedWeights mask coordinates i j) := by
  by_cases active : mask i j = true
  · rw [maskedWeights, if_pos active]
    exact QProb.equiv_refl _
  · rw [maskedWeights, if_neg active] at positive
    exact (Nat.lt_irrefl 0 positive).elim

end Thesis.Probability.Distros.IndependentMomentProblem
