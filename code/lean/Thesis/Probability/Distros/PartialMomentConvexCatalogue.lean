import Thesis.Probability.Distros.PartialMomentSupportBounds
import Thesis.Probability.Distros.RationalLinearImage

/-!
# Exact convex decomposition over a moment support catalogue

The finite support catalogue already supplies a point as good as any
feasible vector for each integer linear objective. That theorem alone
does not return a common mixture weight vector for all coordinates at
once. Here we write the convex hull as an exact projection of a
simplex, with each output coordinate scaled by a positive common
denominator. Every projected inequality holds on all catalogue points.
Linear objective coverage then proves it on every feasible point, and
the constructive lifting algorithm returns actual rational weights.

The construction uses exact moment rows through the existing
support-catalogue theorem. The catalogue can contain redundant
representatives. Its entries need not first be tested for extremality.
-/

namespace Thesis.Probability.Distros.PartialMomentProblem

open RationalLinear SignedRatio

private def unitMass (selected : Fin n) (i : Fin n) : SignedRatio :=
  if i = selected then one else zero

private theorem dot_unitMass (selected : Fin n) (response : Fin n → Int) :
    Equiv (dot n response (unitMass selected)) (scaleInt (response selected) one) := by
  refine equiv_trans (dot_sum n response _) ?_
  refine equiv_trans (listSum_map_congr (List.finRange n) _
    (fun i => if i = selected then scaleInt (response selected) one else zero) ?_)
    (listSum_list_select _ selected (fun i => scaleInt (response i) one) (finRange_nodup _) (List.mem_finRange _))
  intro i
  by_cases same : i = selected
  · subst i
    simp only [unitMass, if_true]
    exact equiv_refl _
  · simp only [unitMass, if_neg same]
    exact scaleInt_zero _

private theorem unitMass_simplex (selected : Fin n) : Simplex (unitMass selected) :=
  ⟨fun i => by by_cases same : i = selected <;> simp only [unitMass, same, if_true, if_false] <;> decide,
    equiv_trans (dot_unitMass selected _) (one_scaleInt _)⟩

private abbrev catalogueSize (problem : PartialMomentProblem A) : Nat := problem.supportPoints.length

private def sampleCell (problem : PartialMomentProblem A)
    (j : Fin problem.catalogueSize) (cell : Fin problem.cells.length) : SignedRatio :=
  (problem.supportPoints.get j).2.values cell

private def clearing (problem : PartialMomentProblem A) (cell : Fin problem.cells.length) :=
  FiniteDenominatorClearing.clear (fun j => problem.sampleCell j cell)

private def hullMap (problem : PartialMomentProblem A) (cell : Fin problem.cells.length) (j : Fin problem.catalogueSize) : Int :=
  (problem.clearing cell).numerator j

private def scaledPoint (problem : PartialMomentProblem A) (point : Fin problem.cells.length → SignedRatio)
    (cell : Fin problem.cells.length) : SignedRatio :=
  scaleInt ((problem.clearing cell).denominator : Int) (point cell)

private theorem scaledSample (problem : PartialMomentProblem A) (j : Fin problem.catalogueSize) (cell : Fin problem.cells.length) :
    Equiv (problem.scaledPoint (problem.sampleCell j) cell)
      (scaleInt (problem.hullMap cell j) one) := by
  have represents := (problem.clearing cell).represents j
  simp only [scaledPoint, sampleCell, hullMap, Equiv, scaleInt, mul, one, Nat.one_mul,
    Int.mul_one, Int.natCast_one] at *
  rw [Int.mul_comm]
  exact represents.symm

private theorem dot_scaledCoordinates (n : Nat) (c d : Fin n → Int) (values : Fin n → SignedRatio) :
    Equiv (dot n c (fun i => scaleInt (d i) (values i))) (dot n (fun i => c i * d i) values) := by
  induction n with
  | zero => exact equiv_refl _
  | succ n ih =>
      exact add_congr (scaleInt_scaleInt _ _ _) (ih (fun i => c i.castSucc) (fun i => d i.castSucc) (fun i => values i.castSucc))

private def hullRows (problem : PartialMomentProblem A) : List (Inequality problem.cells.length) :=
  imageRows (simplexRows problem.catalogueSize) problem.hullMap

private theorem scaledPoint_mem_hull (problem : PartialMomentProblem A) (exactMoments : problem.HasExactMoments)
    (point : Fin problem.cells.length → SignedRatio) (fits : problem.VectorHolds point) :
    Satisfies problem.hullRows (problem.scaledPoint point) := by
  intro row listed
  let c := fun i => row.coefficients i * ((problem.clearing i).denominator : Int)
  obtain ⟨candidate, inCatalogue, improved⟩ := problem.supportPoints_upper exactMoments c point fits
  obtain ⟨index, inBounds, equal⟩ := List.getElem_of_mem inCatalogue
  let j : Fin problem.catalogueSize := ⟨index, inBounds⟩
  have same : problem.sampleCell j = candidate.2.values := by
    unfold sampleCell
    have entry : problem.supportPoints.get j = candidate := equal
    rw [entry]
  have atSample : Satisfies problem.hullRows (problem.scaledPoint (problem.sampleCell j)) :=
    imageRows_sound _ _ _ (unitMass j) ((satisfies_simplex_iff _ _).mpr (unitMass_simplex j))
      (fun i => equiv_trans (problem.scaledSample j i) (equiv_symm (dot_unitMass j _)))
  have retained := atSample row listed
  change LE (dot _ row.coefficients (problem.scaledPoint (problem.sampleCell j))) row.bound at retained
  rw [same] at retained
  have improvedBound := (le_congr (dot_scaledCoordinates _ _ _ _) (equiv_refl _)).mp retained
  exact (le_congr (dot_scaledCoordinates _ _ _ _) (equiv_refl _)).mpr (le_trans improved improvedBound)

/-- Exact simultaneous coordinate decomposition on the original
rational grid. This is stronger than optimizing one linear score:
all coordinates share the same nonnegative, normalized weights. -/
def convexDecompose (problem : PartialMomentProblem A) (exactMoments : problem.HasExactMoments)
    (point : Fin problem.cells.length → SignedRatio) (fits : problem.VectorHolds point) :
    {weights : Fin problem.supportPoints.length → SignedRatio //
      Simplex weights ∧ ∀ cell, Equiv (point cell)
        (rationalObjective (fun j => (problem.supportPoints.get j).2.values cell) weights)} := by
  let lift := liftImage _ problem.hullMap _ (problem.scaledPoint_mem_hull exactMoments point fits)
  refine ⟨lift.val, (satisfies_simplex_iff _ _).mp lift.property.1, ?_⟩
  intro cell
  let clear := problem.clearing cell
  let total := rationalObjective (fun j => problem.sampleCell j cell) lift.val
  let dotValue := dot problem.catalogueSize (problem.hullMap cell) lift.val
  let reciprocal : SignedRatio := ⟨1, clear.denominator, clear.positive⟩
  have small : Equiv total (mul reciprocal dotValue) :=
    rationalObjective_cleared (fun j => problem.sampleCell j cell) lift.val clear
  have returned : Equiv (scaleInt (clear.denominator : Int) (point cell)) dotValue := lift.property.2 cell
  have divide : Equiv (mul reciprocal dotValue) (divideNat dotValue clear.denominator clear.positive) := by
    simp only [Equiv, mul, divideNat, reciprocal, Int.one_mul, Nat.mul_comm]
  have unscaled : Equiv (scaleInt (clear.denominator : Int) total) dotValue :=
    equiv_trans (scaleInt_congr _ (equiv_trans small divide)) (scaleInt_divideNat _ _ _)
  have both := equiv_trans returned (equiv_symm unscaled)
  have reflect := scaleInt_le_iff (clear.denominator : Int) (Int.natCast_pos.mpr clear.positive) (point cell) total
  have forward := (le_congr (equiv_refl _) both).mp (le_refl _)
  have backward := (le_congr both (equiv_refl _)).mp (le_refl _)
  exact equiv_of_le_of_le (reflect.mp forward)
    ((scaleInt_le_iff _ (Int.natCast_pos.mpr clear.positive) _ _).mp backward)

end Thesis.Probability.Distros.PartialMomentProblem
