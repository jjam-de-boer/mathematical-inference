import Thesis.Probability.Distros.RationalLinearMixture
import Thesis.Probability.FiniteIntegerCompression
import Thesis.Probability.FiniteDenominatorClearing
import Thesis.Probability.FiniteSupportedSum

/-!
# Constructive rational Radon separation

An underdetermined integer system supplies a signed affine dependence
after clearing the denominators of each coordinate. Its positive and
negative parts have the same strictly positive total. Normalizing them
constructs two rational mixtures with disjoint positive supports and
equal values in every coordinate.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

private abbrev integerDot (left right : Fin k → Int) : Int :=
  IntegerLinearAlgebra.dot left right

structure RadonMixtures (points : Fin k → Fin n → SignedRatio) where
  left : Fin k → SignedRatio
  right : Fin k → SignedRatio
  left_nonnegative : ∀ i, Nonnegative (left i)
  right_nonnegative : ∀ i, Nonnegative (right i)
  left_total : Equiv (listSum ((List.finRange k).map left)) one
  right_total : Equiv (listSum ((List.finRange k).map right)) one
  disjoint : ∀ i, Equiv (left i) zero ∨ Equiv (right i) zero
  agrees : ∀ i, Equiv (blend (indexedTerms points left) i) (blend (indexedTerms points right) i)

private theorem dot_ones_sum (values : Fin k → Int) :
    integerDot (fun _ => 1) values = ((List.finRange k).map values).sum := by
  simp only [IntegerLinearAlgebra.dot, FiniteIntegerCompression.sum_eq_list_sum, Int.one_mul]

private theorem positive_total (values : Fin k → Int) (nonnegative : ∀ i, 0 ≤ values i)
    (witness : Fin k) (positive : 0 < values witness) : 0 < integerDot (fun _ => 1) values := by
  rw [dot_ones_sum]
  exact FiniteSupportedSum.sum_pos_of_mem _ _ (fun i _ => nonnegative i) witness (List.mem_finRange _) positive

private def weights (values : Fin k → Int) (mass : Nat) (positive : 0 < mass) (i : Fin k) : SignedRatio :=
  ⟨values i, mass, positive⟩

private theorem normalized (values : Fin k → Int) (mass : Nat) (positive : 0 < mass)
    (total : integerDot (fun _ => 1) values = (mass : Int)) :
    Equiv (listSum ((List.finRange k).map (weights values mass positive))) one := by
  rw [dot_ones_sum] at total
  let average : SignedRatio := ⟨((List.finRange k).map values).sum, mass, positive⟩
  have evaluated : Equiv (listSum ((List.finRange k).map (weights values mass positive))) average := by
    simpa only [average, weights, List.map_map, Function.comp_def] using
      listSum_mk_same_den mass positive ((List.finRange k).map values)
  refine equiv_trans evaluated ?_
  · change ((List.finRange k).map values).sum * (1 : Int) = 1 * (mass : Int)
    simpa only [Int.mul_one, Int.one_mul] using total

private theorem cleared_blend (points : Fin k → Fin n → SignedRatio) (point : Fin n)
    (values : Fin k → Int) (mass : Nat) (positive : 0 < mass)
    (cleared : FiniteDenominatorClearing.Cleared (fun i => points i point)) :
    Equiv (blend (indexedTerms points (weights values mass positive)) point)
      ⟨integerDot cleared.numerator values, mass * cleared.denominator, Nat.mul_pos positive cleared.positive⟩ := by
  let den := mass * cleared.denominator
  have denPositive : 0 < den := Nat.mul_pos positive cleared.positive
  let numerators := (List.finRange k).map (fun i => cleared.numerator i * values i)
  have computed := listSum_mk_same_den den denPositive numerators
  have evaluated : Equiv (blend (indexedTerms points (weights values mass positive)) point)
      (listSum (numerators.map fun num => ⟨num, den, denPositive⟩)) := by
    simpa only [blend, indexedTerms, numerators, List.map_map, Function.comp_def] using
      listSum_map_congr (List.finRange k)
        (fun i => mul (weights values mass positive i) (points i point))
        (fun i => (⟨cleared.numerator i * values i, den, denPositive⟩ : SignedRatio))
        (fun i => equiv_trans (mul_congr (equiv_refl _) (equiv_symm (cleared.represents i)))
          (by simp only [Equiv, mul, weights, den, Int.mul_comm (values i) (cleared.numerator i)]))
  exact equiv_trans evaluated (by
    simpa only [numerators, den, List.map_map, Function.comp_def, IntegerLinearAlgebra.dot,
      FiniteIntegerCompression.sum_eq_list_sum] using computed)

/-- In `n` affine coordinates, any family of more than `n + 1` points
admits two equal rational mixtures supported on disjoint subfamilies. -/
def radonMixtures (points : Fin k → Fin n → SignedRatio) (large : n + 1 < k) : RadonMixtures points := by
  let cleared := fun j : Fin n => FiniteDenominatorClearing.clear (fun i => points i j)
  let matrix : IntegerLinearAlgebra.Matrix n k := fun j => (cleared j).numerator
  let direction := AffineSupportReduction.direction matrix large
  let up := fun i => max (direction.vector i) 0
  let down := fun i => max (-direction.vector i) 0
  have signed : (fun i => up i - down i) = direction.vector := by
    funext i
    change max (direction.vector i) 0 - max (-direction.vector i) 0 = direction.vector i
    omega
  have same (row : Fin k → Int) (zero : integerDot row direction.vector = 0) :
      integerDot row up = integerDot row down := by
    rw [← signed] at zero
    change IntegerLinearAlgebra.dot row (fun i => up i - down i) = 0 at zero
    rw [AffineSupportReduction.dot_sub_right row up down] at zero
    change IntegerLinearAlgebra.dot row up = IntegerLinearAlgebra.dot row down
    omega
  let total := integerDot (fun _ => 1) up
  have totalPositive : 0 < total := positive_total up (fun i => by dsimp [up]; omega)
    direction.witness (by dsimp [up]; have positive := direction.positive; omega)
  let mass := total.toNat
  have massPositive : 0 < mass := ConstructiveInteger.toNat_positive _ totalPositive
  have upTotal : integerDot (fun _ => 1) up = (mass : Int) :=
    (ConstructiveInteger.toNat_cast _ (Int.le_of_lt totalPositive)).symm
  have downTotal : integerDot (fun _ => 1) down = (mass : Int) :=
    (same _ direction.mass_zero).symm.trans upTotal
  refine ⟨weights up mass massPositive, weights down mass massPositive,
    fun i => ?_, fun i => ?_, normalized _ _ _ upTotal, normalized _ _ _ downTotal, fun i => ?_, fun i => ?_⟩
  · change 0 ≤ max (direction.vector i) 0
    omega
  · change 0 ≤ max (-direction.vector i) 0
    omega
  · by_cases positive : 0 < direction.vector i
    · right
      apply (equiv_zero_iff _).mpr
      change max (-direction.vector i) 0 = 0
      omega
    · left
      apply (equiv_zero_iff _).mpr
      change max (direction.vector i) 0 = 0
      omega
  · refine equiv_trans (cleared_blend points i up mass massPositive (cleared i)) ?_
    have sameNumerator : integerDot (cleared i).numerator up = integerDot (cleared i).numerator down :=
      same (matrix i) (direction.moments_zero i)
    rw [sameNumerator]
    exact equiv_symm (cleared_blend points i down mass massPositive (cleared i))

end Thesis.Probability.Distros.RationalLinear
