import Thesis.Probability.ConstructiveRealEntropyUniformDerivative
import Thesis.Probability.ConstructiveRealUniformBounds
import Thesis.Probability.ConstructiveRealPolynomialExpression

/-!
# Uniform derivative of the cube on the signed unit interval

After the exact linear term is removed, the residual is the squared
increment times `2x+y`. Both real arguments are in the signed unit
interval, so the common modulus is independent of the evaluation point.
-/

namespace Thesis.Probability.ConstructiveReal

private abbrev Expr := RationalPolynomial.Expression 2
private def xVar : Expr := .coordinate 0
private def yVar : Expr := .coordinate 1
private def cubeExpr (x : Expr) : Expr := .mul x (.mul x x)
private def deltaExpr : Expr := .sub yVar xVar
private def threeExpr : Expr := .constant ⟨3, 1, by decide⟩

private theorem expansion (x y : ConstructiveReal) :
    Equiv (mul y (mul y y))
      (add (add (mul x (mul x x))
          (mul (sub y x) (mul (ofSignedRatio ⟨3, 1, by decide⟩) (mul x x))))
        (mul (mul (sub y x) (sub y x)) (add (add x x) y))) :=
  RationalPolynomial.Expression.equalityCheck_sound_real (cubeExpr yVar)
    (.add (.add (cubeExpr xVar) (.mul deltaExpr (.mul threeExpr (.mul xVar xVar))))
      (.mul (.mul deltaExpr deltaExpr) (.add (.add xVar xVar) yVar))) (by decide +kernel)
    (fun i => if i.val = 0 then x else y)

private def three : ConstructiveReal := ofSignedRatio ⟨3, 1, by decide⟩
private def size : Nat := intervalMagnitudeBound (neg three) three + 1

private theorem factor_bound (x y : ConstructiveReal)
    (hx : LE (neg one) x ∧ LE x one) (hy : LE (neg one) y ∧ LE y one)
    (precision : PositiveRatio) (fine : PositiveRatio.LE precision PositiveRatio.one) :
    QProb.LE ((add (add x x) y).rationalApproximation.value precision).magnitude (QProb.ofNat size) := by
  have addOne : Equiv (add (add one one) one) three :=
    equiv_trans (add_congr (ofSignedRatio_add _ _) (equiv_refl _)) (ofSignedRatio_add _ _)
  have negated : Equiv (add (add (neg one) (neg one)) (neg one)) (neg three) :=
    equiv_trans (add_congr (equiv_symm (neg_add one one)) (equiv_refl _))
      (equiv_trans (equiv_symm (neg_add (add one one) one)) (neg_congr addOne))
  have below := (le_congr negated (equiv_refl _)).mp (add_le_add (add_le_add hx.1 hx.1) hy.1)
  have above := (le_congr (equiv_refl _) addOne).mp (add_le_add (add_le_add hx.2 hx.2) hy.2)
  have estimate := magnitude_bounded_of_interval _ _ _ below above precision fine
  exact QProb.le_trans estimate (by
    change intervalMagnitudeBound (neg three) three * 1 ≤ size * 1
    simp only [size, Nat.mul_one]; omega)

/-- A common radius gives the first-order remainder for cubing on `[-1,1]`.
No sign decision about the increment or the bounded factor is used. -/
def cube_uniformDerivative :
    UniformDerivativeWithin (fun x => LE (neg one) x ∧ LE x one)
      (fun x _ => mul x (mul x x)) (fun x _ => mul three (mul x x)) where
  congr _ _ _ _ same := mul_congr same (mul_congr same same)
  modulus epsilon := epsilon.divideNat size (Nat.zero_lt_succ _)
  remainder epsilon radius small x hx y hy close := by
    let square := mul (sub y x) (sub y x)
    let error := QProb.mul radius.toQProb radius.toQProb
    have closeSquare : Within error square zero := by
      refine ⟨(le_congr (equiv_refl _) (zero_add _)).mpr (within_square close), ?_⟩
      have positive := (ofSignedRatio_le_iff _ _).mpr
        ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le error))
      exact (le_congr (add_zero zero) (equiv_refl _)).mp
        (add_le_add (square_nonnegative (sub y x)) positive)
    have bounded := within_mul_right_uniform size closeSquare (factor_bound x y hx hy)
    have scaled : QProb.LE (QProb.mul error (QProb.ofNat size)) (QProb.mul epsilon.toQProb radius.toQProb) := by
      have cancel := PositiveRatio.divide_mul epsilon size (Nat.zero_lt_succ _)
      have rate := QProb.le_congr (QProb.equiv_refl _) cancel
        (QProb.mul_le_mul small (QProb.le_refl (QProb.ofNat size)))
      refine QProb.le_congr ?_ (QProb.mul_comm _ _) (QProb.mul_le_mul (QProb.le_refl radius.toQProb) rate)
      exact QProb.equiv_symm (QProb.mul_assoc _ _ _)
    let linear := add (mul x (mul x x)) (mul (sub y x) (mul three (mul x x)))
    have remainder := within_mono ((within_congr (equiv_refl _) (zero_mul _)).mp bounded) scaled
    have translated := (within_add_left_iff _ linear _ _).mpr remainder
    exact (within_congr (equiv_symm (expansion x y)) (add_zero _)).mp translated

end Thesis.Probability.ConstructiveReal
