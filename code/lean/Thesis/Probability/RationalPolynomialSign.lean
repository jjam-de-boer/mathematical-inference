import Thesis.Probability.RationalPolynomial
import Thesis.Probability.RationalNorm

namespace Thesis.Probability.RationalPolynomial

open SignedRatio

/-!
# Signs of univariate polynomials near zero

A finite polynomial has a constant sign on a sufficiently small positive
rational interval. This proof converts the existing sparse representation
to coefficients in increasing order, then uses a bound on the Horner tail.
Duplicate exponents and coefficients that cancel are handled before testing
for the first nonzero coefficient.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:65 " +ₛ " => SignedRatio.add
local infixl:70 " *ₛ " => SignedRatio.mul

/-- Rational comparison with zero, independent of the positive denominator. -/
def sign (x : SignedRatio) : Ordering :=
  if x.num < 0 then .lt else if x.num = 0 then .eq else .gt

private theorem scale_sign (factor value : Int) (positive : 0 < factor) :
    sign ⟨factor * value, 1, by decide⟩ = sign ⟨value, 1, by decide⟩ := by
  by_cases negative : value < 0
  · simp only [sign, negative, Int.mul_neg_of_pos_of_neg positive negative, if_true]
  by_cases zero : value = 0
  · simp [sign, zero]
  have pos : 0 < factor * value := Int.mul_pos positive (by omega)
  simp only [sign, negative, zero, Int.not_lt.mpr (Int.le_of_lt pos), Int.ne_of_gt pos, if_false]

theorem sign_congr {x y : SignedRatio} (same : x ≈ₛ y) : sign x = sign y := by
  have first := scale_sign (y.den : Int) x.num (by have := y.den_pos; omega)
  have second := scale_sign (x.den : Int) y.num (by have := x.den_pos; omega)
  change x.num * (y.den : Int) = y.num * (x.den : Int) at same
  rw [Int.mul_comm (y.den : Int), same] at first
  rw [Int.mul_comm (x.den : Int)] at second
  exact first.symm.trans second

private theorem mul_sign_of_positive {x : SignedRatio} (positive : 0 < x.num) (y : SignedRatio) :
    sign (x *ₛ y) = sign y := scale_sign x.num y.num positive

namespace Univariate

/-- Coefficients in increasing exponent order, with Horner evaluation. -/
private def horner (x : SignedRatio) : List SignedRatio → SignedRatio
  | [] => SignedRatio.zero
  | c :: tail => c +ₛ x *ₛ horner x tail

private def sumCoefficients : List SignedRatio → List SignedRatio → List SignedRatio
  | [], right => right
  | left, [] => left
  | c :: left, d :: right => (c +ₛ d) :: sumCoefficients left right

private theorem horner_add (x : SignedRatio) (left right : List SignedRatio) :
    horner x (sumCoefficients left right) ≈ₛ horner x left +ₛ horner x right := by
  induction left generalizing right with
  | nil => exact equiv_symm (zero_add _)
  | cons c left ih =>
    cases right with
    | nil => exact equiv_symm (add_zero _)
    | cons d right =>
      change (c +ₛ d) +ₛ x *ₛ horner x (sumCoefficients left right) ≈ₛ
        (c +ₛ x *ₛ horner x left) +ₛ (d +ₛ x *ₛ horner x right)
      refine equiv_trans (add_congr (equiv_refl _) (mul_congr (equiv_refl _) (ih right))) ?_
      exact equiv_trans (add_congr (equiv_refl _) (mul_add _ _ _)) (add_interchange ..)

private def monomial (c : SignedRatio) : Nat → List SignedRatio
  | 0 => [c]
  | exponent + 1 => SignedRatio.zero :: monomial c exponent

private theorem horner_monomial (x c : SignedRatio) (exponent : Nat) :
    horner x (monomial c exponent) ≈ₛ c *ₛ RationalMonomial.power x exponent := by
  induction exponent with
  | zero =>
    change c +ₛ x *ₛ SignedRatio.zero ≈ₛ c *ₛ SignedRatio.one
    exact equiv_trans (add_congr (equiv_refl _) (mul_zero _))
      (equiv_trans (add_zero _) (equiv_symm (mul_one _)))
  | succ k ih =>
    change SignedRatio.zero +ₛ x *ₛ horner x (monomial c k) ≈ₛ c *ₛ (x *ₛ RationalMonomial.power x k)
    refine equiv_trans (zero_add _) (equiv_trans (mul_congr (equiv_refl _) ih) ?_)
    exact equiv_trans (equiv_symm (mul_assoc ..)) (equiv_trans
      (mul_congr (mul_comm ..) (equiv_refl _)) (mul_assoc ..))

private def coefficients (polynomial : Polynomial 1) : List SignedRatio :=
  polynomial.foldr (fun term tail => sumCoefficients (monomial term.coefficient (term.powers 0)) tail) []

private theorem coefficients_correct (polynomial : Polynomial 1) (x : SignedRatio) :
    horner x (coefficients polynomial) ≈ₛ evaluate polynomial (fun _ => x) := by
  induction polynomial with
  | nil => exact equiv_refl _
  | cons term rest ih =>
    change horner x (sumCoefficients (monomial term.coefficient (term.powers 0)) (coefficients rest)) ≈ₛ
      term.evaluate (fun _ => x) +ₛ evaluate rest (fun _ => x)
    refine equiv_trans (horner_add ..) (add_congr ?_ ih)
    refine equiv_trans (horner_monomial ..) (mul_congr (equiv_refl _) ?_)
    exact equiv_symm (mul_one _)

private def totalMagnitude : List SignedRatio → Nat
  | [] => 0
  | c :: tail => c.num.natAbs + totalMagnitude tail

private theorem horner_bound (x : QProb) (unit : x.num ≤ x.den) (coeffs : List SignedRatio) :
    (horner x.toSignedRatio coeffs).num.natAbs ≤ totalMagnitude coeffs * (horner x.toSignedRatio coeffs).den := by
  induction coeffs with
  | nil => change 0 ≤ 0; exact Nat.le_refl _
  | cons c tail ih =>
    let acc := horner x.toSignedRatio tail
    change (c.num * ↑(x.den * acc.den) + ((x.num : Int) * acc.num) * (c.den : Int)).natAbs ≤
      (c.num.natAbs + totalMagnitude tail) * (c.den * (x.den * acc.den))
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    have tailBound : x.num * acc.num.natAbs ≤ x.den * (totalMagnitude tail * acc.den) :=
      Nat.mul_le_mul unit ih
    calc
      _ ≤ c.num.natAbs * (x.den * acc.den) + (x.den * (totalMagnitude tail * acc.den)) * c.den :=
        Nat.add_le_add_left (Nat.mul_le_mul_right c.den tailBound) _
      _ ≤ c.num.natAbs * (c.den * (x.den * acc.den)) +
          (x.den * (totalMagnitude tail * acc.den)) * c.den := by
        have le : 1 ≤ c.den := c.den_pos
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _
          (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (x.den * acc.den) le)) _
      _ = _ := by rw [Nat.add_mul]; congr 1; ac_rfl

private def cutoff : List SignedRatio → Nat
  | [] => 1
  | c :: tail => max (c.den * (totalMagnitude tail + 1)) (cutoff tail)

private theorem cutoff_pos (coeffs : List SignedRatio) : 0 < cutoff coeffs := by
  cases coeffs with
  | nil => decide
  | cons c tail =>
    exact Nat.lt_of_lt_of_le (Nat.mul_pos c.den_pos (Nat.succ_pos _)) (Nat.le_max_left ..)

private def firstSign : List SignedRatio → Ordering
  | [] => .eq
  | c :: tail => if c.num = 0 then firstSign tail else sign c

private theorem add_sign_of_small {c y : SignedRatio} (nonzero : c.num ≠ 0)
    (small : y.num.natAbs * c.den < y.den) : sign (c +ₛ y) = sign c := by
  have absolute : (y.num.natAbs : Int) * c.den < y.den := by
    exact_mod_cast small
  have size : y.num * (c.den : Int) < y.den := Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_right Int.le_natAbs (Int.natCast_nonneg _)) absolute
  have negSize : -y.num * (c.den : Int) < y.den := by
    apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)) absolute
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a := -y.num))
  by_cases negative : c.num < 0
  · have le : c.num * (y.den : Int) ≤ (-1 : Int) * y.den :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have negSum : (c +ₛ y).num < 0 := by
      change c.num * (y.den : Int) + y.num * (c.den : Int) < 0
      omega
    simp only [sign, negSum, negative, if_true]
  · have le : (1 : Int) * y.den ≤ c.num * (y.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
    have posSum : 0 < (c +ₛ y).num := by
      change 0 < c.num * (y.den : Int) + y.num * (c.den : Int)
      rw [Int.neg_mul] at negSize
      omega
    simp only [sign, negative, nonzero, Int.not_lt.mpr (Int.le_of_lt posSum), Int.ne_of_gt posSum, if_false]

private theorem horner_sign (coeffs : List SignedRatio) (x : QProb)
    (positive : 0 < x.num) (small : cutoff coeffs * x.num < x.den) :
    sign (horner x.toSignedRatio coeffs) = firstSign coeffs := by
  induction coeffs with
  | nil => rfl
  | cons c tail ih =>
    change max (c.den * (totalMagnitude tail + 1)) (cutoff tail) * x.num < x.den at small
    let y := horner x.toSignedRatio tail
    by_cases zero : c.num = 0
    · have c_zero : c ≈ₛ SignedRatio.zero := (equiv_zero_iff c).mpr zero
      change sign (c +ₛ x.toSignedRatio *ₛ y) = _
      rw [sign_congr (equiv_trans (add_congr c_zero (equiv_refl _)) (zero_add _)),
        mul_sign_of_positive (x := x.toSignedRatio) (by change 0 < (x.num : Int); omega)]
      have smaller : cutoff tail * x.num < x.den :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_max_right ..)) small
      simpa only [firstSign, zero, if_true] using ih smaller
    · change sign (c +ₛ x.toSignedRatio *ₛ y) = _
      have multiplier : 1 ≤ max (c.den * (totalMagnitude tail + 1)) (cutoff tail) :=
        Nat.le_trans (cutoff_pos tail) (Nat.le_max_right ..)
      have least : x.num ≤ max (c.den * (totalMagnitude tail + 1)) (cutoff tail) * x.num := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right x.num multiplier
      have unit : x.num ≤ x.den := Nat.le_of_lt (Nat.lt_of_le_of_lt least small)
      have bound := horner_bound x unit tail
      have reduced : (c.den * totalMagnitude tail) * x.num < x.den :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Nat.le_max_left ..))) small
      have absSmall : (x.toSignedRatio *ₛ y).num.natAbs * c.den < (x.toSignedRatio *ₛ y).den := by
        change ((x.num : Int) * y.num).natAbs * c.den < x.den * y.den
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        calc
          _ ≤ (x.num * (totalMagnitude tail * y.den)) * c.den :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
          _ = ((c.den * totalMagnitude tail) * x.num) * y.den := by ac_rfl
          _ < _ := Nat.mul_lt_mul_of_pos_right reduced y.den_pos
      simpa only [firstSign, zero, if_false] using add_sign_of_small zero absSmall

/-- An explicit positive bound for stabilization of the sign. -/
def signCutoff (polynomial : Polynomial 1) : Nat := cutoff (coefficients polynomial)

/-- The sign that the polynomial has sufficiently close to zero from above. -/
def rightSign (polynomial : Polynomial 1) : Ordering := firstSign (coefficients polynomial)

theorem sign_stabilizes (polynomial : Polynomial 1) (x : QProb) (positive : 0 < x.num)
    (small : signCutoff polynomial * x.num < x.den) :
    sign (evaluate polynomial (fun _ => x.toSignedRatio)) = rightSign polynomial :=
  (sign_congr (equiv_symm (coefficients_correct polynomial x.toSignedRatio))).trans
    (horner_sign (coefficients polynomial) x positive small)

end Univariate
end Thesis.Probability.RationalPolynomial
