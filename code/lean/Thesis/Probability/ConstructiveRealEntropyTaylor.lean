import Thesis.Probability.ConstructiveUniformSecondDerivative
import Thesis.Probability.ConstructiveUniformCube
import Thesis.Probability.ConstructiveUniformAffine
import Thesis.Probability.ConstructiveRealNaturalLog
import Thesis.Probability.ConstructiveRealEntropyUniformDerivative
import Thesis.Probability.ConstructiveDerivativeAlgebra

/-!
# Cubic entropy remainder on a positive subinterval

For `x` between `1/4` and `1`, write `t = 2x - 1`. The Taylor remainder
of `(1+t) ln(1+t)` after `t + t²/2 - t³/6` has second derivative
`2 t²/x` with respect to `x`. The polynomial terms below use `x` directly
to apply the existing uniform derivatives on `[1/4,1]`. Both endpoint
identities and the derivative schedule use the existing ln(2) normalization.
-/

namespace Thesis.Probability.ConstructiveReal.EntropyTaylor

open ConstructiveReal

private def rational (num : Int) (den : Nat := 1) (positive : 0 < den := by decide) : ConstructiveReal :=
  ofSignedRatio ⟨num, den, positive⟩

private def oneQuarter : PositiveRatio := ⟨1, 4, by decide, by decide⟩
private def Domain := entropyPositiveDomain oneQuarter
private def half := rational 1 2
private def square (x : ConstructiveReal) := mul x x
private def cube (x : ConstructiveReal) := mul x (square x)
private def deviation (x : ConstructiveReal) := sub (mul x (rational 2)) one

private def uniformIdentity (domain : ConstructiveReal → Prop) :
    UniformDerivativeWithin domain (fun x _ => x) (fun _ _ => one) where
  congr _ _ _ _ same := same
  modulus _ := PositiveRatio.one
  remainder epsilon radius small x hx y hy close :=
    ((HasDerivativeAt.identity x).restrict domain hx).remainder epsilon radius small y hy close

private def positiveLnUniform (floor : PositiveRatio) :
    UniformDerivativeWithin (fun x => LE (ofSignedRatio floor.toSignedRatio) x)
      (fun x hx => x.positiveLn floor hx) (fun x hx => x.positiveInverse floor hx) :=
  ((positiveLog2_uniformDerivative floor).mul_constant lnTwo).slope_congr (fun x hx => by
    let inverse := x.positiveInverse floor hx
    refine equiv_trans (mul_congr (mul_comm RationalLogSecant.limit inverse) (equiv_refl _)) ?_
    refine equiv_trans (mul_assoc inverse RationalLogSecant.limit lnTwo) ?_
    exact equiv_trans (mul_congr (equiv_refl _) coefficient_mul_lnTwo) (mul_one inverse))

private def naturalEntropyUniform (floor : PositiveRatio) :
    UniformDerivativeWithin (entropyPositiveDomain floor)
      (fun x hx => x.naturalEntropyTerm (entropyPositiveNonnegative floor x hx) hx.2)
      (fun x hx => neg (add (x.positiveLn floor hx.1) one)) :=
  ((realEntropyTerm_uniformDerivative floor).mul_constant lnTwo).slope_congr (fun x hx =>
    equiv_trans (neg_mul _ _) (neg_congr (equiv_trans (add_mul _ _ lnTwo)
      (add_congr (equiv_refl (x.positiveLn floor hx.1)) coefficient_mul_lnTwo))))

private def linear := add (mul (rational 2) lnTwo) one

/-- The entropy remainder as a linear combination of the implemented
entropy and rational polynomials. Here `x=(1+t)/2`. -/
def remainder (x : ConstructiveReal) (inside : Domain x) : ConstructiveReal :=
  add (add (mul (x.naturalEntropyTerm (entropyPositiveNonnegative oneQuarter x inside) inside.2)
      (rational (-2))) (mul x linear))
    (add (add (mul (cube x) (rational 4 3)) (mul (square x) (rational (-4)))) (rational 1 3))

private def first (x : ConstructiveReal) (hx : Domain x) : ConstructiveReal :=
  add (add (mul (x.positiveLn oneQuarter hx.1) (rational 2)) (mul (square x) (rational 4)))
    (add (mul x (rational (-8))) (add (mul (rational 2) lnTwo) (rational 3)))

private def second (x : ConstructiveReal) (hx : Domain x) : ConstructiveReal :=
  mul (square (deviation x)) (mul (rational 2) (x.positiveInverse oneQuarter hx.1))

private abbrev Expr (n : Nat) := RationalPolynomial.Expression n
private def c (n : Nat) (num : Int) (den : Nat := 1) (positive : 0 < den := by decide) : Expr n :=
  .constant ⟨num, den, positive⟩
private def sq {n : Nat} (x : Expr n) : Expr n := .mul x x
private def cb {n : Nat} (x : Expr n) : Expr n := .mul x (sq x)
private def oneE {n : Nat} : Expr n := c n 1

private theorem first_identity (x log : ConstructiveReal) :
    Equiv (add (add (mul (neg (add log one)) (rational (-2))) (mul one linear))
      (add (add (mul (mul (rational 3) (square x)) (rational 4 3))
        (mul (add x x) (rational (-4)))) zero))
      (add (add (mul log (rational 2)) (mul (square x) (rational 4)))
        (add (mul x (rational (-8))) (add (mul (rational 2) lnTwo) (rational 3)))) := by
  let p : Expr 3 := .coordinate 0
  let l : Expr 3 := .coordinate 1
  let unit : Expr 3 := .coordinate 2
  let raw : Expr 3 := .add (.add (.mul (.sub (c 3 0) (.add l oneE)) (c 3 (-2)))
    (.mul oneE (.add (.mul (c 3 2) unit) oneE)))
    (.add (.add (.mul (.mul (c 3 3) (sq p)) (c 3 4 3)) (.mul (.add p p) (c 3 (-4)))) (c 3 0))
  let expected : Expr 3 := .add (.add (.mul l (c 3 2)) (.mul (sq p) (c 3 4)))
    (.add (.mul p (c 3 (-8))) (.add (.mul (c 3 2) unit) (c 3 3)))
  have converted := RationalPolynomial.Expression.equalityCheck_sound_real raw expected (by decide +kernel)
    (fun i => match i.val with | 0 => x | 1 => log | _ => lnTwo)
  exact equiv_trans (add_congr (add_congr (mul_congr (equiv_symm (zero_add (neg (add log one))))
    (equiv_refl (rational (-2)))) (equiv_refl (mul one linear))) (equiv_refl _)) converted

/-- The quantitative derivative combines the positive entropy derivative
with the uniform polynomial derivatives. Its common modulus is inherited
from their existing constructive certificates. -/
def firstDerivative : UniformDerivativeWithin Domain remainder first := by
  let linearDerivative := (uniformIdentity Domain).mul_constant linear
  let entropyDerivative := (naturalEntropyUniform oneQuarter).mul_constant (rational (-2))
  let cubicDerivative := (cube_uniformDerivative.restrict Domain (fun x hx =>
    ⟨le_trans ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel : SignedRatio.LE
      (SignedRatio.neg SignedRatio.one) oneQuarter.toSignedRatio)) hx.1, hx.2⟩)).mul_constant (rational 4 3)
  let quadraticDerivative := (square_uniformDerivative Domain).mul_constant (rational (-4))
  let constant := UniformDerivativeWithin.constant Domain (rational 1 3)
  exact ((entropyDerivative.add linearDerivative).add
    ((cubicDerivative.add quadraticDerivative).add constant)).slope_congr
      (fun x hx => first_identity x (x.positiveLn oneQuarter hx.1))

private theorem second_identity (x inverse : ConstructiveReal) (reciprocal : Equiv (mul x inverse) one) :
    Equiv (add (add (mul inverse (rational 2)) (mul (add x x) (rational 4)))
      (add (mul one (rational (-8))) zero))
      (mul (square (deviation x)) (mul (rational 2) inverse)) := by
  let p : Expr 2 := .coordinate 0
  let inv : Expr 2 := .coordinate 1
  let raw : Expr 2 := .add (.add (.mul inv (c 2 2)) (.mul (.add p p) (c 2 4)))
    (.add (.mul oneE (c 2 (-8))) (c 2 0))
  let corrected : Expr 2 := .add raw (.mul (.mul (c 2 8) (.sub p oneE)) (.sub (.mul p inv) oneE))
  let desired : Expr 2 := .mul (sq (.sub (.mul p (c 2 2)) oneE)) (.mul (c 2 2) inv)
  have vanishes : Equiv (sub (mul x inverse) one) zero := (sub_equiv_zero_iff _ _).mpr reciprocal
  have same := RationalPolynomial.Expression.equalityCheck_sound_real corrected desired (by decide +kernel)
    (fun i => if i.val = 0 then x else inverse)
  exact equiv_trans (equiv_symm (equiv_trans (add_congr (equiv_refl _)
    (equiv_trans (mul_congr (equiv_refl (mul (rational 8) (sub x one))) vanishes) (mul_zero _)))
      (add_zero _))) same

def secondDerivative : UniformDerivativeWithin Domain first second := by
  let log := ((positiveLnUniform oneQuarter).restrict Domain (fun _ hx => hx.1)).mul_constant (rational 2)
  let quadratic := (square_uniformDerivative Domain).mul_constant (rational 4)
  let slope := (uniformIdentity Domain).mul_constant (rational (-8))
  let offset := UniformDerivativeWithin.constant Domain (add (mul (rational 2) lnTwo) (rational 3))
  exact ((log.add quadratic).add (slope.add offset)).slope_congr (fun x hx =>
    second_identity x (x.positiveInverse oneQuarter hx.1) (x.mul_positiveInverse oneQuarter hx.1))

private theorem inside_half : Domain half := by
  constructor <;> apply (ofSignedRatio_le_iff _ _).mpr <;> decide +kernel

private theorem ln_half : Equiv (half.positiveLn oneQuarter inside_half.1) (neg lnTwo) := by
  let ratio : PositiveRatio := ⟨1, 2, by decide, by decide⟩
  have exactLog : ExactLog.Equiv (ExactLog.log ratio) (ExactLog.ofSignedRatio ⟨-1, 1, by decide⟩) := by decide +kernel
  have binary := equiv_trans (positiveLog2_ofPositiveRatio ratio oneQuarter inside_half.1)
    (equiv_trans (ExactLog.interpret_congr exactLog) (ExactLog.interpret_ofSignedRatio ⟨-1, 1, by decide⟩))
  have minusOne : Equiv (rational (-1)) (neg one) := ofSignedRatio_neg SignedRatio.one
  exact equiv_trans (mul_congr (equiv_trans binary minusOne) (equiv_refl _))
    (equiv_trans (neg_mul _ _) (neg_congr (one_mul _)))

private theorem entropy_half : Equiv
    (half.naturalEntropyTerm (entropyPositiveNonnegative oneQuarter half inside_half) inside_half.2)
    (mul half lnTwo) := by
  exact equiv_trans (half.naturalEntropyTerm_formula _ _ _ inside_half.1)
    (equiv_trans (neg_congr (mul_congr (equiv_refl _) ln_half))
      (equiv_trans (neg_congr (mul_neg _ _)) (neg_neg _)))

private theorem remainder_half : Equiv (remainder half inside_half) zero := by
  let unit : Expr 1 := .coordinate 0
  let h := c 1 1 2
  let raw : Expr 1 := .add (.add (.mul (.mul h unit) (c 1 (-2)))
    (.mul h (.add (.mul (c 1 2) unit) oneE)))
    (.add (.add (.mul (cb h) (c 1 4 3)) (.mul (sq h) (c 1 (-4)))) (c 1 1 3))
  exact equiv_trans (add_congr
    (add_congr (mul_congr entropy_half (equiv_refl (rational (-2)))) (equiv_refl (mul half linear)))
      (equiv_refl _)) (RationalPolynomial.Expression.equalityCheck_sound_real raw (c 1 0)
        (by decide +kernel) (fun _ => lnTwo))

private theorem first_half : Equiv (first half inside_half) zero := by
  let unit : Expr 1 := .coordinate 0
  let h := c 1 1 2
  let raw : Expr 1 := .add (.add (.mul (.sub (c 1 0) unit) (c 1 2)) (.mul (sq h) (c 1 4)))
    (.add (.mul h (c 1 (-8))) (.add (.mul (c 1 2) unit) (c 1 3)))
  exact equiv_trans (add_congr (add_congr
     (mul_congr (equiv_trans ln_half (equiv_symm (zero_add _))) (equiv_refl (rational 2)))
     (equiv_refl (mul (square half) (rational 4)))) (equiv_refl _))
    (RationalPolynomial.Expression.equalityCheck_sound_real raw (c 1 0) (by decide +kernel) (fun _ => lnTwo))

private theorem reflected_difference (x y : ConstructiveReal) : Equiv (neg (sub x y)) (sub y x) :=
  equiv_trans (neg_add x (neg y)) (equiv_trans (add_congr (equiv_refl _) (neg_neg y)) (add_comm _ _))

private theorem half_sub_half_sub (r : ConstructiveReal) : Equiv (sub half (sub half r)) r := by
  let width : Expr 1 := .coordinate 0
  let h := c 1 1 2
  exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub h (.sub h width)) width
    (by decide +kernel) (fun _ => r)

private theorem right_width (x r : ConstructiveReal) (inside : LE x (add half r)) : LE (sub x half) r :=
  (le_congr (equiv_refl _) (add_sub_cancel half r)).mp (add_le_add inside (le_refl (neg half)))

private theorem left_width (x r : ConstructiveReal) (inside : LE (sub half r) x) : LE (sub half x) r :=
  (le_congr (equiv_refl _) (half_sub_half_sub r)).mp
    (add_le_add (le_refl half) ((neg_le_neg_iff (sub half r) x).mpr inside))

private theorem within_domain (x r : ConstructiveReal) (small : LE r (rational 1 4))
    (lower : LE (sub half r) x) (upper : LE x (add half r)) : Domain x := by
  have low : LE (sub half (rational 1 4)) (sub half r) :=
    add_le_add (le_refl half) ((neg_le_neg_iff r (rational 1 4)).mpr small)
  have high : LE (add half r) (add half (rational 1 4)) := add_le_add (le_refl half) small
  have lowEq : Equiv (sub half (rational 1 4)) (rational 1 4) :=
    equiv_trans (ofSignedRatio_sub _ _) ((ofSignedRatio_equiv_iff _ _).mpr (by decide +kernel))
  have highBound : LE (add half (rational 1 4)) one :=
    (le_congr (equiv_symm (ofSignedRatio_add _ _)) (equiv_refl _)).mp
      ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel))
  exact ⟨le_trans ((le_congr lowEq (equiv_refl _)).mp low) lower, le_trans upper (le_trans high highBound)⟩

private theorem deviation_split (x : ConstructiveReal) : Equiv (deviation x) (mul (sub x half) (rational 2)) := by
  let p : Expr 1 := .coordinate 0
  exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub (.mul p (c 1 2)) oneE)
    (.mul (.sub p (c 1 1 2)) (c 1 2)) (by decide +kernel) (fun _ => x)

private theorem second_bound (x r : ConstructiveReal) (hx : Domain x)
    (lower : LE (sub half r) x) (upper : LE x (add half r)) :
    LE zero (second x hx) ∧ LE (second x hx) (mul (rational 32) (square r)) := by
  let inverse := x.positiveInverse oneQuarter hx.1
  have inverse_nonnegative := x.positiveInverse_nonnegative oneQuarter hx.1
  have twoNonnegative : LE zero (rational 2) := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have first := mul_nonnegative (square_nonnegative (deviation x)) (mul_nonnegative twoNonnegative inverse_nonnegative)
  have enough : LE (mul (rational 2) inverse) (rational 8) := (le_congr (equiv_refl _) (equiv_trans
    (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr (by decide +kernel)))).mp
    (mul_le_mul_nonnegative twoNonnegative (x.positiveInverse_upper oneQuarter hx.1))
  have gapRight : LE (deviation x) (mul r (rational 2)) :=
    (le_congr (equiv_symm (deviation_split x)) (equiv_refl _)).mp
      (mul_le_mul_nonnegative_right twoNonnegative (right_width x r upper))
  have gapLeft : LE (neg (deviation x)) (mul r (rational 2)) := by
    have rotate := equiv_trans (neg_congr (deviation_split x)) (equiv_trans (equiv_symm (neg_mul _ _))
      (mul_congr (reflected_difference x half) (equiv_refl _)))
    exact (le_congr (equiv_symm rotate) (equiv_refl _)).mp
      (mul_le_mul_nonnegative_right twoNonnegative (left_width x r lower))
  have matched := square_le_of_two_sided gapRight gapLeft
  have multiplied := mul_le_mul matched enough (square_nonnegative (deviation x))
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel : SignedRatio.LE SignedRatio.zero ⟨8, 1, by decide⟩))
  have closed : Equiv (mul (square (mul r (rational 2))) (rational 8)) (mul (rational 32) (square r)) := by
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul (sq (.mul v (c 1 2))) (c 1 8))
      (.mul (c 1 32) (sq v)) (by decide +kernel) (fun _ => r)
  exact ⟨first, (le_congr (equiv_refl _) closed).mp multiplied⟩

/-- The nonnegative cubic Taylor remainder is at most `32 r^4` when
`r ≤ 1/4` and `x` is within `r` of `1/2`. The order comparison with the
center is supplied, as it is for every rational probability in the
application. The same proof works on either side of the center. -/
theorem remainder_bound (x r : ConstructiveReal) (rpos : LE zero r) (small : LE r (rational 1 4))
    (lower : LE (sub half r) x) (upper : LE x (add half r)) (order : LE half x ∨ LE x half) :
    let bound := mul (rational 32) (square r)
    let result := remainder x (within_domain x r small lower upper)
    LE zero result ∧ LE result (mul r (mul r bound)) := by
  let bound := mul (rational 32) (square r)
  have boundPositive : LE zero bound := mul_nonnegative
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) (square_nonnegative r)
  have widthLeOne : LE r one := le_trans small ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel))
  have lowerCenter : LE (sub half r) half := (le_congr (equiv_refl _) (add_zero half)).mp
    (add_le_add (le_refl half) ((neg_le_neg_iff zero r).mpr rpos))
  have upperCenter : LE half (add half r) := (le_congr (add_zero half) (equiv_refl _)).mp
    (add_le_add (le_refl half) rpos)
  have finish (d : ConstructiveReal) (nonnegative : LE zero d) (smallD : LE d r) :
      LE (mul d (mul d bound)) (mul r (mul r bound)) :=
    mul_le_mul smallD (mul_le_mul_nonnegative_right boundPositive smallD) nonnegative
      (mul_nonnegative rpos boundPositive)
  rcases order with after | before
  · have d := right_width x r upper
    let admitted := fun y (above : LE half y) (hy : LE y x) =>
      within_domain y r small (le_trans lowerCenter above) (le_trans hy upper)
    have estimate := firstDerivative.second_derivative_bound secondDerivative half x bound after
      (le_trans d widthLeOne) admitted remainder_half first_half
      (fun y hy beforeY afterY => second_bound y r hy (le_trans lowerCenter beforeY) (le_trans afterY upper))
    exact ⟨estimate.1, le_trans estimate.2 (finish _ ((zero_le_sub_iff _ _).mpr after) d)⟩
  · have d := left_width x r lower
    let admitted := fun y (hy : LE x y) (hy' : LE y half) =>
      within_domain y r small (le_trans lower hy) (le_trans hy' upperCenter)
    have estimate := firstDerivative.second_derivative_bound_left secondDerivative x half bound before
      (le_trans d widthLeOne) admitted remainder_half first_half
      (fun y hy beforeY afterY => second_bound y r hy (le_trans lower beforeY) (le_trans afterY upperCenter))
    exact ⟨estimate.1, le_trans estimate.2 (finish _ ((zero_le_sub_iff _ _).mpr before) d)⟩

/-- The cubic polynomial for `(1+t) ln(1+t)` at `t = 0`, in natural units.
The linear term disappears after summing deviations of a probability law. -/
def polynomial (t : ConstructiveReal) : ConstructiveReal :=
  sub (add t (mul (square t) (rational 1 2))) (mul (cube t) (rational 1 6))

/-- The bounded remainder is the difference from the actual scalar log
expression. Here `2x=1+t`, and `ln(2x)=ln(x)+ln(2)` by the proved log
product law on positive inputs. -/
theorem remainder_formula (x : ConstructiveReal) (inside : Domain x) :
    Equiv (remainder x inside)
      (sub (mul (mul x (rational 2)) (add (x.positiveLn oneQuarter inside.1) lnTwo))
        (polynomial (deviation x))) := by
  let p : Expr 3 := .coordinate 0
  let l : Expr 3 := .coordinate 1
  let unit : Expr 3 := .coordinate 2
  let t : Expr 3 := .sub (.mul p (c 3 2)) oneE
  let raw : Expr 3 := .add (.add (.mul (.sub (c 3 0) (.mul p l)) (c 3 (-2)))
    (.mul p (.add (.mul (c 3 2) unit) oneE)))
    (.add (.add (.mul (cb p) (c 3 4 3)) (.mul (sq p) (c 3 (-4)))) (c 3 1 3))
  let formula : Expr 3 := .sub (.mul (.mul p (c 3 2)) (.add l unit))
    (.sub (.add t (.mul (sq t) (c 3 1 2))) (.mul (cb t) (c 3 1 6)))
  have exactValue := RationalPolynomial.Expression.equalityCheck_sound_real raw formula (by decide +kernel)
    (fun i => match i.val with | 0 => x | 1 => x.positiveLn oneQuarter inside.1 | _ => lnTwo)
  have given := x.naturalEntropyTerm_formula (entropyPositiveNonnegative oneQuarter x inside) inside.2
    oneQuarter inside.1
  exact equiv_trans (add_congr
    (add_congr (mul_congr (equiv_trans given (equiv_symm (zero_add _))) (equiv_refl (rational (-2))))
      (equiv_refl (mul x linear))) (equiv_refl _)) exactValue

end Thesis.Probability.ConstructiveReal.EntropyTaylor
