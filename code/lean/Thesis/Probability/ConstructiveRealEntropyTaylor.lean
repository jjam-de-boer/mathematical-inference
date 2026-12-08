import Thesis.Probability.EntropyRealProducts
import Thesis.Probability.ConstructiveRealEntropyVectorConcavity
import Thesis.Probability.Distros.EntropyUniform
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

/-- The order bounds for the normalized deviation `N p - 1` are twice
the radius around the rescaled midpoint. Both signs use the same bound. -/
private theorem deviation_bounds (x radius : ConstructiveReal)
    (lower : LE (sub half radius) x) (upper : LE x (add half radius)) :
    LE (deviation x) (mul radius (rational 2)) ∧ LE (neg (deviation x)) (mul radius (rational 2)) := by
  have twoNonnegative : LE zero (rational 2) := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have rotate := equiv_trans (neg_congr (deviation_split x)) (equiv_trans (equiv_symm (neg_mul _ _))
    (mul_congr (reflected_difference x half) (equiv_refl _)))
  exact ⟨(le_congr (equiv_symm (deviation_split x)) (equiv_refl _)).mp
    (mul_le_mul_nonnegative_right twoNonnegative (right_width x radius upper)),
    (le_congr (equiv_symm rotate) (equiv_refl _)).mp
      (mul_le_mul_nonnegative_right twoNonnegative (left_width x radius lower))⟩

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
  have both := deviation_bounds x r lower upper
  have matched := square_le_of_two_sided both.1 both.2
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

/-- Rescale a cell of a `size`-cell law to the Taylor base point `1/2`.
The true deviation `size * mass - 1` is twice the displacement of this
argument from the base point. No division by the mass is used here. -/
def scaledCell (size : Nat) (mass : QProb) : ConstructiveReal :=
  ofSignedRatio (QProb.mul ⟨size, 2, by decide⟩ mass).toSignedRatio

private theorem rational_log_congr {a b : PositiveRatio} (same : PositiveRatio.Equiv a b) :
    Equiv (rationalLog2 a) (rationalLog2 b) :=
  ExactLog.interpret_congr ((ExactLog.log_equiv_log_iff _ _).mpr same)

/-- The Taylor expression for one cell is its contribution to the
relative entropy from uniform, expressed in natural units. The factor
`1 / size` is outside the entire polynomial and remainder. -/
theorem normalized_cell (size : Nat) (nonempty : 0 < size) (mass : QProb)
    (positive : 0 < mass.num) (inside : Domain (scaledCell size mass)) :
    let x := scaledCell size mass
    let uniform : QProb := ⟨1, size, nonempty⟩
    let normalization := rational 1 size nonempty
    Equiv (mul (Thesis.Probability.relativeEntropyTerm mass uniform Nat.zero_lt_one).interpret lnTwo)
      (mul normalization (add (polynomial (deviation x)) (remainder x inside))) := by
  let x := scaledCell size mass
  let p : PositiveRatio := ⟨mass.num, mass.den, positive, mass.den_pos⟩
  let uniform : PositiveRatio := ⟨1, size, Nat.zero_lt_one, nonempty⟩
  let two : PositiveRatio := PositiveRatio.ofNat 2 (by decide)
  let scaled : PositiveRatio := ⟨size * mass.num, 2 * mass.den,
    Nat.mul_pos nonempty positive, Nat.mul_pos Nat.zero_lt_two mass.den_pos⟩
  let inverse := rational 1 size nonempty
  let massValue := ofSignedRatio mass.toSignedRatio
  have lnMass := relativeEntropyTerm_interpret_mul mass uniform.toQProb positive Nat.zero_lt_one
  have ratio : PositiveRatio.Equiv (scaled.mul two) (p.mul uniform.inv) := by
    change (size * mass.num * 2) * (mass.den * 1) = (mass.num * size) * (2 * mass.den * 1)
    simp only [Nat.mul_one]
    ac_rfl
  have actualLn : Equiv (mul (sub (rationalLog2 p) (rationalLog2 uniform)) lnTwo)
      (add (x.positiveLn oneQuarter inside.1) lnTwo) := by
    have twoBit : Equiv (rationalLog2 two) one :=
      equiv_trans (ExactLog.interpret_congr (by decide +kernel :
        ExactLog.Equiv (ExactLog.log two) (ExactLog.ofSignedRatio SignedRatio.one)))
        (ExactLog.interpret_ofSignedRatio SignedRatio.one)
    have firstLog := equiv_trans (equiv_symm (rationalLog2_divide p uniform))
      (equiv_trans (rational_log_congr (PositiveRatio.equiv_symm ratio)) (rationalLog2_mul scaled two))
    refine equiv_trans (mul_congr firstLog (equiv_refl _)) ?_
    refine equiv_trans (add_mul _ _ lnTwo) (add_congr ?_ ?_)
    · apply mul_congr _ (equiv_refl lnTwo)
      exact equiv_symm (positiveLog2_ofPositiveRatio scaled oneQuarter inside.1)
    · exact equiv_trans (mul_congr twoBit (equiv_refl _)) (one_mul _)
  have massEquality : Equiv massValue (mul inverse (mul x (rational 2))) := by
    apply equiv_symm
    apply equiv_trans (mul_congr (equiv_refl inverse) (ofSignedRatio_mul _ _))
    apply equiv_trans (ofSignedRatio_mul _ _)
    apply (ofSignedRatio_equiv_iff _ _).mpr
    simp only [SignedRatio.Equiv, SignedRatio.mul, QProb.toSignedRatio,
      QProb.mul, Int.natCast_mul, Nat.mul_one, Int.one_mul]
    ac_rfl
  have polyIdentity : Equiv (mul (mul x (rational 2)) (add (x.positiveLn oneQuarter inside.1) lnTwo))
      (add (polynomial (deviation x)) (remainder x inside)) := by
    let term := mul (mul x (rational 2)) (add (x.positiveLn oneQuarter inside.1) lnTwo)
    let poly := polynomial (deviation x)
    refine equiv_symm (equiv_trans (add_congr (equiv_refl poly) (remainder_formula x inside)) ?_)
    refine equiv_trans (add_comm poly (sub term poly)) (equiv_trans (add_assoc term (neg poly) poly) ?_)
    exact equiv_trans (add_congr (equiv_refl term) (equiv_trans (add_comm _ _) (add_neg _))) (add_zero _)
  exact equiv_trans (mul_congr lnMass (equiv_refl _))
    (equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr massEquality actualLn)
      (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl _) polyIdentity))))

open Distros

/-- A constant list sum is its length times its common value. -/
theorem listSum_const (cells : List A) (constant : ConstructiveReal) :
    Equiv (listSum (cells.map fun _ => constant))
      (mul (rational (Int.ofNat cells.length)) constant) := by
  have sequence : Equiv (listSum (cells.map fun _ => constant)) (scaleNat cells.length constant) := by
    induction cells with
    | nil => exact equiv_refl _
    | cons _ rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (add_comm _ _)
  exact equiv_trans sequence (scaleNat_mul cells.length constant)

/-- Embed a finite sum of nonnegative rational presentations into the real ring. -/
theorem listSum_of_qprob (masses : List QProb) :
    Equiv (listSum (masses.map fun p => ofSignedRatio p.toSignedRatio))
      (ofSignedRatio (QProb.listSum masses).toSignedRatio) := by
  induction masses with
  | nil => exact equiv_refl _
  | cons p tail ih =>
    simp only [List.map_cons, listSum, QProb.listSum]
    have sum := ofSignedRatio_add p.toSignedRatio (QProb.listSum tail).toSignedRatio
    rw [← QProb.toSignedRatio_add] at sum
    exact equiv_trans (add_congr (equiv_refl (ofSignedRatio p.toSignedRatio)) ih) (equiv_symm sum)

private theorem deviation_formula (size : Nat) (mass : QProb) : Equiv (deviation (scaledCell size mass))
    (sub (mul (rational (Int.ofNat size)) (ofSignedRatio mass.toSignedRatio)) one) := by
  have massEquality : Equiv (mul (scaledCell size mass) (rational 2))
      (mul (rational (Int.ofNat size)) (ofSignedRatio mass.toSignedRatio)) := by
    refine equiv_trans (ofSignedRatio_mul _ _) (equiv_trans ?_ (equiv_symm (ofSignedRatio_mul _ _)))
    apply (ofSignedRatio_equiv_iff _ _).mpr
    simp only [SignedRatio.Equiv, SignedRatio.mul, QProb.toSignedRatio, QProb.mul,
      Int.natCast_mul, Nat.mul_one]
    ac_rfl
  exact add_congr massEquality (equiv_refl (neg one))

private theorem deviation_sum_zero (grid : EntropyGrid A) [DecidableEq A] (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ grid.cells)) :
    Equiv (listSum (grid.cells.map fun a => deviation (scaledCell grid.cells.length (law.pmf a)))) zero := by
  let n := rational (Int.ofNat grid.cells.length)
  let mass := fun a => ofSignedRatio (law.pmf a).toSignedRatio
  refine equiv_trans (listSum_map_congr grid.cells _ _ (fun cell _ => deviation_formula _ _)) ?_
  refine equiv_trans (listSum_map_add grid.cells (fun a => mul n (mass a)) (fun _ => neg one)) ?_
  have rows : Equiv (listSum (grid.cells.map mass)) one := by
    have oneMass := QProb.toSignedRatio_congr (law.pmf_grid_normalization grid support)
    have lift := (ofSignedRatio_equiv_iff _ _).mpr oneMass
    have summed := listSum_of_qprob (grid.cells.map law.pmf)
    rw [List.map_map] at summed
    exact equiv_trans summed lift
  have first : Equiv (listSum (grid.cells.map fun a => mul n (mass a))) n := by
    have multiplied := mul_listSum n (grid.cells.map mass)
    rw [List.map_map] at multiplied
    exact equiv_trans (equiv_symm multiplied) (equiv_trans (mul_congr (equiv_refl _) rows) (mul_one _))
  have second : Equiv (listSum (grid.cells.map fun _ => neg one)) (neg n) :=
    equiv_trans (listSum_const grid.cells (neg one)) (equiv_trans (mul_neg n one) (neg_congr (mul_one _)))
  exact equiv_trans (add_congr first second) (add_neg _)

/-- The quadratic and cubic part of the expansion for a normalized finite
law. Write `t_a = |grid| P(a) - 1`. The linear terms sum exactly to zero. -/
def uniformTaylor [DecidableEq A] (grid : EntropyGrid A) (nonempty : 0 < grid.cells.length)
    (law : Distro A) : ConstructiveReal :=
  mul (rational 1 grid.cells.length nonempty) (listSum (grid.cells.map fun cell =>
    let t := deviation (scaledCell grid.cells.length (law.pmf cell))
    sub (mul (square t) (rational 1 2)) (mul (cube t) (rational 1 6))))

private theorem sum_polynomial [DecidableEq A] (grid : EntropyGrid A) (nonempty : 0 < grid.cells.length)
    (law : Distro A) (support : law.AlmostSurely (fun cell => cell ∈ grid.cells)) :
    Equiv (mul (rational 1 grid.cells.length nonempty) (listSum (grid.cells.map fun cell =>
      polynomial (deviation (scaledCell grid.cells.length (law.pmf cell))))))
      (uniformTaylor grid nonempty law) := by
  let t := fun cell => deviation (scaledCell grid.cells.length (law.pmf cell))
  let secondThird := fun cell => sub (mul (square (t cell)) (rational 1 2))
    (mul (cube (t cell)) (rational 1 6))
  apply mul_congr (equiv_refl _)
  refine equiv_trans (listSum_map_congr grid.cells _ _ (fun cell _ => add_assoc (t cell) _ _)) ?_
  refine equiv_trans (listSum_map_add grid.cells t secondThird) ?_
  exact equiv_trans (add_congr (deviation_sum_zero grid law support) (equiv_refl _)) (zero_add _)

/-- Finite Taylor enclosure at the uniform law. Each rescaled probability
`x = |grid| P(cell)/2` must be within `radius` of `1/2`, with
`0 ≤ radius ≤ 1/4`. The natural-unit entropy deficit then lies between
its quadratic-plus-cubic formula and that formula plus `32 radius^4`.
The error is an average of the cell remainders and hence does not pick
up a factor of the number of cells. -/
theorem uniformTaylor_bounds [DecidableEq A] (grid : EntropyGrid A) (nonempty : 0 < grid.cells.length)
    (law : Distro A) (support : law.AlmostSurely (fun cell => cell ∈ grid.cells))
    (radius : ConstructiveReal) (positiveR : LE zero radius) (small : LE radius (rational 1 4))
    (close : ∀ cell ∈ grid.cells, 0 < (law.pmf cell).num ∧
      LE (sub half radius) (scaledCell grid.cells.length (law.pmf cell)) ∧
      LE (scaledCell grid.cells.length (law.pmf cell)) (add half radius)) :
    let deficit := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty))
      (law.entropy grid support)).interpret lnTwo
    let approx := uniformTaylor grid nonempty law
    let error := mul radius (mul radius (mul (rational 32) (square radius)))
    LE approx deficit ∧ LE deficit (add approx error) := by
  let n := grid.cells.length
  let bp := rational 1 n nonempty
  let bound := mul radius (mul radius (mul (rational 32) (square radius)))
  let uniform := grid.uniform nonempty
  let reference : QProb := ⟨1, n, nonempty⟩
  let poly := fun cell : A => polynomial (deviation (scaledCell n (law.pmf cell)))
  let error := fun cell : { a // a ∈ grid.cells } => remainder (scaledCell n (law.pmf cell.val))
    (within_domain _ radius small (close cell.val cell.property).2.1 (close cell.val cell.property).2.2)
  let deficit := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat n nonempty)) (law.entropy grid support)).interpret lnTwo
  have bpos : LE zero bp := (ofSignedRatio_le_iff _ _).mpr
    ((SignedRatio.zero_le_iff_nonnegative ⟨1, n, nonempty⟩).mpr (show (0 : Int) ≤ 1 from by decide))
  have errors (cell : { a // a ∈ grid.cells }) : LE zero (error cell) ∧ LE (error cell) bound := by
    have inside := close cell.val cell.property
    let ratio := (QProb.mul ⟨n, 2, by decide⟩ (law.pmf cell.val)).toSignedRatio
    have order : LE half (scaledCell n (law.pmf cell.val)) ∨ LE (scaledCell n (law.pmf cell.val)) half := by
      let h : SignedRatio := ⟨1, 2, by decide⟩
      rcases SignedRatio.le_total h ratio with left | right
      · exact Or.inl ((ofSignedRatio_le_iff _ _).mpr left)
      · exact Or.inr ((ofSignedRatio_le_iff _ _).mpr right)
    exact remainder_bound _ radius positiveR small inside.2.1 inside.2.2 order
  have relative := law.relativeEntropy_cross_sub uniform grid support (grid.uniform_support nonempty) (grid.uniform_positive nonempty)
  have relative_deficit := ExactLog.equiv_trans relative (ExactLog.add_congr
    (law.crossEntropy_uniform grid support nonempty) (ExactLog.equiv_refl (ExactLog.neg (law.entropy grid support))))
  have formula : Equiv deficit (add (uniformTaylor grid nonempty law)
      (mul bp (listSum (grid.cells.attach.map error)))) := by
    refine equiv_trans (mul_congr (ExactLog.interpret_congr (ExactLog.equiv_symm relative_deficit)) (equiv_refl _)) ?_
    let KL := fun cell : { a // a ∈ grid.cells } => Thesis.Probability.relativeEntropyTerm (law.pmf cell.val)
      ((grid.uniform nonempty).pmf cell.val) (grid.uniform_positive nonempty cell.val cell.property)
    have terms : Equiv (law.relativeEntropy uniform grid support (grid.uniform_support nonempty)
        (grid.uniform_positive nonempty)).interpret (listSum (grid.cells.attach.map fun cell => (KL cell).interpret)) := by
      unfold Distro.relativeEntropy
      simpa only [KL, List.map_map, Function.comp_def] using (ExactLog.interpret_listSum (grid.cells.attach.map KL))
    refine equiv_trans (mul_congr terms (equiv_refl lnTwo)) ?_
    have distributed := listSum_mul (grid.cells.attach.map fun cell => (KL cell).interpret) lnTwo
    rw [List.map_map] at distributed
    refine equiv_trans distributed ?_
    have perCell (cell : { a // a ∈ grid.cells }) :
        Equiv (mul (KL cell).interpret lnTwo) (mul bp (add (poly cell.val) (error cell))) := by
      unfold KL
      have massEq := grid.uniform_pmf nonempty cell.val cell.property
      have collapse : Thesis.Probability.relativeEntropyTerm (law.pmf cell.val) ((grid.uniform nonempty).pmf cell.val)
          (grid.uniform_positive nonempty cell.val cell.property) =
          Thesis.Probability.relativeEntropyTerm (law.pmf cell.val) reference Nat.zero_lt_one := by
        have matched : (⟨((grid.uniform nonempty).pmf cell.val), grid.uniform_positive nonempty cell.val cell.property⟩ :
            { p : QProb // 0 < p.num }) = ⟨reference, Nat.zero_lt_one⟩ := Subtype.ext massEq
        exact congrArg (fun q : { p : QProb // 0 < p.num } =>
          Thesis.Probability.relativeEntropyTerm (law.pmf cell.val) q.val q.property) matched
      rw [collapse]
      exact normalized_cell n nonempty (law.pmf cell.val) (close cell.val cell.property).1 _
    refine equiv_trans (listSum_map_congr grid.cells.attach _ _ (fun cell _ => perCell cell)) ?_
    have factored := mul_listSum bp (grid.cells.attach.map fun cell => add (poly cell.val) (error cell))
    rw [List.map_map] at factored
    refine equiv_trans (equiv_symm factored) ?_
    refine equiv_trans (mul_congr (equiv_refl bp) (listSum_map_add grid.cells.attach (fun cell => poly cell.val) error)) ?_
    have matched : (grid.cells.attach.map fun cell => poly cell.val) = grid.cells.map poly := List.attach_map_val
    rw [matched]
    exact equiv_trans (mul_add _ _ _) (add_congr (sum_polynomial grid nonempty law support) (equiv_refl _))
  have sumNonnegative : LE zero (listSum (grid.cells.attach.map error)) := by
    have compared := listSum_map_mono grid.cells.attach (fun _ => zero) error (fun cell _ => (errors cell).1)
    exact (le_congr (equiv_trans (listSum_const grid.cells.attach zero) (mul_zero _)) (equiv_refl _)).mp compared
  have sumUpper : LE (listSum (grid.cells.attach.map error)) (mul (rational (Int.ofNat n)) bound) := by
    have compared := listSum_map_mono grid.cells.attach error (fun _ => bound) (fun cell _ => (errors cell).2)
    have same := listSum_const grid.cells.attach bound
    rw [List.length_attach] at same
    exact (le_congr (equiv_refl _) same).mp compared
  have inverseNorm : Equiv (mul bp (rational (Int.ofNat n))) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.one, Nat.mul_one, Int.natCast_one,
      Int.one_mul, Int.mul_one]
    rfl
  have nonneg := mul_nonnegative bpos sumNonnegative
  have bounded := (le_congr (equiv_refl _) (equiv_trans (equiv_symm (mul_assoc _ _ _))
    (equiv_trans (mul_congr inverseNorm (equiv_refl _)) (one_mul _)))).mp (mul_le_mul_nonnegative bpos sumUpper)
  exact ⟨(le_congr (add_zero _) (equiv_symm formula)).mp (add_le_add (le_refl _) nonneg),
    (le_congr (equiv_symm formula) (equiv_refl _)).mp (add_le_add (le_refl _) bounded)⟩

/-- Convert two exact rational mass comparisons to the positive Taylor domain. -/
theorem scaledCell_bounds_of_mass_error [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A)
    (error : QProb) (small : QProb.LE (QProb.mul ⟨grid.cells.length, 2, by decide⟩ error) ⟨1, 4, by decide⟩)
    (close : ∀ cell ∈ grid.cells,
      QProb.LE (law.pmf cell) (QProb.add ⟨1, grid.cells.length, nonempty⟩ error) ∧
      QProb.LE ⟨1, grid.cells.length, nonempty⟩ (QProb.add (law.pmf cell) error)) :
    let radius := scaledCell grid.cells.length error
    LE zero radius ∧ LE radius (rational 1 4) ∧
      ∀ cell ∈ grid.cells, 0 < (law.pmf cell).num ∧
        LE (sub half radius) (scaledCell grid.cells.length (law.pmf cell)) ∧
        LE (scaledCell grid.cells.length (law.pmf cell)) (add half radius) := by
  let size := grid.cells.length
  let factor : QProb := ⟨size, 2, by decide⟩
  let reference : QProb := ⟨1, size, nonempty⟩
  let radius := scaledCell size error
  have scale_order {p q : QProb} (h : QProb.LE p q) : LE (scaledCell size p) (scaledCell size q) :=
    (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr
      (QProb.mul_le_mul (QProb.le_refl factor) h))
  have base : QProb.Equiv (QProb.mul factor reference) ⟨1, 2, by decide⟩ := by
    change (size * 1) * 2 = 1 * (2 * size)
    simp only [Nat.mul_one, Nat.one_mul, Nat.mul_comm]
  have atBase : Equiv (scaledCell size reference) half :=
    (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr base)
  have distribute (p q : QProb) : Equiv (scaledCell size (QProb.add p q))
      (add (scaledCell size p) (scaledCell size q)) := by
    refine equiv_trans ((ofSignedRatio_equiv_iff _ _).mpr
      (QProb.toSignedRatio_congr (QProb.mul_add_distrib factor p q))) ?_
    unfold scaledCell
    rw [QProb.toSignedRatio_add]
    exact equiv_symm (ofSignedRatio_add _ _)
  have nonneg : LE zero radius :=
    (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le _))
  have realSmall : LE radius (rational 1 4) :=
    (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr small)
  refine ⟨nonneg, realSmall, ?_⟩
  intro cell listed
  let p := law.pmf cell
  have forward := (le_congr (equiv_refl _) (equiv_trans (distribute reference error)
    (add_congr atBase (equiv_refl _)))).mp (scale_order (close cell listed).1)
  have backward := (le_congr atBase (distribute p error)).mp (scale_order (close cell listed).2)
  have shifted := add_le_add backward (le_refl (neg radius))
  have lower : LE (sub half radius) (scaledCell size p) :=
    (le_congr (equiv_refl _) (equiv_trans (add_assoc _ _ _) (equiv_trans
      (add_congr (equiv_refl _) (add_neg _)) (add_zero _)))).mp shifted
  refine ⟨?_, lower, forward⟩
  by_cases positive : 0 < p.num
  · exact positive
  · have zeroCount := Nat.eq_zero_of_not_pos positive
    have unchanged : QProb.Equiv (QProb.add p error) error := by
      change (p.num * error.den + error.num * p.den) * error.den = error.num * (p.den * error.den)
      rw [zeroCount, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc]
    have tooLarge := QProb.le_congr base (QProb.equiv_refl (QProb.mul factor error))
      (QProb.mul_le_mul (QProb.le_refl factor)
        (QProb.le_congr (QProb.equiv_refl _) unchanged (close cell listed).2))
    exact False.elim ((by decide : ¬ QProb.LE ⟨1, 2, by decide⟩ ⟨1, 4, by decide⟩) (QProb.le_trans tooLarge small))

/-- An exact rational probability error suffices for the Taylor
enclosure. The permitted radius forces all listed cell masses to be
positive, even if the original presentation contains zero-weight atoms.
In particular, callers need no witness of positivity beyond these
two closed error inequalities. -/
theorem uniformTaylor_bounds_of_mass_error [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ grid.cells))
    (error : QProb) (small : QProb.LE (QProb.mul ⟨grid.cells.length, 2, by decide⟩ error) ⟨1, 4, by decide⟩)
    (close : ∀ cell ∈ grid.cells,
      QProb.LE (law.pmf cell) (QProb.add ⟨1, grid.cells.length, nonempty⟩ error) ∧
      QProb.LE ⟨1, grid.cells.length, nonempty⟩ (QProb.add (law.pmf cell) error)) :
    let radius := scaledCell grid.cells.length error
    let deficit := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty))
      (law.entropy grid support)).interpret lnTwo
    let approx := uniformTaylor grid nonempty law
    LE approx deficit ∧ LE deficit (add approx (mul radius (mul radius (mul (rational 32) (square radius))))) := by
  obtain ⟨nonnegative, narrow, geometry⟩ := scaledCell_bounds_of_mass_error grid nonempty law error small close
  exact uniformTaylor_bounds grid nonempty law support (scaledCell grid.cells.length error) nonnegative narrow geometry

-- The following formulas keep the private scalar Taylor polynomial
-- internal. Applications use the normalized probability displacement.
/-- The normalized displacement from the uniform cell mass,
`size * mass - 1`. -/
def normalizedDeviation (size : Nat) (mass : QProb) : ConstructiveReal :=
  deviation (scaledCell size mass)

/-- Bound both signs of a normalized displacement by twice the rescaled radius. -/
theorem normalizedDeviation_bounds (size : Nat) (mass : QProb) (radius : ConstructiveReal)
    (lower : LE (sub half radius) (scaledCell size mass)) (upper : LE (scaledCell size mass) (add half radius)) :
    LE (normalizedDeviation size mass) (mul radius (rational 2)) ∧
      LE (neg (normalizedDeviation size mass)) (mul radius (rational 2)) :=
  deviation_bounds (scaledCell size mass) radius lower upper

theorem normalizedDeviation_formula (size : Nat) (mass : QProb) :
    Equiv (normalizedDeviation size mass)
      (sub (mul (rational (Int.ofNat size)) (ofSignedRatio mass.toSignedRatio)) one) :=
  deviation_formula size mass

end Thesis.Probability.ConstructiveReal.EntropyTaylor
