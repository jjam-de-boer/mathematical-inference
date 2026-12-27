import Thesis.Probability.Distros.SharedSeedFixedRateLogs
import Thesis.Probability.ConstructiveRealEntropyUniformDerivative
import Thesis.Probability.ConstructiveRealDistanceBounded

/-!
# Uniform derivatives for the finite logarithm polynomials

On the unit interval the error after linearizing a power satisfies an
elementary recurrence. Multiplication by the new point preserves the
previous error bound. The only extra error is the square of the
increment times the old slope. This gives one rational modulus for
the entire interval and works at zero as well as at one.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

/-- Domain on which all powers are bounded by one. -/
def logUnit (x : ConstructiveReal) : Prop := zero ≤ᶜ x ∧ x ≤ᶜ one

private abbrev natReal (n : Nat) : ConstructiveReal := readMass (QProb.ofNat n)

private theorem natReal_succ (n : Nat) : Equiv (natReal (n+1)) (natReal n +ᶜ one) :=
  equiv_trans (readMass_equiv (QProb.equiv_symm (QProb.ofNat_add n 1)))
    (readMass_add (QProb.ofNat n) (QProb.ofNat 1))

private def powerSlope (x : ConstructiveReal) : Nat → ConstructiveReal
  | 0 => zero
  | n+1 => pow x n +ᶜ powerSlope x n *ᶜ x

private theorem powerSlope_closed (x : ConstructiveReal) (n : Nat) :
    Equiv (powerSlope x (n+1)) (natReal (n+1) *ᶜ pow x n) := by
  induction n with
  | zero =>
    exact equiv_trans (add_congr (equiv_refl _) (zero_mul x))
      (equiv_trans (add_zero one) (equiv_symm (one_mul one)))
  | succ n ih =>
    change Equiv
      (pow x (n+1) +ᶜ powerSlope x (n+1) *ᶜ x)
      (natReal (n+1+1) *ᶜ pow x (n+1))
    have moved := add_congr (equiv_refl (pow x (n+1)))
      (equiv_trans (mul_congr ih (equiv_refl x)) (mul_assoc _ _ _))
    exact equiv_trans moved (equiv_trans
      (polynomialIdentity 2 [pow x (n+1),natReal (n+1)]
        (pv[0]+ₚpv[1]*ₚpv[0]) ((pv[1]+ₚrc[1,1])*ₚpv[0]) (by decide +kernel))
      (mul_congr (equiv_symm (natReal_succ (n+1))) (equiv_refl _)))

private theorem unitPower (n : Nat) : Equiv (pow one n) one := by
  induction n with
  | zero => exact equiv_refl _
  | succ n ih => exact equiv_trans (mul_congr ih (equiv_refl _)) (one_mul _)

private theorem slope_cap (x : ConstructiveReal) (hx : logUnit x) (n : Nat) :
    zero ≤ᶜ powerSlope x n ∧ powerSlope x n ≤ᶜ natReal n := by
  cases n with
  | zero => exact ⟨le_refl _, le_refl _⟩
  | succ n =>
    have val := powerSlope_closed x n
    have nonneg := readMass_nonnegative (QProb.ofNat (n+1))
    have upper : pow x n ≤ᶜ one :=
      le_trans (pow_mono hx.1 hx.2 n) (unitPower n).1
    exact ⟨(le_congr (equiv_refl _) (equiv_symm val)).mp
        (mul_nonnegative nonneg (pow_nonnegative hx.1 n)),
      (le_congr (equiv_symm val) (mul_one _)).mp
        (mul_le_mul_nonnegative nonneg upper)⟩

private def powerError : Nat → Nat
  | 0 => 0
  | n+1 => powerError n + n

private def residual (x y : ConstructiveReal) (n : Nat) : ConstructiveReal :=
  pow y n -ᶜ (pow x n +ᶜ (y -ᶜ x) *ᶜ powerSlope x n)

set_option maxHeartbeats 600000 in
private theorem residual_step (x y : ConstructiveReal) (n : Nat) :
    Equiv (residual x y (n+1))
      (residual x y n *ᶜ y +ᶜ ((y -ᶜ x) *ᶜ (y -ᶜ x)) *ᶜ powerSlope x n) :=
  polynomialIdentity 5 [x,y,pow x n,pow y n,powerSlope x n]
    (pv[3]*ₚpv[1]-ₚ(pv[2]*ₚpv[0]+ₚ(pv[1]-ₚpv[0])*ₚ(pv[2]+ₚpv[4]*ₚpv[0])))
    ((pv[3]-ₚ(pv[2]+ₚ(pv[1]-ₚpv[0])*ₚpv[4]))*ₚpv[1]+ₚ
      ((pv[1]-ₚpv[0])*ₚ(pv[1]-ₚpv[0]))*ₚpv[4]) (by decide +kernel)

private theorem increment_sq_bound (x y : ConstructiveReal) (r : PositiveRatio)
    (close : Within r.toQProb x y) :
    Within (QProb.mul r.toQProb r.toQProb) ((y -ᶜ x) *ᶜ (y -ᶜ x)) zero := by
  let d : ConstructiveReal := y -ᶜ x
  have shift : Within r.toQProb zero d := within_symm (within_increment close)
  have center : Equiv (zero *ᶜ zero +ᶜ (d -ᶜ zero) *ᶜ (zero +ᶜ zero)) zero :=
    polynomialIdentity 1 [d]
      (rc[0,1]*ₚrc[0,1]+ₚ(pv[0]-ₚrc[0,1])*ₚ(rc[0,1]+ₚrc[0,1])) rc[0,1] (by decide +kernel)
  exact (within_congr (equiv_refl (d*ᶜd)) center).mp (square_first_variation zero d r shift)

private theorem error_step (s : QProb) (n : Nat) :
    QProb.LE (QProb.add (QProb.scale (powerError n) s) (QProb.mul s (QProb.ofNat n)))
      (QProb.scale (powerError (n+1)) s) := by
  apply QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.le_refl _)
  simp only [powerError, QProb.Equiv,QProb.scale,QProb.mul,QProb.add,QProb.ofNat,
    Nat.mul_one,Nat.add_mul]
  ac_rfl

set_option maxHeartbeats 450000 in
private theorem append_residual (x y : ConstructiveReal) (hx : logUnit x) (hy : logUnit y)
    (n : Nat) (s : QProb) (squared : Within s ((y -ᶜ x)*ᶜ(y -ᶜ x)) zero)
    (prior : Within (QProb.scale (powerError n) s) (residual x y n) zero) :
    Within (QProb.scale (powerError (n+1)) s) (residual x y (n+1)) zero := by
  let previous := QProb.scale (powerError n) s
  let old := residual x y n
  let slope := powerSlope x n
  let d := y -ᶜ x
  have carried : Within (QProb.mul previous QProb.one) (old *ᶜ y) (zero *ᶜ y) :=
    within_mul_right_bounded (bound := QProb.one) prior hy.1 hy.2
  have restored : Within previous (old *ᶜ y) zero := by
    refine within_mono ((within_congr (equiv_refl (old*ᶜy)) (zero_mul y)).mp carried) ?_
    exact QProb.le_congr (QProb.equiv_symm (QProb.mul_one previous)) (QProb.equiv_refl previous)
      (QProb.le_refl previous)
  have slopes := slope_cap x hx n
  have extra : Within (QProb.mul s (QProb.ofNat n)) ((d*ᶜd)*ᶜslope) (zero*ᶜslope) :=
    within_mul_right_bounded (bound := QProb.ofNat n) squared slopes.1 slopes.2
  have extras : Within (QProb.mul s (QProb.ofNat n)) ((d*ᶜd)*ᶜslope) zero :=
    (within_congr (equiv_refl ((d*ᶜd)*ᶜslope)) (zero_mul slope)).mp extra
  have total : Within (QProb.add previous (QProb.mul s (QProb.ofNat n)))
      (old *ᶜ y +ᶜ (d*ᶜd)*ᶜslope) (zero +ᶜ zero) := within_add restored extras
  exact within_mono ((within_congr (equiv_symm (residual_step x y n)) (add_zero zero)).mp total)
    (error_step s n)

private theorem residual_bound (x y : ConstructiveReal) (hx : logUnit x) (hy : logUnit y)
    (r : PositiveRatio) (close : Within r.toQProb x y) (n : Nat) :
    Within (QProb.scale (powerError n) (QProb.mul r.toQProb r.toQProb)) (residual x y n) zero := by
  induction n with
  | zero =>
    have null : Equiv (residual x y 0) zero :=
      polynomialIdentity 2 [x,y]
        (rc[1,1]-ₚ(rc[1,1]+ₚ(pv[1]-ₚpv[0])*ₚrc[0,1])) rc[0,1] (by decide +kernel)
    exact (within_congr (equiv_symm null) (equiv_refl zero)).mp (within_refl _ zero)
  | succ n ih =>
    exact append_residual x y hx hy n _ (increment_sq_bound x y r close) ih

/-- The uniform radius is obtained by dividing the requested error
by the quadratic remainder coefficient, enlarged by one. -/
def logPowerDerivative (n : Nat) :
    UniformDerivativeWithin logUnit (fun x _ => pow x n) (fun x _ => powerSlope x n) where
  congr _ _ _ _ same := pow_congr same n
  modulus e := e.divideNat (powerError n + 1) (Nat.succ_pos _)
  remainder e r small x hx y hy close := by
    let B := powerError n
    let same := pow x n +ᶜ (y -ᶜ x)*ᶜpowerSlope x n
    have estimate := residual_bound x y hx hy r close n
    have shifted : Within (QProb.scale B (QProb.mul r.toQProb r.toQProb)) (pow y n) same := by
      apply (within_sub_right_iff _ same _ _).mp
      exact (within_congr (equiv_refl _) (equiv_symm ((sub_equiv_zero_iff same same).mpr (equiv_refl _)))).mp estimate
    apply within_mono shifted
    have upper : (B+1)*r.num*e.den ≤ e.num*r.den := by
      have h := small
      change r.num*(e.den*(B+1)) ≤ e.num*r.den at h
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
    have less := Nat.mul_le_mul_right (r.num*r.den)
      (Nat.le_trans (Nat.mul_le_mul_right e.den (Nat.mul_le_mul_right r.num (Nat.le_succ B))) upper)
    change (B*(r.num*r.num))*(e.den*r.den) ≤ (e.num*r.num)*(r.den*r.den)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using less


/-- The coefficient of the nth positive power, where the index starts
at zero. The same coefficient is used by exact rational Horner evaluation. -/
def logCoefficient (n : Nat) : QProb := ⟨1,n+1,Nat.succ_pos _⟩

/-- Finite Taylor polynomial for negative log of one minus the argument. -/
def logPolynomial (x : ConstructiveReal) : Nat → ConstructiveReal
  | 0 => zero
  | n+1 => logPolynomial x n +ᶜ pow x (n+1) *ᶜ readMass (logCoefficient n)

def geometricPartial (x : ConstructiveReal) : Nat → ConstructiveReal
  | 0 => zero
  | n+1 => geometricPartial x n +ᶜ pow x n

private def termDerivative (n : Nat) :
    UniformDerivativeWithin logUnit (fun x _ => pow x (n+1)*ᶜreadMass (logCoefficient n))
      (fun x _ => pow x n) := by
  refine ((logPowerDerivative (n+1)).mul_constant (readMass (logCoefficient n))).slope_congr ?_
  intro x _
  have inverse : Equiv (natReal (n+1)*ᶜreadMass (logCoefficient n)) one := by
    refine equiv_trans (equiv_symm (readMass_mul _ _)) (readMass_equiv (q := QProb.ofNat 1) ?_)
    simp only [QProb.Equiv,QProb.mul,QProb.ofNat,logCoefficient,Nat.mul_one,Nat.one_mul]
  exact equiv_trans (mul_congr (powerSlope_closed x n) (equiv_refl _))
    (equiv_trans
      (polynomialIdentity 3 [natReal (n+1),pow x n,readMass (logCoefficient n)]
        ((pv[0]*ₚpv[1])*ₚpv[2]) (pv[1]*ₚ(pv[0]*ₚpv[2])) (by decide +kernel))
      (equiv_trans (mul_congr (equiv_refl _) inverse) (mul_one _)))

def logPolynomialDerivative :
    (n : Nat) → UniformDerivativeWithin logUnit (fun x _ => logPolynomial x n)
      (fun x _ => geometricPartial x n)
  | 0 => {
      congr := fun _ _ _ _ _ => equiv_refl _
      modulus := fun e => e
      remainder := fun _ _ _ _ _ _ _ _ =>
        (within_congr (equiv_refl _) (equiv_symm
          (equiv_trans (add_congr (equiv_refl _) (mul_zero _)) (add_zero _)))).mp (within_refl _ zero) }
  | n+1 => (logPolynomialDerivative n).add (termDerivative n)

theorem geometricPartial_times_complement (x : ConstructiveReal) (n : Nat) :
    Equiv (geometricPartial x n *ᶜ (one -ᶜ x)) (one -ᶜ pow x n) := by
  induction n with
  | zero =>
    exact polynomialIdentity 1 [x] (rc[0,1]*ₚ(rc[1,1]-ₚpv[0])) (rc[1,1]-ₚrc[1,1]) (by decide +kernel)
  | succ n ih =>
    change Equiv ((geometricPartial x n +ᶜ pow x n)*ᶜ(one -ᶜ x)) (one -ᶜ pow x n *ᶜ x)
    exact equiv_trans (add_mul _ _ _)
      (equiv_trans (add_congr ih (equiv_refl _))
        (polynomialIdentity 2 [pow x n,x]
          (rc[1,1]-ₚpv[0]+ₚpv[0]*ₚ(rc[1,1]-ₚpv[1])) (rc[1,1]-ₚpv[0]*ₚpv[1]) (by decide +kernel)))

theorem logPolynomial_at_zero (n : Nat) : Equiv (logPolynomial zero n) zero := by
  induction n with
  | zero => exact equiv_refl _
  | succ n ih =>
    exact equiv_trans (add_congr ih (mul_congr (mul_zero (pow zero n)) (equiv_refl _)))
      (equiv_trans (add_congr (equiv_refl _) (zero_mul _)) (add_zero _))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
