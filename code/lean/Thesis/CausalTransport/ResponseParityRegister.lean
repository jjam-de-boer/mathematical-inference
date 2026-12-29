import Thesis.CausalTransport.ResponseParityMultiplication
import Thesis.Probability.FiniteLinearResponse
import Thesis.Probability.RationalNorm

namespace Thesis.Causality.ResponseParityMeasurement.RegisterRate

open Probability QualitativeTies

/-!
# Encode unit rational values as strictly positive response rates

The chart sends `x` to `(1+x)/16`. It fills the entire input box
of the native multiplication gate and gives zero a positive
representative. Decoding uses truncated subtraction only after
proving that the rate is at least the chart offset.

The balance equations use positive sums and products of physical
rates. They let native gates implement operations on the decoded
values without dividing by any decoded operand.
-/

def encode (x : QProb) : QProb := ⟨x.num + x.den, 16 * x.den, Nat.mul_pos (by decide) x.den_pos⟩

theorem encode_congr {x y : QProb} (same : x.Equiv y) : (encode x).Equiv (encode y) := by
  change (x.num + x.den) * (16 * y.den) = (y.num + y.den) * (16 * x.den)
  change x.num * y.den = y.num * x.den at same
  have shifted : (x.num + x.den) * y.den = (y.num + y.den) * x.den := by
    rw [Nat.add_mul, Nat.add_mul, same, Nat.mul_comm x.den y.den]
  calc
    _ = 16 * ((x.num + x.den) * y.den) := by ac_rfl
    _ = 16 * ((y.num + y.den) * x.den) := congrArg (16 * ·) shifted
    _ = _ := by ac_rfl

theorem encode_injective {x y : QProb} (same : (encode x).Equiv (encode y)) : x.Equiv y := by
  change (x.num + x.den) * (16 * y.den) = (y.num + y.den) * (16 * x.den) at same
  have shifted : 16 * ((x.num + x.den) * y.den) = 16 * ((y.num + y.den) * x.den) := by
    calc
      _ = (x.num + x.den) * (16 * y.den) := by ac_rfl
      _ = (y.num + y.den) * (16 * x.den) := same
      _ = _ := by ac_rfl
  have cancel := (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16) shifted)
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm x.den y.den] at cancel
  exact Nat.add_right_cancel cancel

/-- The box used by the existing unshifted multiplication witness. -/
def input (x : BoundedRate) : MultiplicationGate.InputRate where
  val := encode x.val
  lower := by
    change 1 * (16 * x.val.den) ≤ (x.val.num + x.val.den) * 16
    omega
  upper := by
    have cap := x.property
    change x.val.num * 1 ≤ 1 * x.val.den at cap
    change (x.val.num + x.val.den) * 8 ≤ 1 * (16 * x.val.den)
    omega

/-- Every rate in the box represents a bounded rational, including
the two endpoints which decode to zero and one. -/
def decode (rate : MultiplicationGate.InputRate) : BoundedRate where
  val := ⟨16 * rate.val.num - rate.val.den, rate.val.den, rate.val.den_pos⟩
  property := by
    have upper := rate.upper
    change rate.val.num * 8 ≤ 1 * rate.val.den at upper
    change (16 * rate.val.num - rate.val.den) * 1 ≤ 1 * rate.val.den
    omega

theorem encode_decode (rate : MultiplicationGate.InputRate) : (encode (decode rate).val).Equiv rate.val := by
  have lower := rate.lower
  change 1 * rate.val.den ≤ rate.val.num * 16 at lower
  have sum : 16 * rate.val.num - rate.val.den + rate.val.den = 16 * rate.val.num := by omega
  change (16 * rate.val.num - rate.val.den + rate.val.den) * rate.val.den =
    rate.val.num * (16 * rate.val.den)
  rw [sum]
  ac_rfl

theorem decode_input (x : BoundedRate) : (decode (input x)).val.Equiv x.val :=
  encode_injective (encode_decode (input x))

def offset : QProb := MultiplicationGate.lowerBound

private theorem sum_balance (x y : QProb) :
    ((encode x).add (encode y)).Equiv ((encode (x.add y)).add offset) := by
  simp only [encode, offset, MultiplicationGate.lowerBound, QProb.Equiv, QProb.add,
    Nat.one_mul, Nat.add_mul]
  ac_rfl

/-- Addition in the chart is one equality between two positive sums.
The equation remains exact when either decoded operand is zero. -/
theorem sum_balance_iff (x y z : QProb) :
    ((encode x).add (encode y)).Equiv ((encode z).add offset) ↔ z.Equiv (x.add y) := by
  constructor
  · intro balance
    exact encode_injective (QProb.add_cancel_right (QProb.equiv_trans (QProb.equiv_symm balance) (sum_balance x y)))
  · intro sum
    exact QProb.equiv_trans (sum_balance x y) (QProb.add_congr (encode_congr (QProb.equiv_symm sum)) (QProb.equiv_refl _))

def quarter : QProb := ⟨1, 4, by decide⟩

def productOffset : QProb := ⟨3, 64, by decide⟩
def balanceOffset : QProb := ⟨1, 64, by decide⟩

/-- Left and right expressions for the chart product. Scaling the
original balance and adding the same constant on both sides makes
the intermediate additions fit the fixed routing quotas. -/
def productLeft (u v : QProb) : QProb := (QProb.scale 4 (u.mul v)).add productOffset

def productRight (u v w : QProb) : QProb :=
  ((quarter.mul u).add (quarter.mul v)).add ((quarter.mul w).add balanceOffset)

private theorem quarter_encoded (x : QProb) :
    (quarter.mul (encode x)).Equiv (balanceOffset.mul (x.add QProb.one)) := by
  simp only [quarter, encode, balanceOffset, QProb.Equiv, QProb.mul, QProb.add, QProb.one,
    Nat.one_mul, Nat.mul_one, ← Nat.mul_assoc]
  rw [Nat.mul_assoc (x.num + x.den) 4 16]

private theorem scale_encoded_product (x y : QProb) :
    (QProb.scale 4 ((encode x).mul (encode y))).Equiv
      (balanceOffset.mul ((x.add QProb.one).mul (y.add QProb.one))) := by
  simp only [encode, balanceOffset, QProb.Equiv, QProb.mul, QProb.add, QProb.one,
    QProb.scale, Nat.one_mul, Nat.mul_one]
  calc
    _ = (4 * 64) * (((x.num + x.den) * (y.num + y.den)) * (x.den * y.den)) := by ac_rfl
    _ = _ := by change (16 * 16) * _ = _; ac_rfl

private theorem product_balance (x y : QProb) :
    (productLeft (encode x) (encode y)).Equiv (productRight (encode x) (encode y) (encode (x.mul y))) := by
  let one := QProb.one
  let shifted (v : QProb) := v.add one
  let three := one.add (one.add one)
  let c := balanceOffset
  have identity :
      (((shifted x).mul (shifted y)).add three).Equiv
        (((shifted x).add (shifted y)).add ((shifted (x.mul y)).add one)) := by
    simp only [shifted, three, one, QProb.Equiv, QProb.add, QProb.mul, QProb.one,
      Nat.one_mul, Nat.mul_one, Nat.add_mul, Nat.mul_add]
    ac_rfl
  refine QProb.equiv_trans (QProb.add_congr (scale_encoded_product x y) (show productOffset.Equiv (c.mul three) from by decide)) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_add_distrib c _ _)) ?_
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl c) identity) ?_
  refine QProb.equiv_trans (QProb.mul_add_distrib c _ _) (QProb.add_congr ?_ ?_)
  · exact QProb.equiv_trans (QProb.mul_add_distrib c _ _)
      (QProb.add_congr (QProb.equiv_symm (quarter_encoded x)) (QProb.equiv_symm (quarter_encoded y)))
  · refine QProb.equiv_trans (QProb.mul_add_distrib c _ _) ?_
    exact QProb.add_congr (QProb.equiv_symm (quarter_encoded (x.mul y))) (QProb.mul_one c)

/-- Ordinary multiplication of decoded values is a balance of
positive physical rates, with the same chart for all three registers. -/
theorem product_balance_iff (x y z : QProb) :
    (productLeft (encode x) (encode y)).Equiv (productRight (encode x) (encode y) (encode z)) ↔
      z.Equiv (x.mul y) := by
  constructor
  · intro balance
    have padded := QProb.add_cancel_left (QProb.equiv_trans (QProb.equiv_symm balance) (product_balance x y))
    have scaled := QProb.add_cancel_right padded
    exact encode_injective (FixedMeasurementArithmetic.mul_cancel_positive (by decide : 0 < quarter.num) scaled)
  · intro product
    refine QProb.equiv_trans (product_balance x y) (QProb.add_congr (QProb.equiv_refl _) ?_)
    exact QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) (encode_congr (QProb.equiv_symm product)))
      (QProb.equiv_refl _)

end Thesis.Causality.ResponseParityMeasurement.RegisterRate
