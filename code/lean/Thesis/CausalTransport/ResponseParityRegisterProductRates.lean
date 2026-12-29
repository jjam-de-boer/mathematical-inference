import Thesis.CausalTransport.ResponseParityAdditionWitness
import Thesis.CausalTransport.ResponseParityRateScaling
import Thesis.CausalTransport.ResponseParityRegister

namespace Thesis.Causality.ResponseParityMeasurement.RegisterMultiplication

open Probability QualitativeTies

/-!
# Feasible rates for the encoded product balance

All intervals here use denominator 256. The calculation of the
two sides of the balance stays within the fixed addition quotas.
In particular, each addition compares operands with ratio at most
three. The padding on the right-hand side is needed for this bound.

The witnesses depend on the input rates, while the observational
rows use only the fixed calibrations. Even a decoded zero gives a
positive physical rate, so every routing division below is defined.
-/

namespace ProductRates

def bound (numerator : Nat) : QProb := ⟨numerator, 256, by decide⟩

private theorem bound_mono {a b : Nat} (ordered : a ≤ b) : (bound a).LE (bound b) :=
  Nat.mul_le_mul_right 256 ordered

structure Band (lo hi : Nat) where
  val : QProb
  lower : (bound lo).LE val
  upper : val.LE (bound hi)

namespace Band

private theorem positive {lo hi : Nat} (rate : Band lo hi) (live : 0 < lo) : 0 < rate.val.num :=
  Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos live rate.val.den_pos) rate.lower)

def bounded {lo hi : Nat} (rate : Band lo hi) (small : hi ≤ 256) : BoundedRate :=
  ⟨rate.val, QProb.le_trans rate.upper (QProb.le_trans (bound_mono small) (by decide))⟩

def scaling {lo hi : Nat} (rate : Band lo hi) (live : 0 < lo) (small : hi ≤ 128) : RateScaling.Rate :=
  ⟨rate.val, rate.positive live,
    QProb.le_trans rate.upper (QProb.le_trans (bound_mono small) (by decide))⟩

def add {lo hi lo' hi' : Nat} (rate : Band lo hi) (other : Band lo' hi') :
    Band (lo + lo') (hi + hi') where
  val := rate.val.add other.val
  lower := QProb.le_congr
    (QProb.add_mk_same_den 256 (by decide) lo lo') (QProb.equiv_refl _)
    (QProb.add_le_add rate.lower other.lower)
  upper := QProb.le_congr (QProb.equiv_refl _)
    (QProb.add_mk_same_den 256 (by decide) hi hi')
    (QProb.add_le_add rate.upper other.upper)

/-- A common arithmetic bound for the four additions. The lower
endpoints give space for the private routing rates, and the cross
bounds ensure both ratio cells meet the asymmetric report quotas. -/
def quotaOperands {lo hi lo' hi' : Nat} (left : Band lo hi) (right : Band lo' hi')
    (leftLive : 0 < lo) (rightLive : 0 < lo') (sumSmall : hi + hi' ≤ 64)
    (leftCompare : hi ≤ 3 * lo') (rightCompare : hi' ≤ 3 * lo) :
    AdditionGate.QuotaOperands where
  left := left.val
  right := right.val
  leftSmall := QProb.le_trans left.upper
    (QProb.le_trans (bound_mono (Nat.le_trans (Nat.le_add_right _ _) sumSmall)) (by decide))
  rightSmall := QProb.le_trans right.upper
    (QProb.le_trans (bound_mono (Nat.le_trans (Nat.le_add_left _ _) sumSmall)) (by decide))
  sumSmall := QProb.le_trans (left.add right).upper
    (QProb.le_trans (bound_mono sumSmall) (by decide))
  leftRoom := QProb.le_trans (by decide)
    (QProb.mul_le_mul (QProb.le_trans (bound_mono leftLive) left.lower) (QProb.le_refl _))
  rightRoom := QProb.le_trans (by decide)
    (QProb.mul_le_mul (QProb.le_trans (bound_mono rightLive) right.lower) (QProb.le_refl _))
  leftCompare := QProb.le_trans left.upper
    (QProb.le_trans (bound_mono leftCompare) (QProb.scale_le_scale 3 right.lower))
  rightCompare := QProb.le_trans right.upper
    (QProb.le_trans (bound_mono rightCompare) (QProb.scale_le_scale 3 left.lower))

end Band

def encoded (x : BoundedRate) : Band 16 32 :=
  ⟨RegisterRate.encode x.val,
    QProb.le_trans (by decide) (RegisterRate.input x).lower,
    QProb.le_trans (RegisterRate.input x).upper (by decide)⟩

def raw (x y : BoundedRate) : Band 1 4 :=
  ⟨(encoded x).val.mul (encoded y).val,
    QProb.le_trans (by decide) (QProb.mul_le_mul (encoded x).lower (encoded y).lower),
    QProb.le_trans (QProb.mul_le_mul (encoded x).upper (encoded y).upper) (by decide)⟩

def scaledProduct (x y : BoundedRate) : Band 4 16 :=
  ⟨QProb.scale 4 (raw x y).val,
    QProb.scale_le_scale 4 (raw x y).lower, QProb.scale_le_scale 4 (raw x y).upper⟩

def scaledRegister (x : BoundedRate) : Band 4 8 :=
  ⟨RegisterRate.quarter.mul (encoded x).val,
    QProb.le_trans (by decide) (QProb.mul_le_mul (QProb.le_refl _) (encoded x).lower),
    QProb.le_trans (QProb.mul_le_mul (QProb.le_refl _) (encoded x).upper) (by decide)⟩

def leftOffset : Band 12 12 := ⟨RegisterRate.productOffset, by decide, by decide⟩
def rightOffset : Band 4 4 := ⟨RegisterRate.balanceOffset, by decide, by decide⟩

def inputSum (x y : BoundedRate) : Band 8 16 :=
  (scaledRegister x).add (scaledRegister y)

def outputSum (z : BoundedRate) : Band 8 12 :=
  (scaledRegister z).add rightOffset

def leftBalance (x y : BoundedRate) : Band 16 28 :=
  (scaledProduct x y).add leftOffset

def rightBalance (x y z : BoundedRate) : Band 16 28 :=
  (inputSum x y).add (outputSum z)

/-- The four additions in program order. The closed interval
comparisons cover the full encoded box rather than particular inputs. -/
def addition (x y z : BoundedRate) (j : Fin 4) : AdditionGate.QuotaOperands :=
  match j.val with
  | 0 => (scaledProduct x y).quotaOperands leftOffset (by decide) (by decide) (by decide) (by decide) (by decide)
  | 1 => (scaledRegister x).quotaOperands (scaledRegister y) (by decide) (by decide) (by decide) (by decide) (by decide)
  | 2 => (scaledRegister z).quotaOperands rightOffset (by decide) (by decide) (by decide) (by decide) (by decide)
  | _ => (inputSum x y).quotaOperands (outputSum z) (by decide) (by decide) (by decide) (by decide) (by decide)

private def lowPass : BoundedRate := MultiplicationGate.fixedPass
private def highPass : BoundedRate := ⟨⟨1, 1024, by decide⟩, by decide⟩

def up : RateScaling.Calibration := ⟨lowPass, highPass, by decide, by decide⟩
def down : RateScaling.Calibration := ⟨highPass, lowPass, by decide, by decide⟩
def equal : RateScaling.Calibration := .copy lowPass (by decide)

def calibration (j : Fin 5) : RateScaling.Calibration :=
  if j.val = 0 then up else if j.val = 4 then equal else down

private theorem finiteScale (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 :=
  (by decide : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) j

def scaleSource (x y z : BoundedRate) (j : Fin 5) : RateScaling.Rate :=
  match j.val with
  | 0 => (raw x y).scaling (by decide) (by decide)
  | 1 => (encoded x).scaling (by decide) (by decide)
  | 2 => (encoded y).scaling (by decide) (by decide)
  | 3 => (encoded z).scaling (by decide) (by decide)
  | _ => (leftBalance x y).scaling (by decide) (by decide)

def scaleTarget (x y z : BoundedRate) (j : Fin 5) : RateScaling.Rate :=
  match j.val with
  | 0 => (scaledProduct x y).scaling (by decide) (by decide)
  | 1 => (scaledRegister x).scaling (by decide) (by decide)
  | 2 => (scaledRegister y).scaling (by decide) (by decide)
  | 3 => (scaledRegister z).scaling (by decide) (by decide)
  | _ => (rightBalance x y z).scaling (by decide) (by decide)

private theorem source_lower (x y z : BoundedRate) (j : Fin 5) :
    (bound 1).LE (scaleSource x y z j).val := by
  rcases finiteScale j with rfl | rfl | rfl | rfl | rfl
  · exact (raw x y).lower
  · exact QProb.le_trans (by decide) (encoded x).lower
  · exact QProb.le_trans (by decide) (encoded y).lower
  · exact QProb.le_trans (by decide) (encoded z).lower
  · exact QProb.le_trans (by decide) (leftBalance x y).lower

theorem scale_room (x y z : BoundedRate) (j : Fin 5) :
    (calibration j).left.val.LE ((scaleSource x y z j).val.mul (EqualQuotas.passLimit false)) := by
  have pass : ∀ j : Fin 5, (calibration j).left.val.LE ((bound 1).mul (EqualQuotas.passLimit false)) := by decide
  exact QProb.le_trans (pass j) (QProb.mul_le_mul (source_lower x y z j) (QProb.le_refl _))

theorem up_cross (value : QProb) :
    (up.left.val.mul (QProb.scale 4 value)).Equiv (up.right.val.mul value) := by
  change (1 * (4 * value.num)) * (1024 * value.den) = (1 * value.num) * (4096 * value.den)
  rw [Nat.one_mul, Nat.one_mul]
  calc
    _ = (4 * 1024) * (value.num * value.den) := by ac_rfl
    _ = _ := by change 4096 * _ = _; ac_rfl

theorem down_cross (value : QProb) :
    (down.left.val.mul (RegisterRate.quarter.mul value)).Equiv (down.right.val.mul value) := by
  change (1 * (1 * value.num)) * (4096 * value.den) = (1 * value.num) * (1024 * (4 * value.den))
  rw [Nat.mul_assoc, Nat.one_mul, Nat.one_mul]
  rw [← Nat.mul_assoc 1024 4]

theorem scale_cross (x y z : BoundedRate) (product : z.val.Equiv (x.val.mul y.val)) (j : Fin 5) :
    ((calibration j).left.val.mul (scaleTarget x y z j).val).Equiv
      ((calibration j).right.val.mul (scaleSource x y z j).val) := by
  rcases finiteScale j with rfl | rfl | rfl | rfl | rfl
  · exact up_cross _
  · exact down_cross _
  · exact down_cross _
  · exact down_cross _
  · have balance := (RegisterRate.product_balance_iff x.val y.val z.val).mpr product
    exact QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm balance)

def scaleSlack (x y z : BoundedRate) (j : Fin 5) : BoundedRate :=
  ⟨RateScaling.slackRate (calibration j) (scaleSource x y z j),
    QProb.le_trans (RateScaling.slack_small (calibration j) (scaleSource x y z j) (scale_room x y z j)) (by decide)⟩

end ProductRates
end Thesis.Causality.ResponseParityMeasurement.RegisterMultiplication
