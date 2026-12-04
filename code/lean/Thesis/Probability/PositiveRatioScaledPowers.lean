import Thesis.Probability.ExactLogInterpretation
import Thesis.Probability.ConstructiveRealLinear
import Thesis.Probability.ConstructiveRealRationalScaling

/-!
# Realize rational log scores by exact rational powers

Feasibility is solved first in score units. If the cleared unit `D`
is divisible by the score's denominator, the exponent `D * score`
is an integer. It is safe to implement positive and negative integer
powers separately because the rational base is strictly positive.
The real theorem identifies the logarithm with the original score
times the same scale used for the coverage proof.
-/

namespace Thesis.Probability

namespace PositiveRatio

def powInt (base : PositiveRatio) : Int → PositiveRatio
  | .ofNat n => base.pow n
  | .negSucc n => base.inv.pow (n + 1)

theorem powInt_neg_natCast (base : PositiveRatio) (n : Nat) :
    base.powInt (-(n : Int)) = base.inv.pow n := by
  cases n with
  | zero => rw [Int.ofNat_zero, Int.neg_zero]; exact (pow_zero _).trans (pow_zero _).symm
  | succ n => rfl

/-- Exponent represented as an integer after multiplying by the
common score unit. The equality lemma requires divisibility. -/
def powerScore (base : PositiveRatio) (D : Nat) (score : SignedRatio) : PositiveRatio :=
  base.powInt (((D / score.den : Nat) : Int) * score.num)

end PositiveRatio

open ConstructiveReal
namespace RationalScore

open Distros.RationalLinear

private theorem scale_log_nat (base : PositiveRatio) (n : Nat) :
    ConstructiveReal.Equiv (ExactLog.log (base.pow n)).interpret
      (ConstructiveReal.mul (realInteger (n : Int)) (ExactLog.log base).interpret) :=
  ConstructiveReal.equiv_trans (ExactLog.interpret_scaleNat n (ExactLog.log base))
    (ConstructiveReal.scaleNat_mul n (ExactLog.log base).interpret)

theorem log_powInt (base : PositiveRatio) (exponent : Int) :
    ConstructiveReal.Equiv (ExactLog.log (base.powInt exponent)).interpret
      (ConstructiveReal.mul (realInteger exponent) (ExactLog.log base).interpret) := by
  cases exponent with
  | ofNat n => exact scale_log_nat base n
  | negSucc n =>
    change Equiv (ExactLog.log (base.inv.pow (n + 1))).interpret
      (mul (realInteger (Int.negSucc n)) (ExactLog.log base).interpret)
    have negative : Equiv (realInteger (Int.negSucc n)) (neg (realInteger ((n + 1 : Nat) : Int))) := by
      exact ofSignedRatio_neg ⟨((n + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩
    refine equiv_trans (scale_log_nat base.inv (n + 1)) ?_
    rw [ExactLog.log_inv]
    exact equiv_trans (mul_congr (equiv_refl _) (ExactLog.interpret_neg _))
      (equiv_trans (mul_neg _ _) (equiv_symm (equiv_trans (mul_congr negative (equiv_refl _)) (neg_mul _ _))))

/-- The order on the exact rational power is the order on this
common-scaled logarithm. This identity is usable at zero scores,
negative scores and repeated denominator representations. -/
theorem log_powInt_scaled (base : PositiveRatio) (D : Nat) (score : SignedRatio) (exponent : Int)
    (cleared : exponent * (score.den : Int) = (D : Int) * score.num) :
    ConstructiveReal.Equiv (ExactLog.log (base.powInt exponent)).interpret
      (ConstructiveReal.mul (ExactLog.log (base.pow D)).interpret (ConstructiveReal.ofSignedRatio score)) := by
  have written : Equiv (realInteger exponent) (mul (realInteger (D : Int)) (ofSignedRatio score)) := by
    refine equiv_trans ((ofSignedRatio_equiv_iff _ _).mpr ?_) (equiv_symm (ofSignedRatio_mul _ _))
    simpa only [realInteger, SignedRatio.Equiv, SignedRatio.mul, Nat.one_mul, Int.natCast_one, Int.mul_one]
      using cleared
  refine equiv_trans (log_powInt base exponent) (equiv_trans (mul_congr written (equiv_refl _)) ?_)
  refine equiv_trans (mul_assoc _ _ _) ?_
  refine equiv_trans (mul_congr (equiv_refl _) (mul_comm _ _)) ?_
  exact equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr (equiv_symm (scale_log_nat base D)) (equiv_refl _))

theorem log_powerScore (base : PositiveRatio) (D : Nat) (score : SignedRatio) (divides : score.den ∣ D) :
    ConstructiveReal.Equiv (ExactLog.log (base.powerScore D score)).interpret
      (ConstructiveReal.mul (ExactLog.log (base.pow D)).interpret (ConstructiveReal.ofSignedRatio score)) := by
  apply log_powInt_scaled
  calc
    ((D / score.den : Nat) : Int) * score.num * (score.den : Int) =
        (((D / score.den : Nat) : Int) * (score.den : Int)) * score.num := by ac_rfl
    _ = (D : Int) * score.num := by rw [← Int.natCast_mul, Nat.div_mul_cancel divides]

end RationalScore
end Thesis.Probability
