import Thesis.Probability.Distros.PrefixPriorCode

/-!
# Sensitivity of supported odds to integer description penalties

The baseline includes the common prior reference and the common
likelihood for the observed datum. A hypothesis with a positive
baseline receives the dyadic penalty for its description length.
Normalization cancels in pair odds. Changing the code changes those
odds by at most the oscillation of the length change, multiplied by
the declared natural penalty strength.
-/

namespace Thesis.Probability.Distros.PrefixPriorCode

open Tree

def penalized (baseline : QProb) (bits : Nat) : QProb :=
  QProb.mul baseline (bitMass bits)

def penalizedOdds (left right : QProb) (leftBits rightBits : Nat) (rightLive : 0 < right.num) : QProb :=
  QProb.div (penalized left leftBits) (penalized right rightBits) (Nat.mul_pos rightLive Nat.zero_lt_one)

/-- The odds of two unnormalized positive-supported weights are the
same after division by their common normalizer. -/
theorem normalized_odds (left right total : QProb) (rightLive : 0 < right.num) (totalLive : 0 < total.num) :
    QProb.Equiv
      (QProb.div (QProb.div left total totalLive) (QProb.div right total totalLive)
        (Nat.mul_pos rightLive total.den_pos))
      (QProb.div left right rightLive) := by
  simp only [QProb.Equiv, QProb.div]
  ac_rfl

private theorem odds_factor_bound (left right : QProb) (rightLive : 0 < right.num)
    (oldLeft oldRight newLeft newRight slack : Nat)
    (crossLength : oldRight + newLeft ≤ slack + newRight + oldLeft) :
    QProb.LE (penalizedOdds left right oldLeft oldRight rightLive)
      (QProb.mul (QProb.ofNat (2 ^ slack)) (penalizedOdds left right newLeft newRight rightLive)) := by
  let common := left.num * right.den * (left.den * right.num)
  have exponent := Nat.pow_le_pow_right (n := 2) (by decide) crossLength
  simp only [QProb.LE, QProb.ofNat, penalizedOdds, penalized, bitMass, QProb.div, QProb.mul,
    Nat.mul_one, Nat.one_mul]
  calc
    _ = 2 ^ (oldRight + newLeft) * common := by simp only [Nat.pow_add, common]; ac_rfl
    _ ≤ 2 ^ (slack + newRight + oldLeft) * common := Nat.mul_le_mul_right _ exponent
    _ = _ := by simp only [Nat.pow_add, common]; ac_rfl

/-- Switching from `old` to `new` lengths changes supported posterior
odds by at most `2^(strength * oscillation)` in both directions. The
declared oscillation bounds the differences of changes on the queried
pair. A catalogue-wide certificate can supply this to every pair. -/
theorem odds_sensitivity (left right : QProb) (rightLive : 0 < right.num)
    (oldLeft oldRight newLeft newRight strength oscillation : Nat)
    (upper : (newLeft : Int) - oldLeft - ((newRight : Int) - oldRight) ≤ oscillation)
    (lower : (newRight : Int) - oldRight - ((newLeft : Int) - oldLeft) ≤ oscillation) :
    QProb.LE (penalizedOdds left right (strength * oldLeft) (strength * oldRight) rightLive)
      (QProb.mul (QProb.ofNat (2 ^ (strength * oscillation)))
        (penalizedOdds left right (strength * newLeft) (strength * newRight) rightLive)) ∧
    QProb.LE (penalizedOdds left right (strength * newLeft) (strength * newRight) rightLive)
      (QProb.mul (QProb.ofNat (2 ^ (strength * oscillation)))
        (penalizedOdds left right (strength * oldLeft) (strength * oldRight) rightLive)) := by
  constructor
  · apply odds_factor_bound
    have order : oldRight + newLeft ≤ oscillation + newRight + oldLeft := by omega
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left strength order
  · apply odds_factor_bound
    have order : newRight + oldLeft ≤ oscillation + oldRight + newLeft := by omega
    simpa only [Nat.mul_add] using Nat.mul_le_mul_left strength order

end Thesis.Probability.Distros.PrefixPriorCode
