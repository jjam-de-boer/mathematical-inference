import Thesis.Probability.Distros.MultinomialTypeMode
import Thesis.Probability.ExactLogWeights

/-!
# Empirical types and the likelihood cost of deviating from an urn

Repeating a draw independently uses the multinomial law of the
specified ticket counts. The probability of a type under its own
empirical ticket rates, divided by its probability under the original
ticket rates, has logarithm equal to the sample size times empirical
relative entropy. The common multinomial multiplicity cancels.

A zero empirical count imposes no positivity obligation. A positive
empirical count from a colour with zero original tickets is excluded
by the explicit support predicate.
-/

namespace Thesis.Probability.Distros

open Combinatorics

/-- Two lists have the same colour positions and every used colour
has at least one original ticket. -/
inductive SupportedType : List Nat → List Nat → Prop where
  | empty : SupportedType [] []
  | cons {count tickets : Nat} {counts weights : List Nat} : (0 < count → 0 < tickets) → SupportedType counts weights →
      SupportedType (count :: counts) (tickets :: weights)

namespace SupportedType

theorem dimension {counts weights : List Nat} (supported : SupportedType counts weights) :
    counts.length = weights.length := by
  induction supported with
  | empty => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

private theorem positive_power (base exp : Nat) (live : 0 < exp → 0 < base) : 0 < base ^ exp := by
  cases exp with
  | zero => exact Nat.zero_lt_one
  | succ exp => exact Nat.pow_pos (live (Nat.succ_pos exp))

theorem monomial_pos {counts weights : List Nat} (supported : SupportedType counts weights) :
    0 < natMonomial weights counts := by
  induction supported with
  | empty => exact Nat.zero_lt_one
  | cons live _ ih => exact Nat.mul_pos (positive_power _ _ live) ih

theorem self (counts : List Nat) : SupportedType counts counts := by
  induction counts with
  | nil => exact .empty
  | cons _ _ ih => exact .cons id ih

variable {counts weights : List Nat} (supported : SupportedType counts weights)

/-- The exp of the total divergence in natural-log units, or equivalently
two raised to the total divergence in bits. -/
def ratio (drawScale referenceScale : Nat) (drawPositive : 0 < drawScale) (refPositive : 0 < referenceScale) :
    PositiveRatio where
  num := natMonomial counts counts * referenceScale ^ counts.sum
  den := natMonomial weights counts * drawScale ^ counts.sum
  num_pos := Nat.mul_pos (self counts).monomial_pos (Nat.pow_pos refPositive)
  den_pos := Nat.mul_pos supported.monomial_pos (Nat.pow_pos drawPositive)

/-- Explicit contribution `k log2 ((k/n)/(t/s))`. The branch at zero
is assigned zero before the logarithm is taken. -/
private def colour (count tickets n s : Nat) (nPos : 0 < n) (sPos : 0 < s)
    (live : 0 < count → 0 < tickets) : ExactLog :=
  if used : 0 < count then
    ExactLog.scaleNat count (ExactLog.log
      ⟨count * s, tickets * n, Nat.mul_pos used sPos, Nat.mul_pos (live used) nPos⟩)
  else ExactLog.zero

private theorem head_live {k t : Nat} {ks ts : List Nat}
    (supported : SupportedType (k :: ks) (t :: ts)) : 0 < k → 0 < t := by
  cases supported with
  | cons live _ => exact live

private theorem tail_supported {k t : Nat} {ks ts : List Nat}
    (supported : SupportedType (k :: ks) (t :: ts)) : SupportedType ks ts := by
  cases supported with
  | cons _ rest => exact rest

def divergenceSum (n s : Nat) (nPos : 0 < n) (sPos : 0 < s) :
    (counts weights : List Nat) → SupportedType counts weights → ExactLog
  | [], [], _ => ExactLog.zero
  | k :: ks, t :: ts, supported =>
      ExactLog.add (colour k t n s nPos sPos (head_live supported))
        (divergenceSum n s nPos sPos ks ts (tail_supported supported))
  | [], _ :: _, impossible => nomatch impossible
  | _ :: _, [], impossible => nomatch impossible

theorem divergenceSum_eq_logRatio (n s : Nat) (nPos : 0 < n) (sPos : 0 < s) :
    ExactLog.Equiv (divergenceSum n s nPos sPos counts weights supported) (ExactLog.log (supported.ratio n s nPos sPos)) := by
  induction supported with
  | empty => exact ExactLog.equiv_refl _
  | @cons count tickets tail rows live rest ih =>
      rw [divergenceSum]
      refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) ih) ?_
      by_cases used : 0 < count
      · rw [colour, dif_pos used, ← ExactLog.log_pow, ExactLog.log_mul]
        have same : PositiveRatio.mul
            ((⟨count * s, tickets * n, Nat.mul_pos used sPos, Nat.mul_pos (live used) nPos⟩ : PositiveRatio).pow count)
            (rest.ratio n s nPos sPos) = (SupportedType.cons live rest).ratio n s nPos sPos := by
          apply PositiveRatio.ext <;>
            simp only [PositiveRatio.mul, PositiveRatio.pow, ratio, natMonomial, List.sum_cons, Nat.mul_pow, Nat.pow_add] <;> ac_rfl
        rw [same]
        exact ExactLog.equiv_refl _
      · have cleared : count = 0 := Nat.eq_zero_of_not_pos used
        rw [colour, dif_neg used, ExactLog.zero_add]
        have same : rest.ratio n s nPos sPos = (SupportedType.cons live rest).ratio n s nPos sPos := by
          apply PositiveRatio.ext <;>
            simp only [ratio, natMonomial, List.sum_cons, cleared, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
        rw [same]
        exact ExactLog.equiv_refl _

/-- Empirical relative entropy in bits, dividing the displayed
count-weighted logarithmic sum by the sample size. -/
def empiricalKL (nPos : 0 < counts.sum) (sPos : 0 < weights.sum) : ExactLog :=
  ExactLog.divideNat (divergenceSum counts.sum weights.sum nPos sPos counts weights supported) counts.sum nPos

theorem empiricalKL_eq_logRatio (nPos : 0 < counts.sum) (sPos : 0 < weights.sum) :
    ExactLog.Equiv (supported.empiricalKL nPos sPos)
      (ExactLog.divideNat (ExactLog.log (supported.ratio counts.sum weights.sum nPos sPos)) counts.sum nPos) := by
  exact ExactLog.divideNat_congr _ _ (supported.divergenceSum_eq_logRatio _ _ _ _)

/-- The original sampling probability times the divergence factor equals
the sampling probability under the empirical urn. This works at the
actual normalized multinomial laws. -/
theorem type_probability_ratio (nPos : 0 < counts.sum) (sPos : 0 < weights.sum) :
    QProb.Equiv (QProb.mul ((multinomialDistro counts.sum weights sPos).pmf counts)
      (supported.ratio counts.sum weights.sum nPos sPos).toQProb)
      ((multinomialDistro counts.sum counts nPos).pmf counts) := by
  have original := multinomial_pmf_highestOrder counts.sum weights counts sPos supported.dimension rfl
  have empirical := multinomial_pmf_highestOrder counts.sum counts counts nPos rfl rfl
  refine QProb.equiv_trans (QProb.mul_congr original (QProb.equiv_refl _)) <|
    QProb.equiv_trans ?_ (QProb.equiv_symm empirical)
  simp only [ratio, PositiveRatio.toQProb, QProb.Equiv, QProb.mul, QProb.div, QProb.ofNat, Nat.mul_one]
  ac_rfl

end SupportedType
end Thesis.Probability.Distros
