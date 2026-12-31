import Thesis.Probability.ExactLogInterpretation
import Thesis.Probability.ExactLogSeparation
import Thesis.Probability.ConstructiveRealDistance

/-!
# Calibrated information of finite comparisons

**Question.** How many bits does a positive likelihood ratio or count express?

**Domain.** Ratios of positive finite ticket counts, with exact comparisons.
Auxiliary scores have certified rational enclosures.

**Transformations and composition.** In independent combinations the ratios
multiply and their scores add. Comparing repetitions with powers of two
determines rational bounds on the score.

**Relations.** A larger ratio cannot score lower. Order reflection follows:
repeating a strict increase enough times makes it at least a doubling.

**Calibration.** A doubling scores one bit. The neutral ratio's zero score and
the logarithm formula are derived. No reference distribution or update
criterion is chosen by this calibration.
-/

namespace Thesis.Probability

open ExactLog

private theorem eq_of_rational_cuts {x y : ExactLog}
    (upper : ∀ q : SignedRatio, LE x (ofSignedRatio q) ↔ LE y (ofSignedRatio q))
    (lower : ∀ q : SignedRatio, LE (ofSignedRatio q) x ↔ LE (ofSignedRatio q) y) : Equiv x y := by
  apply (ExactLog.interpret_equiv_iff _ _).mp
  apply ConstructiveReal.equiv_of_within_all
  intro error
  let enclosure := x.enclose error.toQProb error.num_pos
  let lo : SignedRatio := ⟨enclosure.lower, enclosure.den, enclosure.den_pos⟩
  let hi : SignedRatio := ⟨enclosure.lower + (enclosure.width : Int), enclosure.den, enclosure.den_pos⟩
  let width : SignedRatio := ⟨(enclosure.width : Int), enclosure.den, enclosure.den_pos⟩
  have asSum : SignedRatio.Equiv hi (SignedRatio.add lo width) := by
    change (enclosure.lower + (enclosure.width : Int)) * ((enclosure.den * enclosure.den : Nat) : Int) =
      (enclosure.lower * (enclosure.den : Int) +
        (enclosure.width : Int) * (enclosure.den : Int)) * (enclosure.den : Int)
    simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc]
  have widthLe : LE (ofSignedRatio width) (ofSignedRatio error.toSignedRatio) := by
    apply (ofSignedRatio_le_iff _ _).mpr
    exact Int.ofNat_le.mpr (Nat.le_of_lt enclosure.width_lt)
  have link : Equiv (ofSignedRatio hi) (add (ofSignedRatio lo) (ofSignedRatio width)) :=
    equiv_trans (ofSignedRatio_congr asSum) (equiv_symm (ofSignedRatio_add lo width))
  have gap (a b : ExactLog) (aHigh : LE a (ofSignedRatio hi)) (bLow : LE (ofSignedRatio lo) b) :
      ConstructiveReal.LE a.interpret (ConstructiveReal.add b.interpret (ConstructiveReal.ofSignedRatio error.toSignedRatio)) := by
    have order := le_trans ((le_congr (equiv_refl _) link).mp aHigh) (add_le_add bLow widthLe)
    exact (ConstructiveReal.le_congr (ConstructiveReal.equiv_refl _)
      (ConstructiveReal.equiv_trans (interpret_add _ _)
        (ConstructiveReal.add_congr (ConstructiveReal.equiv_refl _) (interpret_ofSignedRatio _)))).mp
      ((interpret_le_iff _ _).mpr order)
  exact ⟨gap x y enclosure.upper_bound ((lower lo).mp enclosure.lower_bound),
    gap y x ((upper hi).mp enclosure.upper_bound) enclosure.lower_bound⟩

private def two : PositiveRatio := PositiveRatio.ofNat 2 (by decide)

structure CalibratedTicketScore where
  score : PositiveRatio → ExactLog
  monotone : ∀ a b, PositiveRatio.LE a b → LE (score a) (score b)
  independent : ∀ a b, Equiv (score (a.mul b)) (add (score a) (score b))
  oneBit : Equiv (score two) (log two)

namespace CalibratedTicketScore

variable (S : CalibratedTicketScore)

/-- Combining a neutral comparison with itself leaves the same comparison.
Cancellation forces its score to be zero without a second calibration. -/
theorem certain : Equiv (S.score PositiveRatio.one) zero := by
  let value := S.score PositiveRatio.one
  have doubled : Equiv value (add value value) := by
    simpa only [PositiveRatio.mul_one] using S.independent PositiveRatio.one PositiveRatio.one
  have compared : Equiv (add value value) (add zero value) := by
    rw [zero_add]
    exact equiv_symm doubled
  have bounds := (equiv_iff_le _ _).mp compared
  exact (equiv_iff_le _ _).mpr
    ⟨(add_le_add_right_iff _ _ _).mp bounds.1, (add_le_add_right_iff _ _ _).mp bounds.2⟩

private theorem score_congr {a b : PositiveRatio} (same : PositiveRatio.Equiv a b) :
    Equiv (S.score a) (S.score b) := by
  apply (equiv_iff_le _ _).mpr
  change a.num * b.den = b.num * a.den at same
  exact ⟨S.monotone a b (Nat.le_of_eq same), S.monotone b a (Nat.le_of_eq same.symm)⟩

private theorem score_power (a : PositiveRatio) (n : Nat) :
    Equiv (S.score (a.pow n)) (scaleNat n (S.score a)) := by
  induction n with
  | zero =>
    rw [PositiveRatio.pow_zero]
    exact equiv_trans S.certain (equiv_symm (scaleNat_zero _))
  | succ n ih =>
    rw [PositiveRatio.pow_add, PositiveRatio.pow_one]
    exact equiv_trans (S.independent _ _) (equiv_trans (add_congr ih (equiv_refl _)) (equiv_symm (scaleNat_succ _ _)))

private theorem score_inverse (a : PositiveRatio) : Equiv (S.score a.inv) (neg (S.score a)) := by
  have sum := equiv_trans (equiv_symm (S.independent a a.inv))
    (equiv_trans (S.score_congr (PositiveRatio.mul_inv a)) S.certain)
  have moved := sub_eq_of_add (equiv_symm sum)
  rw [sub, zero_add] at moved
  exact equiv_symm moved

/-- Weak monotonicity suffices. If the ratio increased while the score did
not, the quotient would score at most zero. A finite power of that quotient
reaches two, so monotonicity would give its nonpositive score at least one bit. -/
theorem orders (a b : PositiveRatio) : LE (S.score a) (S.score b) ↔ PositiveRatio.LE a b := by
  refine ⟨fun compared => ?_, S.monotone a b⟩
  by_cases ordered : PositiveRatio.LE a b
  · exact ordered
  · let ratio := a.mul b.inv
    have aboveOne : ¬ PositiveRatio.LE ratio PositiveRatio.one := by
      change ¬ a.num * b.den * 1 ≤ 1 * (a.den * b.num)
      simpa only [Nat.mul_one, Nat.one_mul, Nat.mul_comm a.den b.num] using ordered
    have lower := one_le_multiple_of_not_nonpositive (log ratio)
      (fun h => aboveOne ((log_le_log_iff ratio PositiveRatio.one).mp h))
    have reachesTwo : PositiveRatio.LE two (ratio.pow ratio.den) := by
      change LE (log two) (scaleNat (1 * ratio.den) (log ratio)) at lower
      rw [Nat.one_mul, ← log_pow] at lower
      exact (log_le_log_iff _ _).mp lower
    have quotient := equiv_trans (S.independent a b.inv) (add_congr (equiv_refl _) (S.score_inverse b))
    have nonpositive : LE (S.score ratio) zero :=
      (le_congr (equiv_symm quotient) (equiv_refl _)).mp ((sub_le_zero_iff _ _).mpr compared)
    have amplified := (scaleNat_le_scaleNat_iff ratio.den ratio.den_pos _ _).mpr nonpositive
    have zeroRepeated : scaleNat ratio.den zero = zero := by
      change scaleNat ratio.den (log PositiveRatio.one) = log PositiveRatio.one
      rw [← log_pow]
      exact congrArg log (PositiveRatio.one_pow _)
    rw [zeroRepeated] at amplified
    have impossible := le_trans (S.monotone two _ reachesTwo)
      ((le_congr (equiv_symm (S.score_power ratio ratio.den)) (equiv_refl _)).mp amplified)
    have bitNonpositive := (le_congr S.oneBit (equiv_refl _)).mp impossible
    exact False.elim ((by decide +kernel : ¬ LE (log two) zero) bitNonpositive)

private theorem bit_powers (n : Nat) : Equiv (S.score (two.pow n)) (log (two.pow n)) := by
  rw [log_pow]
  exact equiv_trans (S.score_power two n) (scaleNat_congr n S.oneBit)

private theorem anchor (q : SignedRatio) :
    Equiv (S.score (ofSignedRatio q).argument) (log (ofSignedRatio q).argument) := by
  let a := two.pow q.num.toNat
  let b := two.pow (-q.num).toNat
  have shape : (ofSignedRatio q).argument = a.mul b.inv := by
    apply PositiveRatio.ext <;>
      simp only [a, b, two, ofSignedRatio, PositiveRatio.ofNat, PositiveRatio.mul, PositiveRatio.inv,
        PositiveRatio.pow, Nat.one_pow, Nat.mul_one, Nat.one_mul]
  rw [shape, ← log_mul, log_inv]
  exact equiv_trans (S.independent a b.inv) (add_congr (S.bit_powers _)
    (equiv_trans (S.score_inverse b) (neg_congr (S.bit_powers _))))

/-- The order on all calibrated finite repetitions forces the local
score in bits. Product composition applies to the ticket ratios of
experiments declared independent. -/
theorem logarithm_forced (a : PositiveRatio) : Equiv (S.score a) (log a) := by
  apply eq_of_rational_cuts
  · intro q
    let bits := ofSignedRatio q
    let multiplier := q.den
    let benchmark := (ofSignedRatio q).argument
    have rewriteScore : Equiv (scaleNat multiplier (S.score a)) (S.score (a.pow multiplier)) :=
      equiv_symm (S.score_power a multiplier)
    have rewriteBits : Equiv (scaleNat multiplier bits) (S.score benchmark) :=
      equiv_trans (scaleNat_degree bits) (equiv_symm (S.anchor q))
    have canonical : Equiv (scaleNat multiplier (log a)) (log (a.pow multiplier)) := equiv_refl _
    exact (scaleNat_le_scaleNat_iff multiplier q.den_pos _ _).symm.trans <|
      (le_congr rewriteScore rewriteBits).trans <|
      (S.orders _ _).trans <|
      (log_le_log_iff _ _).symm.trans <|
      (le_congr canonical (scaleNat_degree bits)).symm.trans (scaleNat_le_scaleNat_iff multiplier q.den_pos _ _)
  · intro q
    let bits := ofSignedRatio q
    let multiplier := q.den
    let benchmark := (ofSignedRatio q).argument
    have rewriteScore : Equiv (scaleNat multiplier (S.score a)) (S.score (a.pow multiplier)) :=
      equiv_symm (S.score_power a multiplier)
    have rewriteBits : Equiv (scaleNat multiplier bits) (S.score benchmark) :=
      equiv_trans (scaleNat_degree bits) (equiv_symm (S.anchor q))
    have canonical : Equiv (scaleNat multiplier (log a)) (log (a.pow multiplier)) := equiv_refl _
    exact (scaleNat_le_scaleNat_iff multiplier q.den_pos _ _).symm.trans <|
      (le_congr rewriteBits rewriteScore).trans <|
      (S.orders _ _).trans <|
      (log_le_log_iff _ _).symm.trans <|
      (le_congr (scaleNat_degree bits) canonical).symm.trans (scaleNat_le_scaleNat_iff multiplier q.den_pos _ _)

/-- The premises are satisfiable. Logarithms order the ticket ratios
and turn their multiplication into the sum of independent scores. -/
def canonical : CalibratedTicketScore where
  score := log
  monotone a b := (log_le_log_iff a b).mpr
  independent a b := by rw [log_mul]; exact equiv_refl _
  oneBit := equiv_refl _

end CalibratedTicketScore
end Thesis.Probability
