import Thesis.Probability.ExactLogEnclosure
import Thesis.Probability.Distros.RelativeEntropyRefinement
import Thesis.Probability.ExactLogInterpretation
import Thesis.Probability.ConstructiveRealDistance

/-!
# Calibrated scores for independent ticket comparisons

Say that doubling a ticket likelihood ratio adds one bit. Scores rank
ticket ratios in the same order as the underlying bets, and scores of
independent combinations add. These premises force the exact local
logarithmic score, without assuming the logarithm formula. The product
rule refers to independent experiments with a specified common ticket
scale.

An update objective that averages these local scores with the proposed
law's ticket proportions is then ordinary KL. The choice to compare
laws by this average belongs to the update rule. The characterization
does not impose a scoring rule on an uncalibrated event ordering.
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
  orders : ∀ a b, LE (score a) (score b) ↔ PositiveRatio.LE a b
  independent : ∀ a b, Equiv (score (a.mul b)) (add (score a) (score b))
  certain : Equiv (score PositiveRatio.one) zero
  oneBit : Equiv (score two) (log two)

namespace CalibratedTicketScore

variable (S : CalibratedTicketScore)

private theorem score_congr {a b : PositiveRatio} (same : PositiveRatio.Equiv a b) :
    Equiv (S.score a) (S.score b) := by
  apply (equiv_iff_le _ _).mpr
  change a.num * b.den = b.num * a.den at same
  exact ⟨(S.orders a b).mpr (Nat.le_of_eq same), (S.orders b a).mpr (Nat.le_of_eq same.symm)⟩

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

/-- Cost on a cell with two live ticket rates. On null cells, the
bounded objective will be used only after checking absolute continuity. -/
private def cellCost (observed reference : QProb) : ExactLog :=
  if hasObserved : 0 < observed.num then
    if hasReference : 0 < reference.num then
      scaleRatio observed (S.score (PositiveRatio.mul
        ⟨observed.num, observed.den, hasObserved, observed.den_pos⟩
        (PositiveRatio.inv ⟨reference.num, reference.den, hasReference, reference.den_pos⟩)))
    else zero
  else zero

private theorem cellCost_kl (observed reference : QProb) :
    Equiv (S.cellCost observed reference) (Distros.finiteKLTerm observed reference) := by
  by_cases live : 0 < reference.num
  · by_cases used : 0 < observed.num
    · simp only [cellCost, used, live, dif_pos, Distros.finiteKLTerm, relativeEntropyTerm]
      exact scaleRatio_value_congr observed (S.logarithm_forced _)
    · simp only [cellCost, used, live, dif_neg, Distros.finiteKLTerm, relativeEntropyTerm]
      exact equiv_refl _
  · by_cases used : 0 < observed.num <;>
      simp only [cellCost, used, live, dif_neg, dif_pos, Distros.finiteKLTerm] <;> exact equiv_refl _

/-- Average the calibrated local costs. The absolute-continuity witness
prevents an invented finite penalty for positive mass at a null reference cell. -/
def expectedCost {A : Type u} [DecidableEq A] (p q : Distros.Distro A) (grid : Distros.EntropyGrid A)
    (_dominated : p.GridAbsolutelyContinuous q grid) : ExactLog :=
  listSum (grid.cells.map (fun a => S.cellCost (p.pmf a) (q.pmf a)))

/-- On the supported finite class, a rule that minimizes expected
calibrated local score ranks laws exactly as KL minimization. Averaging
the cell scores is the stated selection premise here. -/
theorem expected_cost_kl {A : Type u} [DecidableEq A] (p q : Distros.Distro A) (grid : Distros.EntropyGrid A)
    (pSupport : p.AlmostSurely (fun a => a ∈ grid.cells))
    (qSupport : q.AlmostSurely (fun a => a ∈ grid.cells))
    (dominated : p.GridAbsolutelyContinuous q grid) :
    Equiv (S.expectedCost p q grid dominated)
      (p.relativeEntropyOnSupport q grid pSupport qSupport dominated) := by
  refine equiv_trans ?_ (equiv_symm (p.relativeEntropyOnSupport_eq_gridSum q grid pSupport qSupport dominated))
  unfold Distros.finiteKLSum
  rw [List.map_map]
  exact listSum_map_congr _ _ _ (fun cell _ => S.cellCost_kl (p.pmf cell) (q.pmf cell))

/-- The premises are satisfiable. Logarithms order the ticket ratios
and turn their multiplication into the sum of independent scores. -/
def canonical : CalibratedTicketScore where
  score := log
  orders := log_le_log_iff
  independent a b := by rw [log_mul]; exact equiv_refl _
  certain := equiv_refl _
  oneBit := equiv_refl _

end CalibratedTicketScore
end Thesis.Probability
