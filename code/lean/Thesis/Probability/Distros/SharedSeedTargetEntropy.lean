import Thesis.Probability.Distros.SharedSeedTargetFlipObjective
import Thesis.Probability.Distros.SharedSeedEntropyLedgerError

/-!
# Entropy cost of spreading rejection across target cells

The rejection ledger adds actual rejected mass to the accepted cell
of the seed's modal readout. For comparison, a concentrated ledger
adds the entire rejection to a single favoured word. The two
references differ away from that word by precisely the rejected
mass attributed there.

At the actual ledger law, subtract the log score of the favoured
word from every log score. The favoured term then vanishes even
though the two laws have different masses there. The exact entropy
gap is a KL term plus, for every other cell, its extra mass times the
natural log of the favoured mass divided by that cell's mass.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProduct

local instance targetEntropyWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (x : QProb) : ConstructiveReal := ofSignedRatio x.toSignedRatio

private def nats (x : ExactLog) : ConstructiveReal := mul x.interpret lnTwo

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) :
    Equiv (qreal (QProb.add a b)) (add (qreal a) (qreal b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact equiv_symm (ofSignedRatio_add _ _)

private theorem qreal_nonneg (p : QProb) : LE zero (qreal p) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le p))

private theorem nats_equiv {a b : ExactLog} (same : ExactLog.Equiv a b) :
    Equiv (nats a) (nats b) :=
  mul_congr (ExactLog.interpret_congr same) (equiv_refl _)

private theorem nats_neg (a : ExactLog) : Equiv (nats (ExactLog.neg a)) (neg (nats a)) :=
  equiv_trans (mul_congr (ExactLog.interpret_neg a) (equiv_refl _)) (neg_mul _ _)

private theorem nats_zero : Equiv (nats ExactLog.zero) zero :=
  equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _)

private theorem nats_nonneg {a : ExactLog} (positive : ExactLog.LE ExactLog.zero a) : LE zero (nats a) :=
  (le_congr nats_zero (equiv_refl _)).mp (mul_le_mul_nonnegative_right
    (le_trans (qreal_nonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower)
    (ExactLog.interpret_mono positive))

/-- The gap is measured at the actual ledger, so the positive
reference condition is needed there. The concentrated law may
have zeros. The supplied `added` at the selected centre is ignored. -/
theorem entropy_concentration_identity {n : Nat} (grid : EntropyGrid (Word n))
    (concentrated spread : Distro (Word n))
    (concentratedSupport : concentrated.AlmostSurely (fun w => w ∈ grid.cells))
    (spreadSupport : spread.AlmostSurely (fun w => w ∈ grid.cells))
    (positive : spread.GridPositive grid)
    (center : Word n) (added : Word n → QProb)
    (accounted : ∀ w ∈ grid.cells, w ≠ center →
      QProb.Equiv (spread.pmf w) (QProb.add (concentrated.pmf w) (added w))) :
    Equiv (sub (nats (spread.entropy grid spreadSupport)) (nats (concentrated.entropy grid concentratedSupport)))
      (add (nats (concentrated.relativeEntropy spread grid concentratedSupport spreadSupport positive))
        (listSum (grid.cells.map (fun w => if w = center then zero else
          mul (qreal (added w)) (nats (flipScore spread center w)))))) := by
  let offset := Code.targetScore spread center
  let score := fun w => ExactLog.neg (flipScore spread center w)
  have represented (w : Word n) (inside : w ∈ grid.cells) :
      ExactLog.Equiv (ExactLog.log ⟨(spread.pmf w).den,(spread.pmf w).num,
        (spread.pmf w).den_pos,positive w inside⟩) (ExactLog.sub offset (score w)) := by
    have defined : Code.targetScore spread w = ExactLog.log
        ⟨(spread.pmf w).den,(spread.pmf w).num,(spread.pmf w).den_pos,positive w inside⟩ :=
      Code.targetScore_value spread w (positive w inside)
    rw [← defined]
    change ExactLog.Equiv _ (ExactLog.add offset (ExactLog.neg (ExactLog.neg (flipScore spread center w))))
    rw [ExactLog.neg_neg]
    exact ExactLog.equiv_symm (ExactLog.add_sub_cancel _ _)
  have identity := concentrated.entropy_gain_eq_KL_add_shift spread grid concentratedSupport
    spreadSupport positive offset score represented
  refine equiv_trans identity (add_congr (equiv_refl _) (listSum_map_congr _ _ _ ?_))
  intro w inside
  change Equiv (mul (sub (qreal (concentrated.pmf w)) (qreal (spread.pmf w))) (nats (score w))) _
  by_cases same : w = center
  · subst w
    rw [if_pos rfl]
    have flipZero : ExactLog.Equiv (flipScore spread center center) ExactLog.zero :=
      ExactLog.add_neg _
    have negZero : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (zero_add zero))
    have scoreZero := equiv_trans (nats_neg _) (equiv_trans
      (neg_congr (equiv_trans (nats_equiv flipZero) nats_zero)) negZero)
    exact equiv_trans (mul_congr (equiv_refl _) scoreZero) (mul_zero _)
  · rw [if_neg same]
    let r := qreal (added w)
    let c := qreal (concentrated.pmf w)
    have difference : Equiv (sub (qreal (concentrated.pmf w)) (qreal (spread.pmf w))) (neg r) := by
      have mass := equiv_trans (qreal_equiv (accounted w inside same)) (qreal_add _ _)
      refine equiv_trans (add_congr (equiv_refl _) (neg_congr mass)) ?_
      let Expr := RationalPolynomial.Expression 2
      let C : Expr := .coordinate 0
      let R : Expr := .coordinate 1
      have cancel := RationalPolynomial.Expression.equalityCheck_sound_real
        (.sub C (.add C R)) (.sub (.constant SignedRatio.zero) R)
        (by decide +kernel) (fun i => if i.val = 0 then c else r)
      exact equiv_trans cancel (zero_add _)
    refine equiv_trans (mul_congr difference (nats_neg _)) ?_
    exact equiv_trans (neg_mul _ _) (equiv_trans (neg_congr (mul_neg _ _)) (neg_neg _))

/-- A common lower log score margin bounds the entropy price of
each unit of rejection allocated outside the selected fibre. The
nonnegative KL residual is dropped here and retained in the identity
when a quadratic estimate is needed. -/
theorem entropy_concentration_charge {n : Nat} (grid : EntropyGrid (Word n))
    (concentrated spread : Distro (Word n))
    (concentratedSupport : concentrated.AlmostSurely (fun w => w ∈ grid.cells))
    (spreadSupport : spread.AlmostSurely (fun w => w ∈ grid.cells))
    (positive : spread.GridPositive grid)
    (center : Word n) (added : Word n → QProb) (margin : ConstructiveReal)
    (accounted : ∀ w ∈ grid.cells, w ≠ center →
      QProb.Equiv (spread.pmf w) (QProb.add (concentrated.pmf w) (added w)))
    (gap : ∀ w ∈ grid.cells, w ≠ center → LE margin (nats (flipScore spread center w))) :
    LE (listSum (grid.cells.map (fun w => if w = center then zero else mul (qreal (added w)) margin)))
      (sub (nats (spread.entropy grid spreadSupport)) (nats (concentrated.entropy grid concentratedSupport))) := by
  have identity := entropy_concentration_identity grid concentrated spread concentratedSupport
    spreadSupport positive center added accounted
  have kl := nats_nonneg (concentrated.relativeEntropy_nonnegative spread grid concentratedSupport spreadSupport positive)
  have each := listSum_map_mono grid.cells
    (fun w => if w = center then zero else mul (qreal (added w)) margin)
    (fun w => if w = center then zero else mul (qreal (added w)) (nats (flipScore spread center w)))
    (fun w inside => by
      by_cases same : w = center
      · simp only [if_pos same]
        exact le_refl _
      · simp only [if_neg same]
        exact mul_le_mul_nonnegative (qreal_nonneg _) (gap w inside same))
  exact (le_congr (zero_add _) (equiv_symm identity)).mp (add_le_add kl each)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
