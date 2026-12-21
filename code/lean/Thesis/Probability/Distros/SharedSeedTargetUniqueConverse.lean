import Thesis.Probability.Distros.SharedSeedTargetUniqueScore

/-!
# Universal unique-heaviest geometry bound

Competitive protocols first pay explicitly for rejection away
from the strict maximum and for nondominant seed labels. Their
remaining directed score has the log-weighted simplex objective
as its leading term. Candidates above the one-flip cost already
have nonpositive gain, which includes this branch in the same bound.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance uniqueConverseWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qNonneg (p : QProb) : LE zero (qreal p) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le p))

private theorem sumScales (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r))) (qreal (QProb.scale (i+j) r)) := by
  have addEq : Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r)))
      (qreal (QProb.add (QProb.scale i r) (QProb.scale j r))) := by
    unfold qreal
    rw [QProb.toSignedRatio_add]
    exact ofSignedRatio_add _ _
  refine equiv_trans addEq (eqReal (QProb.equiv_trans
    (QProb.add_mk_same_den r.den r.den_pos _ _) ?_))
  simp only [QProb.Equiv,QProb.scale,Nat.add_mul]

/-- At a heaviest centre the exact weighted correction coefficient
is nonnegative for every degree. -/
theorem target_coefficient_nonnegative {n : Nat} (code : Code n) (target : Distro (Word n))
    (positive : target.GridPositive code.grid) (h : Word n) (hIn : h ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf h)) (d : Nat) (pivot : Fin n) :
    LE zero (targetFlipCoefficient code target positive h hIn maximal d pivot) := by
  let obj := targetFlipObjective code target positive h hIn maximal d
  let w := obj.approximateWeights pivot PositiveRatio.one
  have score : LE zero (obj.score w).interpret :=
    (le_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)).mp
      (ExactLog.interpret_mono (obj.score_nonnegative w))
  have refined : LE zero (obj.value pivot) := le_trans score ((obj.value_is_supremum pivot).1 w)
  have lnSign := le_trans (qNonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
  unfold targetFlipCoefficient
  exact mul_nonnegative (qNonneg _) (mul_nonnegative refined lnSign)

/-- The universal remainder in natural units at separation k+2.
The score and residual KL allowances are both of degree k+3
or higher. -/
def targetUniqueConverseConstant {n : Nat} (code : Code n) (target : Distro (Word n)) (k : Nat) : Nat :=
  let D := target.record.den
  let C := targetUniqueChargeConstant code target (k+1)
  targetUniqueScoreConstant n D code.grid.cells.length (2*C) ((4*D)*C) k+targetKLConstant code target (k+1)

set_option maxHeartbeats 1700000 in
/-- Upper bound on the gain over the exact reference at physical
rejection. It covers any finite seed law, including a protocol
with certain acceptance. -/
theorem target_unique_converse_actual {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n)
    (model : Protocol Z n) (target : Distro (Word n))
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (h : Word n) (hIn : h ∈ code.grid.cells)
    (strict : ∀ w ∈ code.grid.cells, w ≠ h → QProb.LT (target.pmf w) (target.pmf h))
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf h))
    (k : Nat) (separated : SeparatedAt code (k+2)) (pivot : Fin n)
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target)) :
    let a := model.proposal.probVal code.accept
    let r := code.rejection model
    let ref := code.nonuniformOneFlip h a fit.supported (model.proposal.probVal_le_one code.accept)
      target targetSupport (positive h hIn) hIn pivot
    LE (sub (nats ref.cost) (nats model.cost))
      (add (mul (targetFlipCoefficient code target positive h hIn maximal (k+2) pivot) (qreal (oddsPower r (k+2))))
        (qreal (QProb.scale (targetUniqueConverseConstant code target k) (oddsPower r (k+3))))) := by
  intro a r ref
  let A := code.outsideMass model
  let D := target.record.den
  let C := targetUniqueChargeConstant code target (k+1)
  let c := targetFlipCoefficient code target positive h hIn maximal (k+2) pivot
  have unit : QProb.LE r QProb.one := model.proposal.probVal_le_one (complement code.accept)
  rcases ExactLog.le_total model.cost ref.cost with competitive | high
  · have H := targetGeometryRadius_checks code target r small
    have comp := target_competitive_of_reference code target targetSupport positive h hIn maximal a fit.supported
      (model.proposal.probVal_le_one code.accept) pivot model.cost competitive
    have outer : QProb.LE A (targetOutsideTolerance code target) :=
      fit.outside_le_of_entropy_continuity code model targetSupport comp _ Nat.zero_lt_one H.2.1
    have split := target_unique_concentration code model target fit targetSupport positive h hIn strict pivot (k+1)
      separated small competitive
    have linear : QProb.LE A (QProb.scale (2*C) r) := by
      have atOne := target_power_antitone unit (show 1 ≤ k+1+1 by omega)
      exact QProb.le_trans split.1 (QProb.le_congr (QProb.equiv_refl _) (QProb.scale_congr _ (QProb.mul_one _))
        (QProb.scale_le_scale (2*C) atOne))
    let off := targetOffRejection code model h
    let δ := (targetConcentrationRadius target).toQProb
    let penalty := mul (qreal off) (qreal δ)
    have charge := target_rational_rejection_charge code model target fit targetSupport positive h hIn strict pivot H.2.2.1
    have raw := target_competitive_budget code model target fit targetSupport positive comp small (k+1) separated
      ref.cost penalty charge
    have nonnegative : LE zero (add (mul (qreal half) (qreal A)) penalty) :=
      (le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add (mul_nonnegative (qNonneg half) (qNonneg A))
        (mul_nonnegative (qNonneg off) (qNonneg δ)))
    let top := add (targetDominantScore code model) (targetKLAllowance code target (k+1) r)
    have negZero : Equiv (neg zero) zero := equiv_trans (equiv_symm (zero_add (neg zero))) (add_neg zero)
    have drop : LE (sub top (add (mul (qreal half) (qreal A)) penalty)) top :=
      (le_congr (equiv_refl _) (add_zero _)).mp
        (add_le_add (le_refl top) ((le_congr (equiv_refl _) negZero).mp ((neg_le_neg_iff _ _).mpr nonnegative)))
    have score := target_unique_dominant_score code model target fit positive outer small h hIn maximal
      (2*C) ((4*D)*C) k linear split.2 separated pivot
    have kl := targetKLAllowance_bound code target (k+1) (k+3) r unit (by omega)
    have final := add_le_add score kl
    let S := targetUniqueScoreConstant n D code.grid.cells.length (2*C) ((4*D)*C) k
    let K := targetKLConstant code target (k+1)
    let R := oddsPower r (k+3)
    let lead := mul c (qreal (oddsPower r (k+2)))
    have group := equiv_trans (add_assoc lead (qreal (QProb.scale S R)) (qreal (QProb.scale K R)))
      (add_congr (equiv_refl lead) (sumScales S K R))
    exact le_trans raw (le_trans drop ((le_congr (equiv_refl _) group).mp final))
  · have empty := target_gain_nonpositive_of_reference_le ref.cost model.cost high
    have leading := mul_nonnegative (target_coefficient_nonnegative code target positive h hIn maximal (k+2) pivot)
      (qNonneg (oddsPower r (k+2)))
    exact le_trans empty ((le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add leading (qNonneg _)))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
