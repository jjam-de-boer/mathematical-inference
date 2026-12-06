import Thesis.Probability.Distros.SharedSeedGeneralBound

/-!
Quantitative comparison with the certain-acceptance witness. The two
bounds enclose the best possible cost at a near-certain threshold, even
if the intermediate optimum has no known rational attaining seed.
The loss in the lower bound is explicit. The optional dyadic comparison
uses the library's entropy continuity threshold to certify that loss
with a rational binary-entropy allowance.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

/-- An explicit modulus at the zero-entropy endpoint. `p` may be zero;
the tolerance is positive and the reference law is deterministic. -/
theorem binaryEntropy_le_tolerance (p : QProb) (bounded : QProb.LE p QProb.one)
    (tolerance : QProb) (positive : 0 < tolerance.num)
    (small : QProb.LE p (bitGrid.continuityThreshold tolerance)) :
    ExactLog.LE (binaryEntropy p) (ExactLog.ofSignedRatio tolerance.toSignedRatio) := by
  let first := bitLaw p bounded
  let last := bitLaw QProb.zero (QProb.zero_le _)
  let delta := bitGrid.continuityThreshold tolerance
  have read (x : Bool) : QProb.Equiv (first.pmf x) (if x then p else otherMass p) := by
    cases x
    · exact bitLaw_pmf_false p bounded
    · exact bitLaw_pmf_true p bounded
  have target (x : Bool) : QProb.Equiv (last.pmf x) (if x then QProb.zero else QProb.one) := by
    cases x
    · exact bitLaw_pmf_false QProb.zero (QProb.zero_le _)
    · exact bitLaw_pmf_true QProb.zero (QProb.zero_le _)
  have firstClose (x : Bool) (_ : x ∈ bitGrid.cells) :
      QProb.LE (first.pmf x) (QProb.add (last.pmf x) delta) := by
    apply QProb.le_congr (QProb.equiv_symm (read x))
      (QProb.add_congr (QProb.equiv_symm (target x)) (QProb.equiv_refl _))
    cases x
    · exact QProb.le_trans (otherMass_bounded p) (QProb.le_add_left _ _)
    · have neutral := QProb.equiv_trans (QProb.add_comm QProb.zero delta) (QProb.add_zero delta)
      exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm neutral) small
  have lastClose (x : Bool) (_ : x ∈ bitGrid.cells) :
      QProb.LE (last.pmf x) (QProb.add (first.pmf x) delta) := by
    apply QProb.le_congr (QProb.equiv_symm (target x))
      (QProb.add_congr (QProb.equiv_symm (read x)) (QProb.equiv_refl _))
    cases x
    · have weights := QProb.equiv_trans (QProb.add_comm (otherMass p) p) (otherMass_add p bounded)
      exact QProb.le_congr weights (QProb.equiv_refl _) (QProb.add_le_add (QProb.le_refl _) small)
    · exact QProb.zero_le _
  have estimate := (first.entropy_uniform_continuity last bitGrid
    (fun atom _ _ => bitGrid_complete atom.1) (fun atom _ _ => bitGrid_complete atom.1)
    tolerance positive firstClose lastClose).1
  have vanishes : ExactLog.Equiv (binaryEntropy QProb.zero) ExactLog.zero := by decide
  have transferred := (ExactLog.le_congr (bitLaw_entropy p bounded)
    (ExactLog.add_congr (ExactLog.equiv_trans (bitLaw_entropy QProb.zero (QProb.zero_le _)) vanishes)
      (ExactLog.equiv_refl _))).mp estimate
  rwa [ExactLog.zero_add] at transferred

/-- The gap between the cost of the certain witness and the cost of any
admissible proposal is at most `(1-threshold) log₂ N + n h₂(1-threshold)`.
Together with the explicit certain witness this encloses the best cost
from both sides. -/
theorem Protocol.near_certain_gap [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (threshold : QProb) (fit : model.Feasible k threshold) (above : QProb.LE half threshold) :
    ExactLog.LE (sliceLog n k) (ExactLog.add model.cost
      (ExactLog.add (ExactLog.scaleRatio (otherMass threshold) (sliceLog n k))
        (ExactLog.scaleNat n (binaryEntropy (otherMass threshold))))) := by
  let L := sliceLog n k
  let penalty := ExactLog.scaleNat n (binaryEntropy (otherMass threshold))
  let retained := ExactLog.scaleRatio threshold L
  let lost := ExactLog.scaleRatio (otherMass threshold) L
  have unit := QProb.le_trans fit.accepted (model.proposal.probVal_le_one (sliceEvent n k))
  have decomposition := ExactLog.equiv_trans
    (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight threshold (otherMass threshold) L))
    (ExactLog.scaleRatio_weight_congr (otherMass_add threshold unit) L)
  rw [ExactLog.scaleRatio_one] at decomposition
  have lower := model.near_certain_cost_lower k threshold fit above
  have restored : ExactLog.Equiv (ExactLog.add (ExactLog.sub retained penalty) penalty) retained :=
    ExactLog.equiv_trans (ExactLog.add_comm _ _) (ExactLog.add_sub_cancel _ _)
  have relation := (ExactLog.le_congr restored (ExactLog.equiv_refl _)).mp
    ((ExactLog.add_le_add_right_iff _ _ penalty).mpr lower)
  have loaded := (ExactLog.add_le_add_right_iff _ _ lost).mpr relation
  refine (ExactLog.le_congr decomposition ?_).mp loaded
  rw [ExactLog.add_assoc]
  exact ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _)

/-- The same gap with a certified rational bound for binary entropy.
This gives a finite near-certain comparison without assuming the
existence of an optimizer at intermediate thresholds. -/
theorem Protocol.near_certain_certified_gap [DecidableEq Z] (model : Protocol Z n)
    (k : Fin (n + 1)) (threshold : QProb) (fit : model.Feasible k threshold)
    (above : QProb.LE half threshold) (tolerance : QProb) (positive : 0 < tolerance.num)
    (small : QProb.LE (otherMass threshold) (bitGrid.continuityThreshold tolerance)) :
    ExactLog.LE (sliceLog n k) (ExactLog.add model.cost
      (ExactLog.add (ExactLog.scaleRatio (otherMass threshold) (sliceLog n k))
        (ExactLog.scaleNat n (ExactLog.ofSignedRatio tolerance.toSignedRatio)))) := by
  have bound := binaryEntropy_le_tolerance (otherMass threshold) (otherMass_bounded threshold)
    tolerance positive small
  have scaled : ExactLog.LE (ExactLog.scaleNat n (binaryEntropy (otherMass threshold)))
      (ExactLog.scaleNat n (ExactLog.ofSignedRatio tolerance.toSignedRatio)) := by
    cases n with
    | zero =>
      exact (ExactLog.le_congr (ExactLog.equiv_symm (ExactLog.scaleNat_zero _))
        (ExactLog.equiv_symm (ExactLog.scaleNat_zero _))).mp (ExactLog.le_refl _)
    | succ n => exact (ExactLog.scaleNat_le_scaleNat_iff (n + 1) (Nat.succ_pos n) _ _).mpr bound
  exact ExactLog.le_trans (model.near_certain_gap k threshold fit above)
    (ExactLog.add_le_add (ExactLog.le_refl _) (ExactLog.add_le_add (ExactLog.le_refl _) scaled))

end Thesis.Probability.Distros.SharedSeedAcceptance
