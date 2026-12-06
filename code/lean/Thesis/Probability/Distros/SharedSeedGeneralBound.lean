import Thesis.Probability.Distros.SharedSeedBinaryAverage

/-!
For actual acceptance `a`, uniform on a slice of cardinality `N`, the
proposal has at least `a log₂ N` bits of entropy. Each local minority mass
is bounded by rejection in that component. Averaging over the original
seed law bounds its mean by both `1-a` and one half. The affine
binary-entropy estimates and the independent-product entropy formula
give the finite penalty `n h₂(min(1-a, 1/2))`.

The certain-acceptance case uses its separate sharp theorem. No Gibbs
reference with a zero cell is invoked. The near-certain result makes
the same estimate at a required minimum rate, even when the actual
proposal accepts more often.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

/-- The smaller of the unconditional rejection rate and one half. -/
def Protocol.rejectionCap [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1)) : QProb :=
  if QProb.LE (model.rejection k) half then model.rejection k else half

theorem Protocol.rejectionCap_le_half [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1)) :
    QProb.LE (model.rejectionCap k) half := by
  by_cases small : QProb.LE (model.rejection k) half
  · simpa only [Protocol.rejectionCap, if_pos small] using small
  · simp only [Protocol.rejectionCap, if_neg small]
    exact QProb.le_refl _

private theorem listSum_natural (n : Nat) :
    QProb.Equiv (QProb.listSum (List.replicate n QProb.one)) (QProb.ofNat n) := by
  induction n with
  | zero => exact QProb.equiv_refl _
  | succ n ih =>
    rw [List.replicate_succ]
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl QProb.one) ih) ?_
    change (1 * 1 + n * 1) * 1 = (n + 1) * (1 * 1)
    omega

private theorem logSum_constant (n : Nat) (score : ExactLog) :
    ExactLog.Equiv (ExactLog.listSum ((List.finRange n).map (fun _ => score))) (ExactLog.scaleNat n score) := by
  have term : (List.replicate n QProb.one).map (fun weight => ExactLog.scaleRatio weight score) =
      List.replicate n score := by
    simp only [List.map_replicate, ExactLog.scaleRatio_one]
  rw [List.map_const', List.length_finRange, ← term]
  have equal := ExactLog.equiv_trans (ExactLog.listSum_scaleRatio_weights (List.replicate n QProb.one) score)
    (ExactLog.scaleRatio_weight_congr (listSum_natural n) score)
  have scales : ExactLog.scaleRatio (QProb.ofNat n) score = ExactLog.scaleNat n score := by
    cases score
    simp only [ExactLog.scaleRatio, ExactLog.scaleNat, QProb.ofNat, Nat.mul_one]
  rwa [scales] at equal

private theorem weighted_rejection_bound [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (i : Fin n) :
    QProb.LE (QProb.listSum (model.grid.cells.map (fun z =>
      QProb.mul (model.seed.pmf z) (minorMass (model.chance z i))))) (model.rejectionCap k) := by
  by_cases small : QProb.LE (model.rejection k) half
  · rw [Protocol.rejectionCap, if_pos small]
    have estimate := QProb.listSum_map_mono model.grid.cells
      (fun z => QProb.mul (model.seed.pmf z) (minorMass (model.chance z i)))
      (fun z => QProb.mul (model.seed.pmf z) ((model.component z).probVal (fun word => !sliceEvent n k word)))
      (fun z _ => QProb.mul_le_mul (QProb.le_refl _) (model.minor_le_component_rejection z i k))
    exact QProb.le_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (model.proposal_event (fun word => !sliceEvent n k word))) estimate
  · rw [Protocol.rejectionCap, if_neg small]
    have estimate := QProb.listSum_map_mono model.grid.cells
      (fun z => QProb.mul (model.seed.pmf z) (minorMass (model.chance z i)))
      (fun z => QProb.mul (model.seed.pmf z) half)
      (fun z _ => QProb.mul_le_mul (QProb.le_refl (model.seed.pmf z)) (minorMass_le_half (model.chance z i) (model.bounded z i)))
    have constant := QProb.equiv_trans (QProb.listSum_map_congr model.grid.cells _ _
      (fun z => QProb.mul_comm (model.seed.pmf z) half))
      (by
        have sum := QProb.mul_listSum half (model.grid.cells.map model.seed.pmf)
        rw [List.map_map] at sum
        exact QProb.equiv_trans (QProb.equiv_symm sum) (QProb.equiv_trans
          (QProb.mul_congr (QProb.equiv_refl _) (model.seed.pmf_grid_normalization model.grid model.support))
          (QProb.mul_one _)))
    exact QProb.le_congr (QProb.equiv_refl _) constant estimate

private theorem mean_product_entropy_le [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (positive : 0 < (model.rejectionCap k).num) :
    ExactLog.LE (ExactLog.listSum (model.grid.cells.map
        (fun z => ExactLog.scaleRatio (model.seed.pmf z) (wordEntropy (model.component z)))))
      (ExactLog.scaleNat n (binaryEntropy (model.rejectionCap k))) := by
  let cap := model.rejectionCap k
  let params := fun z i => minorMass (model.chance z i)
  let score := fun z i => ExactLog.scaleRatio (model.seed.pmf z) (binaryEntropy (params z i))
  have expression (z : Z) :
      ExactLog.Equiv (ExactLog.scaleRatio (model.seed.pmf z) (wordEntropy (model.component z)))
        (ExactLog.listSum ((List.finRange n).map (score z))) := by
    have product := ExactLog.equiv_trans (model.component_entropy z)
      (ExactLog.listSum_map_congr (List.finRange n) _
        (fun i => binaryEntropy (params z i)) (fun i _ => binaryEntropy_minor _ (model.bounded z i)))
    have inside := ExactLog.listSum_scaleRatio ((List.finRange n).map (fun i => binaryEntropy (params z i)))
      (model.seed.pmf z)
    rw [List.map_map] at inside
    exact ExactLog.equiv_trans (ExactLog.scaleRatio_value_congr _ product) (ExactLog.equiv_symm inside)
  have transposed := ExactLog.equiv_trans
    (ExactLog.listSum_map_congr model.grid.cells _ _ (fun z _ => expression z))
    (logSum_exchange model.grid.cells (List.finRange n) score)
  have bound (i : Fin n) : ExactLog.LE (ExactLog.listSum (model.grid.cells.map (fun z => score z i)))
      (binaryEntropy cap) :=
    binaryEntropy_weighted_upper model.grid.cells model.seed.pmf (fun z => params z i)
      (model.seed.pmf_grid_normalization model.grid model.support)
      (fun z _ => QProb.le_trans (minorMass_le_half _ (model.bounded z i)) (by decide)) cap positive
      (model.rejectionCap_le_half k) (weighted_rejection_bound model k i)
  exact (ExactLog.le_congr (ExactLog.equiv_symm transposed) (logSum_constant n (binaryEntropy cap))).mp
    (ExactLog.listSum_map_le (List.finRange n) _ _ (fun i _ => bound i))

private theorem log_sub_le_iff (a b c : ExactLog) :
    ExactLog.LE (ExactLog.sub a c) b ↔ ExactLog.LE a (ExactLog.add b c) := by
  have recover := ExactLog.equiv_trans (ExactLog.add_comm (ExactLog.sub a c) c) (ExactLog.add_sub_cancel a c)
  exact ((ExactLog.add_le_add_right_iff (ExactLog.sub a c) b c).symm).trans
    (ExactLog.le_congr recover (ExactLog.equiv_refl _))

/-- The general unconditional shared-seed bound. This form exposes the
sum of the seed cost and the maximal private-entropy contribution. -/
theorem Protocol.general_acceptance_bound [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (uniform : model.UniformOnAcceptance k) :
    ExactLog.LE (ExactLog.scaleRatio (model.acceptance k) (sliceLog n k))
      (ExactLog.add model.cost (ExactLog.scaleNat n (binaryEntropy (model.rejectionCap k)))) := by
  by_cases positive : 0 < (model.rejectionCap k).num
  · exact ExactLog.le_trans (model.acceptance_entropy_le k uniform)
      (ExactLog.le_trans model.proposal_entropy_le (ExactLog.add_le_add (ExactLog.le_refl _)
        (mean_product_entropy_le model k positive)))
  · have rejectionZero : (model.rejection k).num = 0 := by
      by_cases small : QProb.LE (model.rejection k) half
      · exact Nat.eq_zero_of_not_pos (by simpa only [Protocol.rejectionCap, if_pos small] using positive)
      · exact False.elim (positive (by rw [Protocol.rejectionCap, if_neg small]; exact Nat.zero_lt_one))
    have noReject := (QProb.equiv_num_zero_iff (model.rejection_is_complement k)).mp rejectionZero
    have bounded := num_le_den (model.proposal.probVal_le_one (sliceEvent n k))
    change (model.acceptance k).num ≤ (model.acceptance k).den at bounded
    have all : QProb.Equiv (model.acceptance k) QProb.one := by
      change (model.acceptance k).den - (model.acceptance k).num = 0 at noReject
      change (model.acceptance k).num * 1 = 1 * (model.acceptance k).den
      omega
    have scaled := ExactLog.scaleRatio_weight_congr all (sliceLog n k)
    rw [ExactLog.scaleRatio_one] at scaled
    have lower := (ExactLog.le_congr (ExactLog.equiv_symm scaled) (ExactLog.equiv_refl _)).mp
      (model.certain_cost_lower k all uniform)
    have penaltyNonnegative : ExactLog.LE ExactLog.zero
        (ExactLog.scaleNat n (binaryEntropy (model.rejectionCap k))) := by
      let p := model.rejectionCap k
      have bounded := QProb.le_trans (model.rejectionCap_le_half k) (show QProb.LE half QProb.one from by decide)
      have nonnegative : ExactLog.LE ExactLog.zero (binaryEntropy p) :=
        ExactLog.add_nonnegative (entropyTerm_nonnegative p bounded)
          (entropyTerm_nonnegative (otherMass p) (otherMass_bounded p))
      have scaled := ExactLog.scaleRatio_nonnegative (QProb.ofNat n) nonnegative
      have same : ExactLog.scaleRatio (QProb.ofNat n) (binaryEntropy p) =
          ExactLog.scaleNat n (binaryEntropy p) := by
        unfold ExactLog.scaleRatio ExactLog.scaleNat QProb.ofNat
        simp only [Nat.mul_one]
      rwa [same] at scaled
    exact ExactLog.le_trans lower (ExactLog.le_add_of_nonneg_right _ _ penaltyNonnegative)

/-- `a log₂ N - n h₂(min(1-a,1/2)) ≤ H(Z)`, at actual acceptance `a`. -/
theorem Protocol.general_cost_lower [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (uniform : model.UniformOnAcceptance k) :
    ExactLog.LE (ExactLog.sub (ExactLog.scaleRatio (model.acceptance k) (sliceLog n k))
      (ExactLog.scaleNat n (binaryEntropy (model.rejectionCap k)))) model.cost :=
  (log_sub_le_iff _ _ _).mpr (model.general_acceptance_bound k uniform)

theorem otherMass_antitone {p q : QProb} (ordered : QProb.LE p q)
    (pBound : QProb.LE p QProb.one) (qBound : QProb.LE q QProb.one) :
    QProb.LE (otherMass q) (otherMass p) := by
  have first := congrArg (· * q.den) (Nat.sub_add_cancel (num_le_den pBound))
  have second := congrArg (· * p.den) (Nat.sub_add_cancel (num_le_den qBound))
  change (p.den - p.num + p.num) * q.den = p.den * q.den at first
  change (q.den - q.num + q.num) * p.den = q.den * p.den at second
  rw [Nat.add_mul] at first second
  have same := Nat.mul_comm p.den q.den
  change (q.den - q.num) * p.den ≤ (p.den - p.num) * q.den
  change p.num * q.den ≤ q.num * p.den at ordered
  omega

theorem binaryEntropy_lowerHalf_mono {p q : QProb} (comparison : QProb.LE p q)
    (lowerHalf : QProb.LE q half) : ExactLog.LE (binaryEntropy p) (binaryEntropy q) := by
  have qBound := QProb.le_trans lowerHalf (show QProb.LE half QProb.one from by decide)
  have pBound := QProb.le_trans comparison qBound
  have above : QProb.LE half (otherMass q) := by
    change 1 * q.den ≤ (q.den - q.num) * 2
    change q.num * 2 ≤ 1 * q.den at lowerHalf
    omega
  have bound := binaryEntropy_antitone (otherMass p) (otherMass q) (otherMass_bounded p) above
    (otherMass_antitone comparison pBound qBound)
  exact (ExactLog.le_congr (binaryEntropy_symm p pBound) (binaryEntropy_symm q qBound)).mp bound

/-- Near-certain acceptance, uniformly in slice size. The certain witness
costs `log₂ N` at every required rate, while every feasible model costs
at least `threshold log₂ N - n h₂(1-threshold)` from half upwards. -/
theorem Protocol.near_certain_cost_lower [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (threshold : QProb) (fit : model.Feasible k threshold) (above : QProb.LE half threshold) :
    ExactLog.LE (ExactLog.sub (ExactLog.scaleRatio threshold (sliceLog n k))
      (ExactLog.scaleNat n (binaryEntropy (otherMass threshold)))) model.cost := by
  have acceptanceBound := model.proposal.probVal_le_one (sliceEvent n k)
  have thresholdBound := QProb.le_trans fit.accepted acceptanceBound
  have rejectOrder := QProb.le_congr (QProb.equiv_symm (model.rejection_is_complement k)) (QProb.equiv_refl _)
    (otherMass_antitone fit.accepted thresholdBound acceptanceBound)
  have rejectHalf : QProb.LE (otherMass threshold) half := by
    change 1 * threshold.den ≤ threshold.num * 2 at above
    change (threshold.den - threshold.num) * 2 ≤ 1 * threshold.den
    omega
  have capBelow := QProb.le_trans rejectOrder rejectHalf
  have rejectEq : model.rejectionCap k = model.rejection k := if_pos capBelow
  have entropy := binaryEntropy_lowerHalf_mono rejectOrder rejectHalf
  have penalty : ExactLog.LE (ExactLog.scaleNat n (binaryEntropy (model.rejectionCap k)))
      (ExactLog.scaleNat n (binaryEntropy (otherMass threshold))) := by
    rw [rejectEq]
    cases n with
    | zero =>
      exact (ExactLog.le_congr (ExactLog.equiv_symm (ExactLog.scaleNat_zero _))
        (ExactLog.equiv_symm (ExactLog.scaleNat_zero _))).mp (ExactLog.le_refl _)
    | succ n =>
      exact (ExactLog.scaleNat_le_scaleNat_iff (n + 1) (Nat.succ_pos n) _ _).mpr entropy
  have logNonneg : ExactLog.LE ExactLog.zero (sliceLog n k) := by
    apply (ExactLog.log_le_log_iff _ _).mpr
    change 1 * 1 ≤ (sliceGrid n k).cells.length * 1
    have := sliceGrid_positive n k
    omega
  apply (log_sub_le_iff _ _ _).mpr
  exact ExactLog.le_trans (ExactLog.scaleRatio_weight_mono fit.accepted (sliceLog n k) logNonneg)
    (ExactLog.le_trans (model.general_acceptance_bound k fit.uniform)
      (ExactLog.add_le_add (ExactLog.le_refl _) penalty))

end Thesis.Probability.Distros.SharedSeedAcceptance
