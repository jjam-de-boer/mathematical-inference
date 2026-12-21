import Thesis.Probability.Distros.SharedSeedTargetConcentration

/-!
# Log scores of the repaired ledger

The rejection ledger differs from the accepted target by at most
actual rejection in every cell. Each positive reference mass
stays above half a target ticket. A log ratio can therefore change
by at most twice the inverse floor times rejection. This error
multiplies the mass of an accepted transfer, including when its
leading score is zero because the target masses agree.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance logTransferWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat}
    (code : Code n) (model : Protocol Z n) (target : Distro (Word n))

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem natsEq {p q : ExactLog} (same : ExactLog.Equiv p q) : Equiv (nats p) (nats q) :=
  mul_congr (ExactLog.interpret_congr same) (equiv_refl _)

private theorem natsAdd (p q : ExactLog) :
    Equiv (nats (ExactLog.add p q)) (add (nats p) (nats q)) :=
  equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl _)) (add_mul _ _ _)

/-- The reference log ratio of any actual transfer is at most the
target log ratio plus the stated linear allowance. No ordering of
the two target words is needed. -/
theorem target_rejection_log_upper {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (v w : Word n)
    (vIn : v ∈ code.grid.cells) (wIn : w ∈ code.grid.cells)
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    let B := code.rejectionLedger model
    LE (nats (flipScore B v w))
      (add (nats (flipScore target v w)) (qreal (QProb.scale (4*target.record.den) (code.rejection model)))) := by
  intro B
  let D := target.record.den
  let r := code.rejection model
  let live := targetRejectionLedger_positive code model target fit positive
  let F : QProb := ⟨1,2*D,Nat.mul_pos (by decide) target.record.den_pos⟩
  let Qv : PositiveRatio := ⟨(target.pmf v).num,(target.pmf v).den,positive v vIn,(target.pmf v).den_pos⟩
  let Qw : PositiveRatio := ⟨(target.pmf w).num,(target.pmf w).den,positive w wIn,(target.pmf w).den_pos⟩
  let Bv : PositiveRatio := ⟨(B.pmf v).num,(B.pmf v).den,live v vIn,(B.pmf v).den_pos⟩
  let Bw : PositiveRatio := ⟨(B.pmf w).num,(B.pmf w).den,live w wIn,(B.pmf w).den_pos⟩
  have tight : QProb.LE r F :=
    QProb.le_trans near (by
      change 1*(2*D) ≤ 1*(4*D)
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right D (by decide : 2 ≤ 4))
  have floorB : QProb.LE F Bw.toQProb := targetRejectionLedger_floor code model target fit positive w wIn near
  have floorQ : QProb.LE F Qv.toQProb := by
    change 1*D ≤ (target.pmf v).num*(2*D)
    rw [Nat.one_mul]
    simpa only [Nat.mul_assoc] using Nat.le_mul_of_pos_left D (Nat.mul_pos (positive v vIn) (by decide : 0 < 2))
  have invQ : Qv.den ≤ (2*D)*Qv.num := by
    change 1*Qv.den ≤ Qv.num*(2*D) at floorQ
    simpa only [Nat.one_mul,Nat.mul_comm] using floorQ
  have invB : Bw.den ≤ (2*D)*Bw.num := by
    change 1*Bw.den ≤ Bw.num*(2*D) at floorB
    simpa only [Nat.one_mul,Nat.mul_comm] using floorB
  have closeV := (targetRejectionLedger_close code model target fit v vIn).1
  have closeW := (targetRejectionLedger_close code model target fit w wIn).2
  have positiveIncrease := natural_log_increase_le_scaled_width Qv Bv r (2*D)
    invQ closeV (QProb.le_trans tight floorQ)
  have decrease := natural_log_increase_le_scaled_width Bw Qw r (2*D)
    invB closeW (QProb.le_trans tight floorB)
  let targetRatio := Qv.mul Qw.inv
  let rise := Bv.mul Qv.inv
  let fall := Qw.mul Bw.inv
  have ratios : PositiveRatio.Equiv (Bv.mul Bw.inv) (targetRatio.mul (rise.mul fall)) := by
    simp only [PositiveRatio.Equiv,PositiveRatio.toQProb,PositiveRatio.mul,PositiveRatio.inv,
      QProb.Equiv,targetRatio,rise,fall]
    ac_rfl
  have logs : ExactLog.Equiv (flipScore B v w)
      (ExactLog.add (flipScore target v w) (ExactLog.add (ExactLog.log rise) (ExactLog.log fall))) := by
    refine ExactLog.equiv_trans (flipScore_log_ratio B v w (live v vIn) (live w wIn)) ?_
    refine ExactLog.equiv_trans ((ExactLog.log_equiv_log_iff _ _).mpr ratios) ?_
    rw [← ExactLog.log_mul targetRatio (rise.mul fall),← ExactLog.log_mul rise fall]
    exact ExactLog.add_congr (ExactLog.equiv_symm (flipScore_log_ratio target v w (positive v vIn) (positive w wIn)))
      (ExactLog.equiv_refl _)
  have shifted := equiv_trans (natsEq logs) (equiv_trans (natsAdd _ _)
    (add_congr (equiv_refl _) (natsAdd _ _)))
  let tick := QProb.scale (2*D) r
  have collect : QProb.Equiv (QProb.add tick tick) (QProb.scale (4*D) r) := by
    refine QProb.equiv_trans (QProb.add_mk_same_den r.den r.den_pos tick.num tick.num) ?_
    change ((2*D*r.num)+(2*D*r.num))*r.den = (4*D*r.num)*r.den
    rw [← Nat.two_mul,← Nat.mul_assoc 2 (2*D) r.num,← Nat.mul_assoc 2 2 D]
  have twoTicks := equiv_trans (addReal tick tick) (eqReal collect)
  exact (le_congr (equiv_symm shifted) (add_congr (equiv_refl _) twoTicks)).mp
    (add_le_add (le_refl _) (add_le_add positiveIncrease decrease))

/-- The rejection ledger's smallest cell gives one common score
ceiling in bits, independent of the protocol denominator. -/
theorem target_rejection_log_cap {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (v w : Word n)
    (vIn : v ∈ code.grid.cells) (wIn : w ∈ code.grid.cells)
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    ExactLog.LE (flipScore (code.rejectionLedger model) v w)
      (ExactLog.ofSignedRatio (QProb.ofNat (target.record.den+1)).toSignedRatio) := by
  let B := code.rejectionLedger model
  let D := target.record.den
  have live := targetRejectionLedger_positive code model target fit positive
  let m : PositiveRatio := ⟨(B.pmf w).num,(B.pmf w).den,live w wIn,(B.pmf w).den_pos⟩
  have lo := targetRejectionLedger_floor code model target fit positive w wIn near
  have first : m.den ≤ 2*D*m.num := by
    change 1*m.den ≤ m.num*(2*D) at lo
    simpa only [Nat.one_mul,Nat.mul_comm] using lo
  have size : 2*D ≤ 2^(D+1) := by
    rw [Nat.pow_succ,Nat.mul_comm 2 D]
    exact Nat.mul_le_mul_right 2 (Nat.le_of_lt Nat.lt_two_pow_self)
  have cap : ExactLog.LE (Code.targetScore B w) (ExactLog.ofSignedRatio (QProb.ofNat (D+1)).toSignedRatio) := by
    rw [Code.targetScore_value B w (live w wIn)]
    have width := Nat.le_trans first (Nat.mul_le_mul_right m.num size)
    simpa only [ExactLog.LE,ExactLog.log,ExactLog.ofSignedRatio,PositiveRatio.LE,PositiveRatio.toQProb,
      PositiveRatio.inv,PositiveRatio.ofNat,PositiveRatio.pow,QProb.LE,QProb.ofNat,QProb.toSignedRatio,
      Int.toNat_natCast,Int.toNat_neg_natCast,Nat.one_mul,Nat.mul_one,Nat.pow_zero,Nat.pow_one,Nat.one_pow] using width
  have neg : ExactLog.LE (ExactLog.neg (Code.targetScore B v)) ExactLog.zero := (ExactLog.neg_le_neg_iff (Code.targetScore B v) ExactLog.zero).mpr
    (Code.targetScore_nonneg B v (live v vIn))
  have bound := ExactLog.add_le_add cap neg
  rw [ExactLog.add_zero] at bound
  exact bound

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
