import Thesis.Probability.Distros.SharedSeedTargetConverseRadius
import Thesis.Probability.Distros.SharedSeedTargetEntropyBudget
import Thesis.Probability.Distros.SharedSeedEntropyLedgerError

/-!
# Entropy budget at the actual rejection

The score of the dominant-label transfers is the only term that
can improve on the one-flip reference at leading order. Keeping
the concentration penalty in the budget makes it possible to
control the allocation of rejection before sharpening the score.
The surviving KL allowance is quadratic in the dominant transfer
bound, even when the seed law has arbitrarily many extra labels.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance competitiveBudgetWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem leReal {p q : QProb} (below : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem scaleRead (c : Nat) (p : QProb) :
    Equiv (mul (qreal (QProb.ofNat c)) (qreal p)) (qreal (QProb.scale c p)) :=
  equiv_trans (mulReal _ _) (eqReal (by simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]))

/-- The selected part of the transfer score uses the rejection
ledger as its reference, so a transfer between tied target cells
can have a nonzero score at positive rejection. -/
def targetDominantScore {Z : Type u} [DecidableEq Z] {n : Nat}
    (code : Code n) (model : Protocol Z n) : ConstructiveReal :=
  nats (code.directedScore model (complement (model.seed.nondominant (code.modal model) model.grid))
    (Code.targetScore (code.rejectionLedger model)))

/-- The rational bound on the physical mass of transfers from
dominant labels at separation k+1. -/
def targetDominantMassBound {n : Nat} (code : Code n) (target : Distro (Word n))
    (k : Nat) (r : QProb) : QProb :=
  QProb.mul (QProb.scale code.grid.cells.length (oddsPower (QProb.scale (8*target.record.den) r) k)) r

/-- Part of the KL allowance remaining after paying for the
nondominant labels. Its degree at rejection zero is 2(k+1). -/
def targetKLAllowance {n : Nat} (code : Code n) (target : Distro (Word n))
    (k : Nat) (r : QProb) : ConstructiveReal :=
  let U := qreal (targetDominantMassBound code target k r)
  let K := qreal (QProb.ofNat (code.grid.cells.length*(2*target.record.den)))
  mul K (mul (ofSignedRatio ⟨2,1,by decide⟩) (mul U U))

set_option maxHeartbeats 1300000 in
/-- Subtracting the one-flip cost retains the penalty for spreading
rejection and leaves an extra half nat per unit of discarded seed
mass. The caller supplies its ledger penalty, so the estimate also
applies at tied target masses. -/
theorem target_competitive_budget {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (target : Distro (Word n)) {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (competitive : ExactLog.LE model.cost (target.entropy code.grid targetSupport))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (k : Nat) (separated : SeparatedAt code (k+1)) (reference : ExactLog) (penalty : ConstructiveReal)
    (penaltyBound : LE penalty (sub (nats ((code.rejectionLedger model).entropy code.grid
      (code.rejectionLedger_support model))) (nats reference))) :
    LE (sub (nats reference) (nats model.cost))
      (sub (add (targetDominantScore code model) (targetKLAllowance code target k (code.rejection model)))
        (add (mul (qreal half) (qreal (code.outsideMass model))) penalty)) := by
  let B := code.rejectionLedger model
  let P := model.seed.map (code.modal model)
  let r := code.rejection model
  let A := code.outsideMass model
  let T := code.transfer model
  let U := targetDominantMassBound code target k r
  let C := code.grid.cells.length*(2*target.record.den)
  let D := target.record.den
  let lost := model.seed.nondominant (code.modal model) model.grid
  let capBits := ExactLog.ofSignedRatio (QProb.ofNat (D+1)).toSignedRatio
  have dims := targetGeometryRadius_checks code target r small
  have outside : QProb.LE A (targetOutsideTolerance code target) :=
    fit.outside_le_of_entropy_continuity code model targetSupport competitive _ Nat.zero_lt_one dims.2.1
  have tolerance := targetOutsideTolerance_checks code target A outside
  have transfer : QProb.LE T (QProb.add A U) :=
    fit.transfer_le_distance code model r dims.1 (QProb.le_refl r) positive tolerance.1 k separated
  have smallT := QProb.le_trans (code.transfer_le_linear_rejection model) dims.2.2.2
  have kl := targetLedger_modal_KL code model target fit positive dims.2.2.1 smallT
  have pay := target_pay_discarded code model target fit targetSupport positive competitive small
  have decomposed := code.reference_gain_eq_directed_budget model
    (targetRejectionLedger_positive code model target fit positive) reference (complement lost)
  let KL := nats (P.relativeEntropy B code.grid (code.modalSupport model) (code.rejectionLedger_support model)
    (targetRejectionLedger_positive code model target fit positive))
  let charge := sub (nats (B.entropy code.grid (code.rejectionLedger_support model))) (nats reference)
  have reform : complement (complement lost) = lost := by
    funext z
    simp only [complement,Bool.not_not]
  rw [reform] at decomposed
  have smallA : LE (mul (qreal (QProb.ofNat C)) (qreal A)) (ofSignedRatio ⟨1,4,by decide⟩) :=
    (le_congr (scaleRead C A) (equiv_refl _)).mpr (leReal tolerance.2.2)
  have transferReal : LE (qreal T) (add (qreal A) (qreal U)) :=
    (le_congr (equiv_refl _) (equiv_symm (addReal A U))).mp (leReal transfer)
  have klReal : LE KL (mul (qreal (QProb.ofNat C)) (mul (qreal T) (qreal T))) :=
    (le_congr (equiv_refl KL) (equiv_symm (equiv_trans
      (mul_congr (equiv_refl _) (mulReal T T)) (scaleRead C _)))).mp kl
  exact directed_entropy_budget (sub (nats reference) (nats model.cost)) KL
    (targetDominantScore code model) (nats (code.directedScore model lost (Code.targetScore B)))
    charge (nats (code.modalLoss model)) (qreal A) (qreal U) (qreal (QProb.ofNat C))
    (nats capBits) penalty decomposed
    (leReal (QProb.zero_le A)) (leReal (QProb.zero_le (QProb.ofNat C))) smallA
    (qreal T) (leReal (QProb.zero_le T)) transferReal klReal pay.1 pay.2 penaltyBound

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
