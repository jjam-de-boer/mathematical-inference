import Thesis.Probability.Distros.SharedSeedNonuniformWitness
import Thesis.Probability.Distros.SharedSeedDirectedTransfer
import Thesis.Probability.Distros.SharedSeedExactRejectionConcentration
import Thesis.Probability.Distros.RelativeEntropySupport
import Thesis.Probability.Distros.LogExpectation

/-!
# Actual proposal accounting for a nonuniform target

The target law supplies the accepted mass in each cell after division
by the actual acceptance probability. Unconditioning multiplies by
that same probability. The modal projection estimate is independent
of uniformity, which allows the exact transfer ledger to use arbitrary
rational target probabilities.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance targetLedgerWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
variable {target : Distro (Word n)} {threshold : QProb}

theorem TargetFeasible.accepted_pmf (fit : TargetFeasible code model target threshold)
    (word : Word n) (listed : word ∈ code.grid.cells) :
    QProb.Equiv (model.proposal.probVal (singletonEvent word))
      (QProb.mul (model.proposal.probVal code.accept) (target.pmf word)) := by
  let accepted := model.proposal.probVal code.accept
  let event := singletonEvent word
  have inside : (fun a => code.accept a && event a) = event := by
    funext a
    by_cases same : a = word
    · subst a
      simp only [(code.accepts_iff word).mpr listed,Bool.true_and]
    · simp only [event,singletonEvent,decide_eq_false same,Bool.and_false]
  have divided := model.proposal.conditionOn_probVal code.accept event fit.supported
  rw [inside] at divided
  refine QProb.equiv_symm (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl accepted)
    (QProb.equiv_trans (QProb.equiv_symm (fit.same event)) divided)) ?_)
  exact QProb.mul_div_cancel _ accepted fit.supported

/-- Each modal cell is within `(n+2)δ` of the nonuniform target,
where `δ` is the actual rejection, even when the supplied acceptance
threshold is strictly lower than the achieved acceptance. -/
theorem TargetFeasible.modal_close (fit : TargetFeasible code model target threshold) (word : Word n) :
    QProb.LE (code.modalMass model word) (QProb.add (target.pmf word) (QProb.scale (n+2) (code.rejection model))) ∧
    QProb.LE (target.pmf word) (QProb.add (code.modalMass model word) (QProb.scale (n+2) (code.rejection model))) := by
  have estimate := model.conditioned_acceptedMode_event_bounds code.accept (fun _ => code.defaultWord)
    code.flip_rejected fit.supported (singletonEvent word)
  have same := fit.same (singletonEvent word)
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr same (QProb.equiv_refl _)) estimate.2,
    QProb.le_congr same (QProb.equiv_refl _) estimate.1⟩


/-- Surprisal against the prescribed rational target on a declared cell.
The value only matters on the accepted code grid. -/
def targetScore (target : Distro (Word n)) (word : Word n) : ExactLog :=
  referenceLogScore (target.pmf word)

/-- A finite upper bound for all the code's reference scores. Each
strictly positive cell has at least one of the target's tickets. -/
def targetScoreCap (target : Distro (Word n)) : ExactLog :=
  ExactLog.log (PositiveRatio.ofNat target.record.den target.record.den_pos)

theorem targetScore_value (target : Distro (Word n)) (word : Word n) (live : 0 < (target.pmf word).num) :
    targetScore target word = ExactLog.log (PositiveRatio.inv
      ⟨(target.pmf word).num,(target.pmf word).den,live,(target.pmf word).den_pos⟩) := by
  simp only [targetScore,referenceLogScore,dif_pos live,crossEntropyTerm,ExactLog.scaleRatio_one]

theorem targetScore_nonneg (target : Distro (Word n)) (word : Word n) (live : 0 < (target.pmf word).num) :
    ExactLog.LE ExactLog.zero (targetScore target word) := by
  rw [targetScore_value target word live]
  apply (ExactLog.log_le_log_iff _ _).mpr
  change 1*(target.pmf word).num ≤ (target.pmf word).den*1
  simpa only [QProb.LE,QProb.one,Nat.one_mul,Nat.mul_one] using target.record.probVal_le_one (singletonEvent word)

theorem targetScore_le_cap (target : Distro (Word n)) (word : Word n) (live : 0 < (target.pmf word).num) :
    ExactLog.LE (targetScore target word) (targetScoreCap target) := by
  rw [targetScore_value target word live]
  apply (ExactLog.log_le_log_iff _ _).mpr
  change target.record.den*1 ≤ target.record.den*(target.pmf word).num
  exact Nat.mul_le_mul_left _ live

theorem targetScore_antitone (target : Distro (Word n)) (first second : Word n)
    (firstLive : 0 < (target.pmf first).num) (secondLive : 0 < (target.pmf second).num)
    (ordered : QProb.LE (target.pmf first) (target.pmf second)) :
    ExactLog.LE (targetScore target second) (targetScore target first) := by
  rw [targetScore_value target first firstLive,targetScore_value target second secondLive]
  exact (ExactLog.log_le_log_iff _ _).mpr ((PositiveRatio.inv_le_inv_iff _ _).mpr ordered)

private def scoreSum (code : Code n) (weights : Word n → QProb) (score : Word n → ExactLog) : ExactLog :=
  ExactLog.listSum (code.grid.cells.map (fun word => ExactLog.scaleRatio (weights word) (score word)))

private theorem scoreSum_add (code : Code n) (left right : Word n → QProb) (score : Word n → ExactLog) :
    ExactLog.Equiv (scoreSum code (fun word => QProb.add (left word) (right word)) score)
      (ExactLog.add (scoreSum code left score) (scoreSum code right score)) :=
  ExactLog.equiv_trans (ExactLog.listSum_map_congr _ _ _ (fun word _ => ExactLog.scaleRatio_add_weight _ _ (score word)))
    (ExactLog.listSum_map_add _ _ _)

private theorem scoreSum_const (code : Code n) (weights : Word n → QProb) (score : ExactLog) (mass : QProb)
    (total : QProb.Equiv (QProb.listSum (code.grid.cells.map weights)) mass) :
    ExactLog.Equiv (scoreSum code weights (fun _ => score)) (ExactLog.scaleRatio mass score) := by
  have distribute := ExactLog.listSum_scaleRatio_weights (code.grid.cells.map weights) score
  rw [List.map_map] at distribute
  exact ExactLog.equiv_trans distribute (ExactLog.scaleRatio_weight_congr total score)

private theorem scoreSum_scale (code : Code n) (weights : Word n → QProb) (score : Word n → ExactLog) (factor : QProb) :
    ExactLog.Equiv (scoreSum code (fun word => QProb.mul factor (weights word)) score)
      (ExactLog.scaleRatio factor (scoreSum code weights score)) := by
  have scale := ExactLog.listSum_scaleRatio (code.grid.cells.map (fun word => ExactLog.scaleRatio (weights word) (score word))) factor
  rw [List.map_map] at scale
  exact ExactLog.equiv_trans (ExactLog.listSum_map_congr _ _ _ (fun word _ => by
    change ExactLog.Equiv (ExactLog.scaleRatio (QProb.mul factor (weights word)) (score word))
      (ExactLog.scaleRatio factor (ExactLog.scaleRatio (weights word) (score word)))
    rw [ExactLog.scaleRatio_mul]
    exact ExactLog.equiv_refl _)) scale

theorem targetCross_eq_scoreSum (law target : Distro (Word n))
    (lawSupport : law.AlmostSurely (fun w => w ∈ code.grid.cells))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) :
    ExactLog.Equiv (law.crossEntropy target code.grid lawSupport targetSupport positive)
      (scoreSum code law.pmf (targetScore target)) := by
  apply law.crossEntropy_eq_logExpectation target code.grid lawSupport targetSupport positive
  intro word member
  rw [targetScore_value target word (positive word member)]
  exact ExactLog.equiv_refl _

/-- Weight the exact directed-transfer balance by target surprisals.
On a rejection the reference score is at least the score at a heaviest
cell. Each transfer can reduce the score by at most the common upper
bound. All masses here are unconditional per proposal. -/
theorem TargetFeasible.cross_lower (fit : TargetFeasible code model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid)
    (heavy : Word n) (listed : heavy ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf heavy)) :
    let readout := model.seed.map (code.modal model)
    let accepted := model.proposal.probVal code.accept
    ExactLog.LE
      (ExactLog.add (ExactLog.scaleRatio accepted (target.entropy code.grid targetSupport))
        (ExactLog.scaleRatio (code.rejection model) (targetScore target heavy)))
      (ExactLog.add (readout.crossEntropy target code.grid (code.modalSupport model) targetSupport positive)
        (ExactLog.scaleRatio (code.transfer model) (targetScoreCap target))) := by
  let score := targetScore target
  let accepted := model.proposal.probVal code.accept
  let raw := model.seed.map (code.modal model)
  let modal := code.modalMass model
  let into := code.transferTo model
  let out := code.transferFrom model
  let lost := code.rejectionAt model
  let targetWeight := fun word => QProb.mul accepted (target.pmf word)
  have terms := ExactLog.listSum_map_congr code.grid.cells
    (fun word => ExactLog.scaleRatio (QProb.add (modal word) (into word)) (score word))
    (fun word => ExactLog.scaleRatio (QProb.add (QProb.add (targetWeight word) (lost word)) (out word)) (score word))
    (fun word inside => ExactLog.scaleRatio_weight_congr
      (QProb.equiv_trans (code.modal_balance_actual model word inside)
        (QProb.add_congr (QProb.add_congr (fit.accepted_pmf code model word inside) (QProb.equiv_refl _))
          (QProb.equiv_refl _))) (score word))
  have left := scoreSum_add code modal into score
  have right := ExactLog.equiv_trans (scoreSum_add code (fun w => QProb.add (targetWeight w) (lost w)) out score)
    (ExactLog.add_congr (scoreSum_add code targetWeight lost score) (ExactLog.equiv_refl _))
  have balance := ExactLog.equiv_trans (ExactLog.equiv_symm left) (ExactLog.equiv_trans terms right)
  have targetSum := ExactLog.equiv_trans (scoreSum_scale code target.pmf score accepted)
    (ExactLog.scaleRatio_value_congr accepted (ExactLog.equiv_trans
      (ExactLog.equiv_symm (targetCross_eq_scoreSum code target target targetSupport targetSupport positive))
      (target.crossEntropy_self code.grid targetSupport positive)))
  have outNonnegative : ExactLog.LE ExactLog.zero (scoreSum code out score) :=
    ExactLog.listSum_map_nonnegative _ _ (fun word inside => ExactLog.scaleRatio_nonnegative _
      (targetScore_nonneg target word (positive word inside)))
  have rejectSum := scoreSum_const code lost (score heavy) (code.rejection model) (code.rejectionAt_sum model)
  have lostBound : ExactLog.LE (ExactLog.scaleRatio (code.rejection model) (score heavy)) (scoreSum code lost score) :=
    (ExactLog.le_congr rejectSum (ExactLog.equiv_refl _)).mp (ExactLog.listSum_map_le _ _ _ (fun word inside =>
      ExactLog.scaleRatio_mono _ (targetScore_antitone target word heavy
        (positive word inside) (positive heavy listed) (maximal word inside))))
  have intoSum := scoreSum_const code into (targetScoreCap target) (code.transfer model) (code.transferTo_sum model)
  have intoBound : ExactLog.LE (scoreSum code into score) (ExactLog.scaleRatio (code.transfer model) (targetScoreCap target)) :=
    (ExactLog.le_congr (ExactLog.equiv_refl _) intoSum).mp (ExactLog.listSum_map_le _ _ _ (fun word inside =>
      ExactLog.scaleRatio_mono _ (targetScore_le_cap target word (positive word inside))))
  have source := targetCross_eq_scoreSum code raw target (code.modalSupport model) targetSupport positive
  have first := ExactLog.add_le_add (ExactLog.le_refl (scoreSum code targetWeight score)) lostBound
  have appended := ExactLog.le_trans first (ExactLog.le_add_of_nonneg_right _ _ outNonnegative)
  exact (ExactLog.le_congr (ExactLog.add_congr targetSum (ExactLog.equiv_refl _)) (ExactLog.equiv_refl _)).mp
    (ExactLog.le_trans appended (ExactLog.le_trans ((ExactLog.equiv_iff_le _ _).mp balance).2
      (ExactLog.add_le_add ((ExactLog.equiv_iff_le _ _).mp source).2 intoBound)))

/-- The expected target surprisal is at least the score at a heaviest
cell. As a result the linear entropy saving coefficient is nonnegative. -/
theorem targetScore_min_le_entropy (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (heavy : Word n) (listed : heavy ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf heavy)) :
    ExactLog.LE (targetScore target heavy) (target.entropy code.grid targetSupport) := by
  let score := targetScore target
  have bound := ExactLog.listSum_map_le code.grid.cells
    (fun word => ExactLog.scaleRatio (target.pmf word) (score heavy))
    (fun word => ExactLog.scaleRatio (target.pmf word) (score word))
    (fun word inside => ExactLog.scaleRatio_mono _ (targetScore_antitone target word heavy
      (positive word inside) (positive heavy listed) (maximal word inside)))
  have constant := target.logExpectation_constant code.grid targetSupport (score heavy)
  have weighted := ExactLog.equiv_trans
    (ExactLog.equiv_symm (targetCross_eq_scoreSum code target target targetSupport targetSupport positive))
    (target.crossEntropy_self code.grid targetSupport positive)
  exact (ExactLog.le_congr constant weighted).mp bound

/-- The entropy gain from the repaired ledger to the modal readout
is the exact KL residual plus the incoming score minus the outgoing
score, both evaluated at the positive ledger law. The balance uses
actual accepted masses and therefore applies to nonuniform targets.
Each accepted move contributes its destination surprisal less its
source surprisal. No estimate has yet been made on those scores. -/
theorem modal_entropy_gain_eq_KL_add_directed
    (positive : (code.rejectionLedger model).GridPositive code.grid) :
    let B := code.rejectionLedger model
    let P := model.seed.map (code.modal model)
    let bs := code.rejectionLedger_support model
    let ps := code.modalSupport model
    ExactLog.Equiv (ExactLog.sub (B.entropy code.grid bs) (P.entropy code.grid ps))
      (ExactLog.add (P.relativeEntropy B code.grid ps bs positive)
        (ExactLog.sub (scoreSum code (code.transferTo model) (targetScore B))
          (scoreSum code (code.transferFrom model) (targetScore B)))) := by
  intro B P bs ps
  let score := targetScore B
  let into := code.transferTo model
  let out := code.transferFrom model
  let b := scoreSum code B.pmf score
  let p := scoreSum code P.pmf score
  let x := scoreSum code into score
  let y := scoreSum code out score
  let h := P.entropy code.grid ps
  have pmfBalance (w : Word n) (inside : w ∈ code.grid.cells) :
      QProb.Equiv (QProb.add (P.pmf w) (into w)) (QProb.add (B.pmf w) (out w)) :=
    QProb.equiv_trans (code.modal_balance_actual model w inside)
      (QProb.add_congr (QProb.equiv_symm (code.rejectionLedger_pmf_actual model w inside)) (QProb.equiv_refl _))
  have rawBalance := ExactLog.listSum_map_congr code.grid.cells
    (fun w => ExactLog.scaleRatio (QProb.add (P.pmf w) (into w)) (score w))
    (fun w => ExactLog.scaleRatio (QProb.add (B.pmf w) (out w)) (score w))
    (fun w within => ExactLog.scaleRatio_weight_congr (pmfBalance w within) (score w))
  have balance : ExactLog.Equiv (ExactLog.add p x) (ExactLog.add b y) :=
    ExactLog.equiv_trans (ExactLog.equiv_symm (scoreSum_add code P.pmf into score))
      (ExactLog.equiv_trans rawBalance (scoreSum_add code B.pmf out score))
  have split : ExactLog.Equiv (ExactLog.sub (ExactLog.add p x) y) b :=
    ExactLog.sub_eq_of_add (ExactLog.equiv_trans balance (ExactLog.add_comm b y))
  have entropyB : ExactLog.Equiv (B.entropy code.grid bs) b :=
    ExactLog.equiv_trans (ExactLog.equiv_symm (B.crossEntropy_self code.grid bs positive))
      (targetCross_eq_scoreSum code B B bs bs positive)
  have kl : ExactLog.Equiv (P.relativeEntropy B code.grid ps bs positive) (ExactLog.sub p h) :=
    ExactLog.equiv_trans (P.relativeEntropy_cross_sub B code.grid ps bs positive)
      (ExactLog.add_congr (targetCross_eq_scoreSum code P B ps bs positive) (ExactLog.equiv_refl _))
  refine ExactLog.equiv_trans (ExactLog.add_congr
    (ExactLog.equiv_trans entropyB (ExactLog.equiv_symm split)) (ExactLog.equiv_refl _)) ?_
  refine ExactLog.equiv_trans ?_
    (ExactLog.add_congr (ExactLog.equiv_symm kl) (ExactLog.equiv_refl (ExactLog.sub x y)))
  change ExactLog.Equiv (ExactLog.add (ExactLog.add (ExactLog.add p x) (ExactLog.neg y)) (ExactLog.neg h))
    (ExactLog.add (ExactLog.add p (ExactLog.neg h)) (ExactLog.add x (ExactLog.neg y)))
  rw [ExactLog.add_assoc p x (ExactLog.neg y),
    ExactLog.add_assoc p (ExactLog.add x (ExactLog.neg y)) (ExactLog.neg h),
    ExactLog.add_assoc p (ExactLog.neg h) (ExactLog.add x (ExactLog.neg y))]
  exact ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
