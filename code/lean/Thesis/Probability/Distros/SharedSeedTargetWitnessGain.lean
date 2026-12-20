import Thesis.Probability.Distros.SharedSeedTargetEntropy
import Thesis.Probability.Distros.SharedSeedTargetProduct

/-!
# Entropy gain of the corrected product at its actual rate

The one-flip reference with the same acceptance allocates all
rejection to the selected seed. The corrected product instead uses
that seed to supply some of the outputs at other accepted words.
Each such output reduces the required deterministic seed mass at
its destination by exactly its unconditional probability.

At the one-flip reference law, the entropy gain from this movement
is the sum of those probabilities times the log mass ratios, plus a
nonnegative KL residual. For tied target cells, the ratio at this
reference is still affected by the rejection assigned to its
selected centre.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance targetWitnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (odds : Fin n → QProb)
    (listed : center ∈ code.grid.cells) (fits : code.TargetProductFits target center odds listed)

private def qreal (x : QProb) : ConstructiveReal := ofSignedRatio x.toSignedRatio

private def nats (x : ExactLog) : ConstructiveReal := mul x.interpret lnTwo

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_nonneg (p : QProb) : LE zero (qreal p) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le p))

private theorem lnTwo_nonneg : LE zero lnTwo :=
  le_trans (qreal_nonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower

private theorem nats_nonneg {a : ExactLog} (positive : ExactLog.LE ExactLog.zero a) : LE zero (nats a) :=
  (le_congr (equiv_trans
    (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _))
    (equiv_refl _)).mp (mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono positive))

include targetSupport fits in
/-- The actual acceptance stays positive even without a lower bound
on any coordinate odds. This follows from the exactly retained
centre mass of the corrected product. -/
theorem target_witness_accepts :
    (code.targetProduct target center odds listed (positive center listed)).proposal.EventPositive code.accept :=
  (code.targetProduct_feasible target center odds listed (positive center listed) targetSupport fits
    (code.targetProduct_center_positive center odds listed)).supported

private theorem reference_positive (a : QProb) (live : 0 < a.num) (unit : QProb.LE a QProb.one) (pivot : Fin n) :
    (code.nonuniformOneFlip center a live unit target targetSupport (positive center listed) listed pivot).seed.GridPositive
      code.grid := by
  intro w inside
  refine (QProb.equiv_num_pos_iff (code.nonuniformOneFlip_seed_pmf center a live unit target targetSupport
    (positive center listed) listed pivot w)).mpr ?_
  let deposit := if w = center then otherMass a else QProb.zero
  exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos live (positive w inside)) deposit.den_pos) _

/-- All off-centre contributions give a certified entropy gain
above the exact one-flip reference at the same actual acceptance.
The weights are actual unconditional cell masses of the biased
component, expressed as centre mass times an odds monomial. -/
theorem target_witness_entropy_gain (small : ∀ i, QProb.LT (odds i) QProb.one) (pivot : Fin n) :
    let W := code.targetProduct target center odds listed (positive center listed)
    let a := W.proposal.probVal code.accept
    let ref := code.nonuniformOneFlip center a
      (target_witness_accepts code target targetSupport positive center odds listed fits)
      (W.proposal.probVal_le_one code.accept) target targetSupport (positive center listed) listed pivot
    LE (listSum (code.grid.cells.map (fun w => if w = center then zero else
      mul (qreal (QProb.mul (QProb.mul a (target.pmf center)) (Code.oddsMonomial center odds w)))
        (nats (flipScore ref.seed center w)))))
      (sub (nats ref.cost) (nats W.cost)) := by
  intro W a ref
  let contribution := code.targetProductContribution target center odds listed (positive center listed)
  have ws : W.seed.AlmostSurely (fun w => w ∈ code.grid.cells) := W.support
  have rs : ref.seed.AlmostSurely (fun w => w ∈ code.grid.cells) := ref.support
  have allPositive : ref.seed.GridPositive code.grid := reference_positive code target targetSupport positive
    center listed a (target_witness_accepts code target targetSupport positive center odds listed fits)
    (W.proposal.probVal_le_one code.accept) pivot
  have ledger (w : Word n) (inside : w ∈ code.grid.cells) (apart : w ≠ center) :
      QProb.Equiv (ref.seed.pmf w) (QProb.add (W.seed.pmf w) (contribution w)) := by
    have profile := code.nonuniformOneFlip_seed_pmf center a
      (target_witness_accepts code target targetSupport positive center odds listed fits)
      (W.proposal.probVal_le_one code.accept) target targetSupport (positive center listed) listed pivot w
    rw [if_neg apart] at profile
    exact QProb.equiv_trans profile (QProb.equiv_trans (QProb.add_zero _) (QProb.equiv_symm
      (code.targetProduct_seed_add_contribution target center odds listed (positive center listed)
        targetSupport fits w inside apart)))
  have gap := entropy_concentration_identity code.grid W.seed ref.seed ws rs allPositive center contribution ledger
  have kl := nats_nonneg (W.seed.relativeEntropy_nonnegative ref.seed code.grid ws rs allPositive)
  have sumMatch := listSum_map_congr code.grid.cells
    (fun w => if w = center then zero else mul (qreal (contribution w)) (nats (flipScore ref.seed center w)))
    (fun w => if w = center then zero else
      mul (qreal (QProb.mul (QProb.mul a (target.pmf center)) (Code.oddsMonomial center odds w)))
        (nats (flipScore ref.seed center w)))
    (fun w _ => by
      by_cases same : w = center
      · simp only [if_pos same]
        exact equiv_refl _
      · simp only [if_neg same]
        exact mul_congr (qreal_equiv (code.targetProduct_contribution_monomial target center odds listed
          (positive center listed) targetSupport fits small w)) (equiv_refl _))
  exact (le_congr (equiv_trans (zero_add _) sumMatch) (equiv_symm gap)).mp
    (add_le_add kl (le_refl _))

/-- The selected word receives all rejection in the one-flip
reference. For every other word this can only increase the centre
to destination ratio compared with the accepted target itself. -/
theorem one_flip_reference_score_ge_target (a : QProb) (live : 0 < a.num)
    (unit : QProb.LE a QProb.one) (pivot : Fin n) (w : Word n) (inside : w ∈ code.grid.cells)
    (apart : w ≠ center) :
    let ref := code.nonuniformOneFlip center a live unit target targetSupport (positive center listed) listed pivot
    ExactLog.LE (flipScore target center w) (flipScore ref.seed center w) := by
  intro ref
  let baseC := QProb.mul a (target.pmf center)
  let baseW := QProb.mul a (target.pmf w)
  have centerMass := code.nonuniformOneFlip_seed_pmf center a live unit target targetSupport
    (positive center listed) listed pivot center
  have otherMassEq := code.nonuniformOneFlip_seed_pmf center a live unit target targetSupport
    (positive center listed) listed pivot w
  rw [if_pos rfl] at centerMass
  rw [if_neg apart] at otherMassEq
  have factor : QProb.Equiv (QProb.mul (target.pmf center) baseW) (QProb.mul baseC (target.pmf w)) := by
    change ((target.pmf center).num*(a.num*(target.pmf w).num))*((a.den*(target.pmf center).den)*(target.pmf w).den)
      = ((a.num*(target.pmf center).num)*(target.pmf w).num)*((target.pmf center).den*(a.den*(target.pmf w).den))
    ac_rfl
  have cross : QProb.LE (QProb.mul (target.pmf center) (ref.seed.pmf w))
      (QProb.mul (ref.seed.pmf center) (target.pmf w)) :=
    QProb.le_congr (QProb.equiv_symm (QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_trans otherMassEq (QProb.add_zero _))) factor))
      (QProb.mul_congr (QProb.equiv_symm centerMass) (QProb.equiv_refl _))
      (QProb.mul_le_mul (QProb.le_add_left _ _) (QProb.le_refl _))
  have refLive := reference_positive code target targetSupport positive center listed a live unit pivot
  have expected := flipScore_log_ratio target center w (positive center listed) (positive w inside)
  have actual := flipScore_log_ratio ref.seed center w (refLive center listed) (refLive w inside)
  refine (ExactLog.le_congr (ExactLog.equiv_symm expected) (ExactLog.equiv_symm actual)).mp ?_
  apply (ExactLog.log_le_log_iff _ _).mpr
  simpa only [PositiveRatio.LE,PositiveRatio.mul,PositiveRatio.inv,PositiveRatio.toQProb,
    QProb.LE,QProb.mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cross

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
