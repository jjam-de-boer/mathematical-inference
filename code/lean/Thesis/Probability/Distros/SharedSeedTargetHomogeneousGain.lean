import Thesis.Probability.Distros.SharedSeedTargetWitnessGain
import Thesis.Probability.Distros.SharedSeedOddsPolynomial

/-!
# Extract the exact degree term from a rational witness

For a heaviest centre, all target log scores are nonnegative.
The one-flip reference at the same actual acceptance increases
these scores because its centre receives all rejection. Restrict
the witness gain to the destinations at distance d. Their common
odds power factors out, leaving the weighted objective on the
chosen rational direction.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance homogeneousWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem nonnegative (p : QProb) : LE zero (qreal p) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le p))

private theorem lnTwo_nonneg : LE zero lnTwo :=
  le_trans (nonnegative RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower

private theorem nats_mono {x y : ExactLog} (order : ExactLog.LE x y) : LE (nats x) (nats y) :=
  mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono order)

private theorem nats_nonneg {x : ExactLog} (positive : ExactLog.LE ExactLog.zero x) : LE zero (nats x) :=
  (le_congr (equiv_trans
    (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _))
    (equiv_refl _)).mp (nats_mono positive)

private theorem natsScale (p : QProb) (score : ExactLog) :
    Equiv (nats (ExactLog.scaleRatio p score)) (mul (qreal p) (nats score)) :=
  equiv_trans (mul_congr (ExactLog.interpret_scaleRatio _ _) (equiv_refl _))
    (equiv_trans (mul_congr (scaleRatio_mul _ _) (equiv_refl _)) (mul_assoc _ _ _))

private theorem natsSum (cells : List A) (score : A → ExactLog) :
    Equiv (nats (ExactLog.listSum (cells.map score))) (listSum (cells.map (fun x => nats (score x)))) := by
  unfold nats
  refine equiv_trans (mul_congr (ExactLog.interpret_listSum _) (equiv_refl _)) ?_
  simpa only [List.map_map,Function.comp_def] using listSum_mul ((cells.map score).map ExactLog.interpret) lnTwo

private theorem factor_left (xs : List A) (factor : ConstructiveReal) (term : A → ConstructiveReal) :
    Equiv (mul factor (listSum (xs.map term))) (listSum (xs.map (fun x => mul factor (term x)))) := by
  refine equiv_trans (mul_comm _ _) ?_
  refine equiv_trans (listSum_mul (xs.map term) factor) ?_
  simp only [List.map_map,Function.comp_def]
  exact listSum_map_congr xs _ _ (fun x _ => mul_comm (term x) factor)

private theorem sum_filter (cells : List A) (filter : A → Bool) (term : A → ConstructiveReal) :
    Equiv (listSum ((cells.filter filter).map term))
      (listSum (cells.map (fun x => if filter x then term x else zero))) := by
  induction cells with
  | nil => exact equiv_refl _
  | cons x rest ih =>
    cases keeps : filter x
    · simp only [List.filter_cons,keeps,Bool.false_eq_true,if_false,List.map_cons,listSum]
      exact equiv_trans ih (equiv_symm (zero_add _))
    · simp only [List.filter_cons,keeps,if_true,List.map_cons,listSum]
      exact add_congr (equiv_refl _) ih

set_option maxHeartbeats 1300000 in
/-- Keep the homogeneous part of the actual corrected witness.
This estimate uses any rational direction and any admissibly small
scale, without optimizing over a real simplex or assuming an
attaining rational direction. -/
theorem target_witness_homogeneous_gain {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center))
    (d : Nat) (degree : 0 < d) (weights : Weights n) (scale : QProb)
    (small : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one)
    (fits : code.TargetProductFits target center (Code.scaledOdds weights.prob scale) listed) (pivot : Fin n) :
    let odds := Code.scaledOdds weights.prob scale
    let W := code.targetProduct target center odds listed (positive center listed)
    let a := W.proposal.probVal code.accept
    let ref := code.nonuniformOneFlip center a
      (target_witness_accepts code target targetSupport positive center odds listed fits)
      (W.proposal.probVal_le_one code.accept) target targetSupport (positive center listed) listed pivot
    let gain := (targetFlipObjective code target positive center listed heaviest d).score weights
    let factor := QProb.mul (QProb.mul a (target.pmf center)) (oddsPower scale d)
    LE (mul (qreal factor) (nats gain)) (sub (nats ref.cost) (nats W.cost)) := by
  intro odds W a ref gain factor
  let score := fun w => ExactLog.scaleRatio (monomial weights (differences center w)) (flipScore target center w)
  let acceptDegree := fun w => decide (distance center w = d)
  let row := fun w => mul (qreal factor) (nats (score w))
  let mass := fun w => QProb.mul (QProb.mul a (target.pmf center)) (Code.oddsMonomial center odds w)
  let actual := fun w => if w = center then zero else mul (qreal (mass w)) (nats (flipScore ref.seed center w))
  have read : Equiv (nats gain) (listSum ((code.grid.cells.filter acceptDegree).map (fun w => nats (score w)))) := by
    have showScore : gain = ExactLog.listSum ((code.grid.cells.filter acceptDegree).map score) :=
      targetFlipObjective_score code target positive center listed heaviest d weights
    rw [showScore]
    exact natsSum _ _
  have factorized : Equiv (mul (qreal factor) (nats gain))
      (listSum (code.grid.cells.map (fun w => if acceptDegree w then row w else zero))) :=
    equiv_trans (mul_congr (equiv_refl (qreal factor)) read)
      (equiv_trans (factor_left _ (qreal factor) _) (sum_filter code.grid.cells acceptDegree row))
  have aLive := target_witness_accepts code target targetSupport positive center odds listed fits
  have aUnit := W.proposal.probVal_le_one code.accept
  have refBound (w : Word n) (inside : w ∈ code.grid.cells) (apart : w ≠ center) :
      LE (nats (flipScore target center w)) (nats (flipScore ref.seed center w)) :=
    nats_mono (one_flip_reference_score_ge_target code target targetSupport positive center listed a aLive aUnit pivot w inside apart)
  have readDegree (w : Word n) (active : distance center w = d) :
      Equiv (row w) (mul (qreal (mass w)) (nats (flipScore target center w))) := by
    refine equiv_trans (mul_congr (equiv_refl _) (natsScale _ _)) ?_
    refine equiv_trans (equiv_symm (mul_assoc _ _ _)) ?_
    refine mul_congr (equiv_trans (mulReal _ _) (eqReal ?_)) (equiv_refl _)
    have mode := oddsMonomial_scaled center w weights scale
    rw [active] at mode
    refine QProb.equiv_trans (QProb.mul_assoc _ _ _) ?_
    exact QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm mode)
  have each (w : Word n) (inside : w ∈ code.grid.cells) :
      LE (if acceptDegree w then row w else zero) (actual w) := by
    by_cases active : distance center w = d
    · have apart : w ≠ center := by
        intro same
        subst w
        have self := distance_self center
        omega
      change LE (if decide (distance center w = d) then row w else zero) _
      rw [if_pos (decide_eq_true active),show actual w = mul (qreal (mass w)) (nats (flipScore ref.seed center w)) by
        exact if_neg apart]
      exact (le_congr (equiv_symm (readDegree w active)) (equiv_refl _)).mp
        (mul_le_mul_nonnegative (nonnegative _) (refBound w inside apart))
    · change LE (if decide (distance center w = d) then row w else zero) _
      rw [if_neg (fun test => active (of_decide_eq_true test))]
      by_cases same : w = center
      · rw [show actual w = zero from if_pos same]
        exact le_refl _
      · rw [show actual w = mul (qreal (mass w)) (nats (flipScore ref.seed center w)) from if_neg same]
        have before : LE zero (nats (flipScore target center w)) :=
          nats_nonneg ((ExactLog.zero_le_sub_iff _ _).mpr
            (Code.targetScore_antitone target w center (positive w inside) (positive center listed) (heaviest w inside)))
        exact mul_nonnegative (nonnegative _) (le_trans before (refBound w inside same))
  have keep := listSum_map_mono code.grid.cells _ _ each
  have bound : LE (listSum (code.grid.cells.map actual)) (sub (nats ref.cost) (nats W.cost)) :=
    target_witness_entropy_gain code target targetSupport positive center odds listed fits small pivot
  exact le_trans ((le_congr (equiv_symm factorized) (equiv_refl _)).mp keep) bound

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
