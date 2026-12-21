import Thesis.Probability.Distros.SharedSeedThreeWordCubicScore
import Thesis.Probability.Distros.SharedSeedThreeWordPairWitness

/-!
# Sharp cubic frontier of the three-word tie

The universal converse chooses the larger of the two heavy
rejection fibres. Both give the same one-flip reference cost,
so the choice leaves the stated baseline unchanged. Combining
the constrained entropy budget with the cubic objective bounds
the actual gain, and monotonicity carries it to the promise.
The rational pair witness attains the promised rejection exactly.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance cubicFrontierWordDecEq : DecidableEq (Word 5) :=
  assignmentDecidableEq 5 (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qNonneg (p : QProb) : LE zero (qreal p) := leReal (QProb.zero_le p)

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

private theorem sumScales (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r))) (qreal (QProb.scale (i+j) r)) :=
  equiv_trans (addReal _ _) (eqReal (QProb.equiv_trans (QProb.add_mk_same_den r.den r.den_pos _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.add_mul])))

private theorem power_mono {a b : QProb} (ordered : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul ordered ih

private def coefficient : QProb := ⟨25,16,by decide⟩

private theorem readCubic (r : QProb) :
    Equiv (mul (qreal (oddsPower r 3)) (qreal coefficient)) (qreal (pairCubic r)) := by
  refine equiv_trans (mulReal _ _) (eqReal ?_)
  simp only [coefficient,pairCubic,oddsPower,QProb.one,QProb.Equiv,QProb.mul,Nat.mul_one,Nat.pow_succ]
  ac_rfl

/-- The same explicit quartic allowance serves both directions. -/
def tiedFrontierConstant : Nat := 9*tiedCellError+targetKLConstant code target 1+3

private def extendRadius (r : QProb) : PositiveRatio :=
  ⟨1,r.den+16,by decide,Nat.add_pos_right _ (by decide)⟩

private theorem extendRadius_parts (r : QProb) (one : r.num = 1) :
    QProb.LE (extendRadius r).toQProb r ∧ QProb.LE (extendRadius r).toQProb ⟨1,16,by decide⟩ := by
  constructor
  · change 1*r.den ≤ r.num*(r.den+16)
    rw [one]
    exact Nat.mul_le_mul_left 1 (Nat.le_add_right _ _)
  · change 1*16 ≤ 1*(r.den+16)
    exact Nat.mul_le_mul_left 1 (Nat.le_add_left _ _)

/-- A positive rational radius within the converse's common
radius and the exact-rate pair witness's range. -/
def tiedFrontierRadius : PositiveRatio := extendRadius (targetGeometryRadius code target)

private theorem radius_parts :
    QProb.LE tiedFrontierRadius.toQProb (targetGeometryRadius code target) ∧
      QProb.LE tiedFrontierRadius.toQProb ⟨1,16,by decide⟩ :=
  extendRadius_parts (targetGeometryRadius code target) rfl

set_option maxHeartbeats 1300000 in
/-- At physical rejection, the upper bound applies regardless
of which of the two heavy fibres receives most rejection. -/
theorem tied_cubic_converse_actual {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (peak : QProb.LE (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model (heavyWord b)))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target)) (pivot : Fin 5) :
    let a := model.proposal.probVal code.accept
    let r := code.rejection model
    let ref := code.nonuniformOneFlip (heavyWord b) a fit.supported (model.proposal.probVal_le_one code.accept)
      target targetSupport (positive (heavyWord b) (tie_heavy_listed b)) (tie_heavy_listed b) pivot
    LE (sub (nats ref.cost) (nats model.cost))
      (add (qreal (pairCubic r)) (qreal (QProb.scale tiedFrontierConstant (oddsPower r 4)))) := by
  intro a r ref
  let h := heavyWord b
  let aUnit := model.proposal.probVal_le_one code.accept
  let A := code.outsideMass model
  let O := code.rejectionAt model (otherHeavyWord b)
  let L := code.rejectionAt model light
  let δ := (targetConcentrationRadius target).toQProb
  let penalty := add (mul (qreal r) (qreal O)) (mul (qreal δ) (qreal L))
  let R := oddsPower r 4
  let C₁ := 9*tiedCellError
  let C₂ := targetKLConstant code target 1
  rcases ExactLog.le_total model.cost ref.cost with competitive | high
  · have H := targetGeometryRadius_checks code target r near
    have entropy := target_competitive_of_reference code target targetSupport positive h (tie_heavy_listed b)
      (tie_heavy_maximal b) a fit.supported aUnit pivot model.cost competitive
    have outer : QProb.LE A (targetOutsideTolerance code target) :=
      fit.outside_le_of_entropy_continuity code model targetSupport entropy _ Nat.zero_lt_one H.2.1
    have split := tied_cubic_concentration model fit b peak near pivot competitive
    have unit : QProb.LE r QProb.one := model.proposal.probVal_le_one (complement code.accept)
    have linear : QProb.LE A (QProb.scale (2*tiedChargeConstant) r) :=
      QProb.le_trans split.1 (QProb.le_congr (QProb.equiv_refl _) (QProb.scale_congr _ (QProb.mul_one _))
        (QProb.scale_le_scale (2*tiedChargeConstant) (target_power_antitone unit (show 1 ≤ 3 by decide))))
    have score := tied_dominant_cubic_upper model fit b peak near outer linear split.2.1
    have KL := targetKLAllowance_bound code target 1 4 r unit (by decide)
    have charge := tied_rejection_charge model fit b peak H.2.2.1 pivot
    have budget := target_competitive_budget code model target fit targetSupport positive entropy near
      1 (code_separated_two code) ref.cost penalty charge
    have sign : LE zero (add (mul (qreal half) (qreal A)) penalty) := by
      have anyAdd {x y : ConstructiveReal} (first : LE zero x) (second : LE zero y) : LE zero (add x y) :=
        (le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add first second)
      exact anyAdd (mul_nonnegative (qNonneg half) (qNonneg A))
        (anyAdd (mul_nonnegative (qNonneg r) (qNonneg O)) (mul_nonnegative (qNonneg δ) (qNonneg L)))
    let top := add (targetDominantScore code model) (targetKLAllowance code target 1 r)
    have negZero : Equiv (neg zero) zero := equiv_trans (equiv_symm (zero_add (neg zero))) (add_neg zero)
    have drop : LE (sub top (add (mul (qreal half) (qreal A)) penalty)) top :=
      (le_congr (equiv_refl _) (add_zero _)).mp
        (add_le_add (le_refl top) ((le_congr (equiv_refl _) negZero).mp ((neg_le_neg_iff _ _).mpr sign)))
    have group := equiv_trans (add_assoc (mul (qreal (oddsPower r 3)) (qreal coefficient))
      (qreal (QProb.scale C₁ R)) (qreal (QProb.scale C₂ R)))
      (add_congr (readCubic r) (sumScales C₁ C₂ R))
    have topBound := (le_congr (equiv_refl _) group).mp (add_le_add score KL)
    have extra : LE (qreal (QProb.scale (C₁+C₂) R)) (qreal (QProb.scale tiedFrontierConstant R)) :=
      leReal (QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    exact le_trans budget (le_trans drop (le_trans topBound (add_le_add (le_refl _) extra)))
  · exact le_trans (target_gain_nonpositive_of_reference_le ref.cost model.cost high)
      ((le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add (qNonneg _) (qNonneg _)))

set_option maxHeartbeats 1400000 in
/-- Matching cubic bounds around the exact common reference.
The witness meets the promised rejection with equality. The
converse covers every finite rational seed law meeting the
promise, including certain acceptance or arbitrary rejection
splits among the three fibres. -/
theorem tied_cubic_frontier (budget : QProb) (strict : budget.num < budget.den) (pivot : Fin 5)
    (near : QProb.LE budget tiedFrontierRadius.toQProb) :
    let a := otherMass budget
    let ref := code.nonuniformOneFlip first a (Nat.sub_pos_of_lt strict) (otherMass_bounded budget)
      target targetSupport (positive first (tie_heavy_listed true)) (tie_heavy_listed true) pivot
    let err := qreal (QProb.scale tiedFrontierConstant (oddsPower budget 4))
    (∃ W : Protocol (Word 5) 5, code.TargetFeasible W target a ∧ QProb.Equiv (code.rejection W) budget ∧
      LE (qreal (pairCubic budget)) (add (sub (nats ref.cost) (nats W.cost)) err)) ∧
    (∀ (Z : Type u) [DecidableEq Z] (W : Protocol Z 5), code.TargetFeasible W target a →
      LE (sub (nats ref.cost) (nats W.cost)) (add (qreal (pairCubic budget)) err)) := by
  intro a ref err
  have within : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_of_lt strict
  obtain ⟨trial, trialFit, exactReject, lower⟩ := exact_pair_cubic_witness budget
    (QProb.le_trans near radius_parts.2) strict pivot
  have power : QProb.Equiv (pairWitnessError budget) (QProb.scale 3 (oddsPower budget 4)) := by
    simp only [pairWitnessError,oddsPower,QProb.one,QProb.Equiv,QProb.scale,QProb.mul,Nat.pow_succ,Nat.mul_one]
    ac_rfl
  have allowed : LE (qreal (pairWitnessError budget)) err :=
    leReal (QProb.le_congr (QProb.equiv_symm power) (QProb.equiv_refl _)
      (QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))))
  refine ⟨⟨trial,trialFit,exactReject,le_trans lower (add_le_add (le_refl _) allowed)⟩,?_⟩
  intro Z _ W fit
  let r := code.rejection W
  have rejected := fit.rejection_bound code W (otherMass_bounded budget)
  have above : QProb.LE r budget := by
    change QProb.LE r (otherMass (otherMass budget)) at rejected
    rw [otherMass_involutive budget within] at rejected
    exact rejected
  have actualRadius := QProb.le_trans above (QProb.le_trans near radius_parts.1)
  have leading : LE (qreal (pairCubic r)) (qreal (pairCubic budget)) :=
    (le_congr (readCubic r) (readCubic budget)).mp
      (mul_le_mul_nonnegative_right (qNonneg coefficient) (leReal (power_mono above 3)))
  have remainder : LE (qreal (QProb.scale tiedFrontierConstant (oddsPower r 4))) err :=
    leReal (QProb.scale_le_scale tiedFrontierConstant (power_mono above 4))
  obtain ⟨b, peak⟩ : ∃ b : Bool, QProb.LE (code.rejectionAt W (otherHeavyWord b)) (code.rejectionAt W (heavyWord b)) := by
    rcases Nat.le_total ((code.rejectionAt W second).num*(code.rejectionAt W first).den)
      ((code.rejectionAt W first).num*(code.rejectionAt W second).den) with first | second
    · exact ⟨true,first⟩
    · exact ⟨false,second⟩
  let centre := heavyWord b
  let chosen := code.nonuniformOneFlip centre a (Nat.sub_pos_of_lt strict) (otherMass_bounded budget)
    target targetSupport (positive centre (tie_heavy_listed b)) (tie_heavy_listed b) pivot
  have raw := tied_cubic_converse_actual W fit b peak actualRadius pivot
  have carry := carry_target_reference code W target targetSupport positive centre (tie_heavy_listed b)
    (tie_heavy_maximal b) a (Nat.sub_pos_of_lt strict) (otherMass_bounded budget) fit pivot
    (add (qreal (pairCubic budget)) err) (le_trans raw (add_le_add leading remainder))
  have same : ExactLog.Equiv ref.cost chosen.cost := by
    cases b
    · exact one_flip_baselines_equal a (Nat.sub_pos_of_lt strict) (otherMass_bounded budget) pivot
    · exact ExactLog.equiv_refl _
  have costs := mul_congr (ExactLog.interpret_congr same) (equiv_refl lnTwo)
  exact (le_congr (add_congr (equiv_symm costs) (equiv_refl _)) (equiv_refl _)).mp carry

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
