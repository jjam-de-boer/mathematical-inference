import Thesis.Probability.Distros.SharedSeedThreeWordConcentration
import Thesis.Probability.Distros.SharedSeedTargetCenterPower
import Thesis.Probability.Distros.SharedSeedTargetChargeBounds
import Thesis.Probability.Distros.SharedSeedTargetCoarseScore
import Thesis.Probability.Distros.SharedSeedTargetFrontierReference
import Thesis.Probability.Distros.SharedSeedTargetKLPower
import Thesis.Probability.Distros.SharedSeedDistanceTwo

/-!
# Cubic concentration for the tied target

The first coarse bound already distinguishes the three kinds of
directed transfer. Heavy-to-heavy has a degree-two probability
and a score of order rejection. Heavy-to-light has degree at
least three. Light-to-heavy has a nonpositive score at the
actual ledger. Consequently a competitive candidate can spend
only cubic-order mass on discarded labels or light rejection,
and only quadratic-order mass on the smaller heavy fibre.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance cubicControlWordDecEq : DecidableEq (Word 5) :=
  assignmentDecidableEq 5 (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qNonneg (p : QProb) : LE zero (qreal p) := leReal (QProb.zero_le p)

private theorem lnSign : LE zero lnTwo :=
  le_trans (qNonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem sumScales (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r))) (qreal (QProb.scale (i+j) r)) := by
  have addEq : Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r)))
      (qreal (QProb.add (QProb.scale i r) (QProb.scale j r))) := by
    unfold qreal
    rw [QProb.toSignedRatio_add]
    exact ofSignedRatio_add _ _
  refine equiv_trans addEq (eqReal (QProb.equiv_trans (QProb.add_mk_same_den r.den r.den_pos _ _) ?_))
  simp only [QProb.Equiv,QProb.scale,Nat.add_mul]

theorem tie_heavy_listed (b : Bool) : heavyWord b ∈ code.grid.cells := by cases b <;> decide +kernel
theorem tie_light_listed : light ∈ code.grid.cells := by decide +kernel

theorem tie_cells (w : Word 5) (inside : w ∈ code.grid.cells) : w = first ∨ w = second ∨ w = light := by
  change w ∈ [first,second,light] at inside
  simpa only [List.mem_cons,List.mem_nil_iff,or_false] using inside

theorem tie_heavy_maximal (b : Bool) (w : Word 5) (inside : w ∈ code.grid.cells) :
    QProb.LE (target.pmf w) (target.pmf (heavyWord b)) := by
  rcases tie_cells w inside with rfl | rfl | rfl <;> cases b <;> decide +kernel

/-- Before rejection is allocated, both heavy cells have the same log score. -/
theorem tied_target_log_zero (x y : Word 5) (xIn : x ∈ code.grid.cells) (yIn : y ∈ code.grid.cells)
    (xHeavy : x ≠ light) (yHeavy : y ≠ light) : ExactLog.Equiv (flipScore target x y) ExactLog.zero := by
  rcases tie_cells x xIn with rfl | rfl | same
  · rcases tie_cells y yIn with rfl | rfl | same
    · decide +kernel
    · decide +kernel
    · exact False.elim (yHeavy same)
  · rcases tie_cells y yIn with rfl | rfl | same
    · decide +kernel
    · decide +kernel
    · exact False.elim (yHeavy same)
  · exact False.elim (xHeavy same)

/-- The light source has a nonpositive outgoing score to either heavy cell. -/
theorem tied_light_log_nonpositive {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (y : Word 5) (yIn : y ∈ code.grid.cells) (heavy : y ≠ light)
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    LE (nats (flipScore (code.rejectionLedger model) light y)) zero := by
  let B := code.rejectionLedger model
  have strict : QProb.LT (target.pmf light) (target.pmf y) := by
    rcases tie_cells y yIn with rfl | rfl | same
    · decide +kernel
    · decide +kernel
    · exact False.elim (heavy same)
  have lower := target_rejection_gap code model target fit y light yIn tie_light_listed strict near
  have lives := targetRejectionLedger_positive code model target fit positive
  have order := Code.targetScore_antitone B light y (lives light tie_light_listed) (lives y yIn)
    (QProb.le_trans (QProb.le_add_left _ _) lower)
  have sign : ExactLog.LE (flipScore B light y) ExactLog.zero := (ExactLog.sub_le_zero_iff _ _).mpr order
  have empty : Equiv (nats ExactLog.zero) zero :=
    equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _)
  exact (le_congr (equiv_refl _) empty).mp (mul_le_mul_nonnegative_right lnSign (ExactLog.interpret_mono sign))

/-- The order-three coarse estimate for every retained score,
before deciding which heavy fibre receives more rejection. -/
theorem tied_dominant_cubic_coarse {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target)) :
    LE (targetDominantScore code model) (qreal (QProb.scale (9*9600) (oddsPower (code.rejection model) 3))) := by
  let r := code.rejection model
  let cells := code.grid.cells
  let cap := QProb.scale 40 r
  let B := code.rejectionLedger model
  let gate := complement (model.seed.nondominant (code.modal model) model.grid)
  let charge := QProb.scale 9600 (oddsPower r 3)
  have H := targetGeometryRadius_checks code target r near
  have normPair : QProb.Equiv (QProb.mul r (oddsPower cap 1)) (QProb.scale 40 (oddsPower r 2)) := by
    simp only [cap,QProb.Equiv,QProb.mul,QProb.scale,QProb.one,oddsPower,Nat.mul_one]
    ac_rfl
  have normTriple : QProb.Equiv (QProb.mul r (oddsPower cap 2)) (QProb.scale 1600 (oddsPower r 3)) := by
    simp only [cap,QProb.Equiv,QProb.mul,QProb.scale,QProb.one,oddsPower,Nat.mul_one]
    change r.num*(40*r.num*(40*r.num))*_ = (40*40)*(r.num*(r.num*r.num))*_
    ac_rfl
  have raw := target_dominant_score_mono code model (fun _ _ => qreal charge) (fun _ _ => qNonneg charge)
    (fun x xIn y yIn apart => by
      let p := code.directedTransfer model gate x y
      let score := nats (flipScore B x y)
      by_cases sourceLight : x = light
      · subst x
        have nonpositive := tied_light_log_nonpositive model fit y yIn apart H.2.2.1
        exact le_trans ((le_congr (equiv_refl _) (mul_zero _)).mp
          (mul_le_mul_nonnegative (qNonneg p) nonpositive)) (qNonneg charge)
      · by_cases destLight : y = light
        · subst y
          have large : 3 ≤ distance x light := by
            rcases tie_cells x xIn with rfl | rfl | same
            · decide +kernel
            · decide +kernel
            · exact False.elim (sourceLight same)
          have through := target_transfer_le_fibre code model target fit positive outer near x light xIn yIn apart 2 large
          have pBound : QProb.LE p (QProb.scale 1600 (oddsPower r 3)) :=
            QProb.le_trans through (QProb.le_congr (QProb.equiv_refl _) normTriple
              (QProb.mul_le_mul (target_rejectionAt_le_total code model x xIn) (QProb.le_refl (oddsPower cap 2))))
          have capScore := target_nats_bit_cap 6 (target_rejection_log_cap code model target fit positive x light xIn yIn H.2.2.1)
          have line := transfer_score_le_product p _ score (qreal (QProb.ofNat 6)) pBound capScore (qNonneg _)
          have exactMass : QProb.Equiv (QProb.mul (QProb.scale 1600 (oddsPower r 3)) (QProb.ofNat 6)) charge := by
            simp only [charge,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_one]
            change (1600*(oddsPower r 3).num*6)*(oddsPower r 3).den =
              (1600*6)*(oddsPower r 3).num*(oddsPower r 3).den
            ac_rfl
          exact (le_congr (equiv_refl _) (equiv_trans (mulReal _ _) (eqReal exactMass))).mp line
        · have large := code_separated_two code x xIn y yIn apart.symm
          have through := target_transfer_le_fibre code model target fit positive outer near x y xIn yIn apart 1 large
          have pBound : QProb.LE p (QProb.scale 40 (oddsPower r 2)) :=
            QProb.le_trans through (QProb.le_congr (QProb.equiv_refl _) normPair
              (QProb.mul_le_mul (target_rejectionAt_le_total code model x xIn) (QProb.le_refl (oddsPower cap 1))))
          have equal := tied_target_log_zero x y xIn yIn sourceLight destLight
          have scoreZero : Equiv (nats (flipScore target x y)) zero :=
            equiv_trans (mul_congr (ExactLog.interpret_congr equal) (equiv_refl _))
              (equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _))
          have sBound := (le_congr (equiv_refl _) (equiv_trans (add_congr scoreZero (equiv_refl _)) (zero_add _))).mp
            (target_rejection_log_upper code model target fit positive x y xIn yIn H.2.2.1)
          have line := transfer_score_le_product p _ score (qreal (QProb.scale 20 r)) pBound sBound (qNonneg _)
          have exactMass : QProb.Equiv (QProb.mul (QProb.scale 40 (oddsPower r 2)) (QProb.scale 20 r))
              (QProb.scale 800 (oddsPower r 3)) := by
            simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.one,oddsPower,Nat.mul_one]
            change (40*(r.num*r.num)*(20*r.num))*_ = (40*20)*(r.num*(r.num*r.num))*_
            ac_rfl
          exact le_trans ((le_congr (equiv_refl _) (equiv_trans (mulReal _ _) (eqReal exactMass))).mp line)
            (leReal (QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ (by decide : 800 ≤ 9600)))))
  have nested := listSum_map_congr cells _ (fun _ => mul (qreal (QProb.ofNat 3)) (qreal charge))
    (fun _ _ => EntropyTaylor.listSum_const cells (qreal charge))
  have collect : Equiv (listSum (cells.map (fun _ => mul (qreal (QProb.ofNat 3)) (qreal charge))))
      (qreal (QProb.scale (9*9600) (oddsPower r 3))) := by
    refine equiv_trans (EntropyTaylor.listSum_const cells _) ?_
    change Equiv (mul (qreal (QProb.ofNat 3)) (mul (qreal (QProb.ofNat 3)) (qreal charge))) _
    refine equiv_trans (mul_congr (equiv_refl _) (mulReal _ _)) (equiv_trans (mulReal _ _) (eqReal ?_))
    simp only [charge,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul,Nat.mul_assoc]
    rw [← Nat.mul_assoc 3 3]
  exact (le_congr (equiv_refl _) (equiv_trans nested collect)).mp raw


/-- The order-three entropy allowance used to pay for the
nonleading rejection allocations. -/
def tiedChargeConstant : Nat := 9*9600+targetKLConstant code target 1

set_option maxHeartbeats 1300000 in
/-- In a competitive protocol, the largest heavy fibre carries
all but quadratic-order rejection. The lighter word receives
only cubic-order rejection, and discarded seed mass is also of
cubic order. The proof includes certain acceptance. -/
theorem tied_cubic_concentration {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (peak : QProb.LE (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model (heavyWord b)))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target)) (pivot : Fin 5)
    (competitive : ExactLog.LE model.cost
      (code.nonuniformOneFlip (heavyWord b) (model.proposal.probVal code.accept)
        fit.supported (model.proposal.probVal_le_one code.accept) target targetSupport
        (positive (heavyWord b) (tie_heavy_listed b)) (tie_heavy_listed b) pivot).cost) :
    let r := code.rejection model
    QProb.LE (code.outsideMass model) (QProb.scale (2*tiedChargeConstant) (oddsPower r 3)) ∧
      QProb.LE (code.rejectionAt model (otherHeavyWord b)) (QProb.scale tiedChargeConstant (oddsPower r 2)) ∧
      QProb.LE (code.rejectionAt model light) (QProb.scale (20*tiedChargeConstant) (oddsPower r 3)) := by
  intro r
  let a := model.proposal.probVal code.accept
  let aUnit := model.proposal.probVal_le_one code.accept
  let h := heavyWord b
  let A := code.outsideMass model
  let W := code.rejectionAt model (otherHeavyWord b)
  let L := code.rejectionAt model light
  let C := tiedChargeConstant
  let δ : QProb := ⟨1,20,by decide⟩
  let budget := QProb.scale C (oddsPower r 3)
  let penalty := add (mul (qreal r) (qreal W)) (mul (qreal δ) (qreal L))
  let ref := code.nonuniformOneFlip h a fit.supported aUnit target targetSupport
    (positive h (tie_heavy_listed b)) (tie_heavy_listed b) pivot
  have H := targetGeometryRadius_checks code target r near
  have entropy := target_competitive_of_reference code target targetSupport positive h (tie_heavy_listed b)
    (tie_heavy_maximal b) a fit.supported aUnit pivot model.cost competitive
  have outer : QProb.LE A (targetOutsideTolerance code target) :=
    fit.outside_le_of_entropy_continuity code model targetSupport entropy _ Nat.zero_lt_one H.2.1
  have charge := tied_rejection_charge model fit b peak H.2.2.1 pivot
  have compare := target_competitive_budget code model target fit targetSupport positive entropy near
    1 (code_separated_two code) ref.cost penalty charge
  have sign : LE zero (sub (nats ref.cost) (nats model.cost)) :=
    (zero_le_sub_iff _ _).mpr (mul_le_mul_nonnegative_right lnSign (ExactLog.interpret_mono competitive))
  have spent := competitive_charge_le_transfer (sub (nats ref.cost) (nats model.cost))
    (targetDominantScore code model) (targetKLAllowance code target 1 r) (qreal A) penalty sign compare
  have score := tied_dominant_cubic_coarse model fit outer near
  have KL := targetKLAllowance_bound code target 1 3 r (model.proposal.probVal_le_one (complement code.accept)) (by decide)
  have bound : LE (add (mul (qreal half) (qreal A)) penalty) (qreal budget) :=
    le_trans spent ((le_congr (equiv_refl _) (sumScales (9*9600) (targetKLConstant code target 1) (oddsPower r 3))).mp
      (add_le_add score KL))
  have wSign : LE zero (mul (qreal r) (qreal W)) := mul_nonnegative (qNonneg r) (qNonneg W)
  have lSign : LE zero (mul (qreal δ) (qreal L)) := mul_nonnegative (qNonneg δ) (qNonneg L)
  have pSign : LE zero penalty :=
    (le_congr (zero_add zero) (equiv_refl _)).mp (add_le_add wSign lSign)
  have parts := target_charge_parts (mul_nonnegative (qNonneg half) (qNonneg A)) pSign bound
  have rejectionParts := target_charge_parts wSign lSign parts.2
  have outside := target_inverse_charge 2 (by decide) A budget
    ((le_congr (mul_comm _ _) (equiv_refl _)).mp parts.1)
  have lightBound := target_inverse_charge 20 (by decide) L budget
    ((le_congr (mul_comm _ _) (equiv_refl _)).mp rejectionParts.2)
  have other : QProb.LE W (QProb.scale C (oddsPower r 2)) := by
    by_cases live : 0 < r.num
    · let p : PositiveRatio := ⟨r.num,r.den,live,r.den_pos⟩
      have normalize : QProb.Equiv budget (QProb.mul (QProb.scale C (oddsPower r 2)) p.toQProb) := by
        simp only [p,PositiveRatio.toQProb,budget,oddsPower,QProb.Equiv,QProb.mul,QProb.scale]
        ac_rfl
      exact target_cancel_charge p W (QProb.scale C (oddsPower r 2))
        ((le_congr (mul_comm _ _) (eqReal normalize)).mp rejectionParts.1)
    · have offIn : otherHeavyWord b ∈ code.grid.cells := tie_heavy_listed (!b)
      have allocated := target_rejectionAt_le_total code model (otherHeavyWord b) offIn
      have empty : r.num = 0 := by omega
      exact QProb.le_trans allocated (by
        change r.num*(oddsPower r 2).den ≤ (C*(oddsPower r 2).num)*r.den
        rw [empty,Nat.zero_mul]
        exact Nat.zero_le _)
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (by
      simp only [budget,C,QProb.Equiv,QProb.scale,Nat.mul_assoc]) outside,
    other, QProb.le_congr (QProb.equiv_refl _) (by
      simp only [budget,C,QProb.Equiv,QProb.scale,Nat.mul_assoc]) lightBound⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
