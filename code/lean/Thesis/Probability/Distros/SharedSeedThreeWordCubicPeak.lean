import Thesis.Probability.Distros.SharedSeedThreeWordCubicControl
import Thesis.Probability.Distros.SharedSeedThreeWordCubicLog
import Thesis.Probability.Distros.SharedSeedThreeWordCubicObjective
import Thesis.Probability.Distros.SharedSeedTargetLeadingCell

/-!
# The two leading transfers from the largest heavy fibre

For the tied destination, a quadratic physical transfer is
multiplied by a linear ledger log ratio. For the light
destination of the first word, a cubic physical transfer is
multiplied by the limiting log ratio ln(2). Both use the same
rational odds direction. The second word has no light transfer
before degree five, so its light term fits in the remainder.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance cubicPeakWordDecEq : DecidableEq (Word 5) :=
  assignmentDecidableEq 5 (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qNonneg (p : QProb) : LE zero (qreal p) := leReal (QProb.zero_le p)

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem sumScales (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r))) (qreal (QProb.scale (i+j) r)) :=
  equiv_trans (addReal _ _) (eqReal (QProb.equiv_trans (QProb.add_mk_same_den r.den r.den_pos _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.add_mul])))

private theorem scale_power (S : Nat) (r : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.scale S r) k) (QProb.scale (S^k) (oddsPower r k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl

private theorem rejection_power {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (x y : Word 5) (xIn : x ∈ code.grid.cells) (yIn : y ∈ code.grid.cells) (apart : y ≠ x)
    (k : Nat) (sep : k+1 ≤ distance x y) :
    QProb.LE (code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid)) x y)
      (QProb.scale (40^k) (oddsPower (code.rejection model) (k+1))) := by
  let r := code.rejection model
  have raw := target_transfer_le_fibre code model target fit positive outer near x y xIn yIn apart k sep
  have flatten : QProb.Equiv (QProb.mul r (oddsPower (QProb.scale 40 r) k)) (QProb.scale (40^k) (oddsPower r (k+1))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl r) (scale_power 40 r k)) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
    ac_rfl
  exact QProb.le_trans raw (QProb.le_congr (QProb.equiv_refl _) flatten
    (QProb.mul_le_mul (target_rejectionAt_le_total code model x xIn) (QProb.le_refl (oddsPower (QProb.scale 40 r) k))))

private def inverseHeavy : QProb := ⟨5,2,by decide⟩
private def inverseHeavySq : QProb := ⟨25,4,by decide⟩

private def peakPadding : Nat := 2*tiedChargeConstant
private def pairPowerError : Nat := targetCenterPowerConstant 5 5 peakPadding 0
private def lightPowerError : Nat := targetCenterPowerConstant 5 5 peakPadding 1

/-- Uniform integer allowances for the pair and light cells at
the selected source. The large light allowance also covers the
higher-distance move from the second centre. -/
def tiedPairError : Nat := 3*pairPowerError+200
def tiedLightError : Nat := lightPowerError+32000+384000

/-- The selected source's two off-diagonal scores have the exact
candidate cubic contributions, with explicit quartic error. -/
theorem tied_peak_scores {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (peak : QProb.LE (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model (heavyWord b)))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (linear : QProb.LE (code.outsideMass model) (QProb.scale peakPadding (code.rejection model))) :
    let r := code.rejection model
    let B := code.rejectionLedger model
    let p := code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid))
    ∃ w : Weights 5,
      LE (mul (qreal (p (heavyWord b) (otherHeavyWord b))) (nats (flipScore B (heavyWord b) (otherHeavyWord b))))
        (add (mul (qreal (oddsPower r 3)) (mul (qreal inverseHeavySq) (qreal (doubleTerm w))))
          (qreal (QProb.scale tiedPairError (oddsPower r 4)))) ∧
      LE (mul (qreal (p (heavyWord b) light)) (nats (flipScore B (heavyWord b) light)))
        (add (if b then mul (qreal (oddsPower r 3)) (mul (qreal inverseHeavySq) (mul lnTwo (qreal (tripleTerm w))))
          else zero) (qreal (QProb.scale tiedLightError (oddsPower r 4)))) := by
  intro r B p
  let h := heavyWord b
  let v := otherHeavyWord b
  let hIn := tie_heavy_listed b
  let vIn : v ∈ code.grid.cells := tie_heavy_listed (!b)
  let H := targetGeometryRadius_checks code target r near
  let R := oddsPower r 4
  let q : PositiveRatio := ⟨(target.pmf h).num,(target.pmf h).den,positive h hIn,(target.pmf h).den_pos⟩
  have apart : v ≠ h := by cases b <;> decide +kernel
  have lightApart : light ≠ h := by cases b <;> decide +kernel
  have pairDegree : distance h v = 2 := by cases b <;> decide +kernel
  have pairDiff : differences h v = [0,1] := by cases b <;> decide +kernel
  have inv : QProb.Equiv q.inv.toQProb inverseHeavy := by cases b <;> decide +kernel
  have invSq : QProb.Equiv (oddsPower q.inv.toQProb 2) inverseHeavySq := by cases b <;> decide +kernel
  obtain ⟨w,controls⟩ := target_center_transfer_power code model target fit positive outer near h hIn peakPadding linear pairDirection
  refine ⟨w, ?_, ?_⟩
  · let mon := monomial w (differences h v)
    let L := QProb.mul (QProb.mul inverseHeavy (oddsPower r 2)) mon
    let E := QProb.scale pairPowerError (oddsPower r 3)
    let W := QProb.scale 40 (oddsPower r 2)
    let s := QProb.mul inverseHeavy r
    let e := QProb.scale 5 (oddsPower r 2)
    have raw := controls 0 v vIn apart pairDegree
    have read : QProb.Equiv (oddsPower q.inv.toQProb 1) inverseHeavy :=
      QProb.equiv_trans (QProb.mul_one _) inv
    have moved := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_congr
      (QProb.add_congr (QProb.mul_congr read (QProb.equiv_refl _)) (QProb.equiv_refl E)) (QProb.equiv_refl mon)) raw
    have close : QProb.LE (p h v) (QProb.add L E) :=
      QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) moved)
        (QProb.add_le_add (QProb.le_refl L) (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
          (QProb.mul_le_mul (QProb.le_refl E) (monomial_bounded _ _))))
    have upper : QProb.LE (p h v) W := rejection_power model fit outer near h v hIn vIn apart 1 (Nat.le_of_eq pairDegree.symm)
    have logUpper := tied_peak_log_upper model fit b peak H.2.2.1
    have approx : QProb.LE s (QProb.scale 3 r) :=
      QProb.le_congr (QProb.equiv_refl _) (by simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul])
        (QProb.mul_le_mul (show QProb.LE inverseHeavy (QProb.ofNat 3) by decide +kernel) (QProb.le_refl r))
    have score := leading_transfer_score (qreal (p h v)) (qreal L) (qreal E) (qreal W)
      (nats (flipScore B h v)) (qreal s) (qreal e) (qreal (QProb.scale 3 r))
      (qNonneg _) (qNonneg _) (qNonneg _) (qNonneg _)
      ((le_congr (equiv_refl _) (equiv_symm (addReal L E))).mp (leReal close)) (leReal upper) logUpper (leReal approx)
    have extra₁ : Equiv (mul (qreal E) (qreal (QProb.scale 3 r))) (qreal (QProb.scale (3*pairPowerError) R)) := by
      refine equiv_trans (mulReal _ _) (eqReal ?_)
      simp only [E,R,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
      ac_rfl
    have extra₂ : Equiv (mul (qreal W) (qreal e)) (qreal (QProb.scale 200 R)) := by
      refine equiv_trans (mulReal _ _) (eqReal ?_)
      simp only [W,e,R,QProb.Equiv,QProb.mul,QProb.scale,oddsPower,QProb.one,Nat.mul_one]
      change (40*(r.num*r.num)*(5*(r.num*r.num)))*_ = (40*5)*(r.num*(r.num*(r.num*r.num)))*_
      ac_rfl
    have monEq : QProb.Equiv mon (doubleTerm w) := by
      unfold mon
      rw [pairDiff]
      exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _)) (QProb.equiv_refl _)
    have rearrange : Equiv (mul (qreal L) (qreal s))
        (mul (qreal (oddsPower r 3)) (mul (qreal inverseHeavySq) (qreal (doubleTerm w)))) := by
      refine equiv_trans (mulReal L s) (equiv_trans (eqReal ?_) (equiv_symm (equiv_trans
        (mul_congr (equiv_refl _) (mulReal inverseHeavySq (doubleTerm w))) (mulReal _ _))))
      refine QProb.equiv_trans (QProb.mul_congr (QProb.mul_congr (QProb.equiv_refl _) monEq) (QProb.equiv_refl _)) ?_
      simp only [s,inverseHeavy,inverseHeavySq,QProb.Equiv,QProb.mul,oddsPower,QProb.one,Nat.mul_one]
      rw [show (25 : Nat) = 5*5 from rfl, show (4 : Nat) = 2*2 from rfl]
      ac_rfl
    exact (le_congr (equiv_refl _) (add_congr rearrange (equiv_trans (add_congr extra₁ extra₂)
      (sumScales (3*pairPowerError) 200 R)))).mp score
  · cases b with
    | false =>
      have degree : 4 ≤ distance (heavyWord false) light := by decide +kernel
      have mass := rejection_power model fit outer near (heavyWord false) light hIn tie_light_listed lightApart 3 degree
      have logCap := target_nats_bit_cap 6 (target_rejection_log_cap code model target fit positive
        (heavyWord false) light hIn tie_light_listed H.2.2.1)
      have bound := transfer_score_le_product (p (heavyWord false) light) _ _ _ mass logCap
        (qNonneg (QProb.ofNat 6))
      have total : Equiv (mul (qreal (QProb.scale (40^3) R)) (qreal (QProb.ofNat 6)))
          (qreal (QProb.scale 384000 R)) := by
        refine equiv_trans (mulReal _ _) (eqReal ?_)
        simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_one]
        rw [show (384000 : Nat) = 40^3*6 from rfl]
        ac_rfl
      have allowance : LE (qreal (QProb.scale 384000 R)) (qreal (QProb.scale tiedLightError R)) :=
        leReal (QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
      exact (le_congr (equiv_refl _) (equiv_symm (zero_add _))).mp
        (le_trans ((le_congr (equiv_refl _) total).mp bound) allowance)
    | true =>
      let mon := monomial w (differences (heavyWord true) light)
      let L := QProb.mul (QProb.mul inverseHeavySq (oddsPower r 3)) mon
      let E := QProb.scale lightPowerError R
      let W := QProb.scale 1600 (oddsPower r 3)
      let e := QProb.scale 20 r
      have degree : distance (heavyWord true) light = 3 := by decide +kernel
      have raw := controls 1 light tie_light_listed lightApart degree
      have moved := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_congr
        (QProb.add_congr (QProb.mul_congr invSq (QProb.equiv_refl _)) (QProb.equiv_refl E)) (QProb.equiv_refl mon)) raw
      have close : QProb.LE (p (heavyWord true) light) (QProb.add L E) :=
        QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) moved)
          (QProb.add_le_add (QProb.le_refl L) (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
            (QProb.mul_le_mul (QProb.le_refl E) (monomial_bounded _ _))))
      have upper : QProb.LE (p (heavyWord true) light) W :=
        rejection_power model fit outer near (heavyWord true) light hIn tie_light_listed lightApart 2 (Nat.le_of_eq degree.symm)
      have logEq : ExactLog.Equiv (flipScore target (heavyWord true) light)
          (ExactLog.ofSignedRatio SignedRatio.one) := by decide +kernel
      have referenceLn : Equiv (nats (flipScore target (heavyWord true) light)) lnTwo :=
        equiv_trans (mul_congr (ExactLog.interpret_congr logEq) (equiv_refl _))
          (equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.one) (equiv_refl _)) (one_mul _))
      have logRaw := target_rejection_log_upper code model target fit positive (heavyWord true) light hIn tie_light_listed H.2.2.1
      have logUpper := (le_congr (equiv_refl _) (add_congr referenceLn (equiv_refl (qreal e)))).mp logRaw
      have lnSign := le_trans (qNonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
      have lnUnit := (le_congr (one_mul _) coefficient_mul_lnTwo).mp
        (mul_le_mul_nonnegative_right lnSign RationalLogSecant.one_le_limit)
      have score := leading_transfer_score (qreal (p (heavyWord true) light)) (qreal L) (qreal E) (qreal W)
        (nats (flipScore B (heavyWord true) light)) lnTwo (qreal e) one
        (qNonneg _) lnSign (qNonneg _) (qNonneg _)
        ((le_congr (equiv_refl _) (equiv_symm (addReal L E))).mp (leReal close)) (leReal upper) logUpper lnUnit
      have monEq : QProb.Equiv mon (tripleTerm w) := by
        have diffs : differences (heavyWord true) light = [2,3,4] := by decide +kernel
        unfold mon
        rw [diffs]
        refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
          (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _))) ?_
        simp only [Weights.prob,tripleTerm,QProb.Equiv,QProb.mul]
        ac_rfl
      have extra : Equiv (mul (qreal W) (qreal e)) (qreal (QProb.scale 32000 R)) := by
        refine equiv_trans (mulReal _ _) (eqReal ?_)
        simp only [W,e,R,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
        change (1600*(oddsPower r 3).num*(20*r.num))*_ = (1600*20)*(r.num*(oddsPower r 3).num)*_
        ac_rfl
      have main : Equiv (mul (qreal L) lnTwo)
          (mul (qreal (oddsPower r 3)) (mul (qreal inverseHeavySq) (mul lnTwo (qreal (tripleTerm w))))) := by
        let r3 := qreal (oddsPower r 3)
        let K := qreal inverseHeavySq
        let V := qreal (tripleTerm w)
        have read : Equiv (qreal L) (mul (mul K r3) V) :=
          equiv_symm (equiv_trans (mul_congr (mulReal _ _) (eqReal (QProb.equiv_symm monEq))) (mulReal _ _))
        refine equiv_trans (mul_congr read (equiv_refl _)) ?_
        refine equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (mul_comm K r3) (mul_comm V lnTwo)) ?_)
        exact mul_assoc _ _ _
      have finish := (le_congr (equiv_refl _) (add_congr main (equiv_trans (add_congr (mul_one _) extra)
        (sumScales lightPowerError 32000 R)))).mp score
      exact le_trans finish (add_le_add (le_refl _) (leReal (QProb.le_of_same_den rfl
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))))

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
