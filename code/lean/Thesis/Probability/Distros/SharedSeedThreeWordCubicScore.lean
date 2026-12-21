import Thesis.Probability.Distros.SharedSeedThreeWordCubicPeak
import Thesis.Probability.ConstructiveRealSupportFace

/-!
# Summing the retained tied score

The smaller heavy fibre's rejection is already of quadratic
order. Its heavy destination costs one extra factor from the
log ratio, and its light destination costs one extra flip.
The light fibre has no positive outgoing score. Only the two
cells from the selected fibre enter the cubic objective.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance cubicScoreWordDecEq : DecidableEq (Word 5) :=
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

private theorem scale_mono (r : QProb) {a b : Nat} (ordered : a ≤ b) :
    LE (qreal (QProb.scale a r)) (qreal (QProb.scale b r)) :=
  leReal (QProb.le_of_same_den rfl (Nat.mul_le_mul_right r.num ordered))

private theorem tied_other_score {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (otherBound : QProb.LE (code.rejectionAt model (otherHeavyWord b))
      (QProb.scale tiedChargeConstant (oddsPower (code.rejection model) 2)))
    (y : Word 5) (yIn : y ∈ code.grid.cells) (apart : y ≠ otherHeavyWord b) :
    let p := code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid))
    let r := code.rejection model
    LE (mul (qreal (p (otherHeavyWord b) y)) (nats (flipScore (code.rejectionLedger model) (otherHeavyWord b) y)))
      (qreal (QProb.scale (9600*tiedChargeConstant) (oddsPower r 4))) := by
  intro p r
  let v := otherHeavyWord b
  let vIn : v ∈ code.grid.cells := tie_heavy_listed (!b)
  let B := code.rejectionLedger model
  let C := tiedChargeConstant
  let s := QProb.scale 40 r
  let R := oddsPower r 4
  let H := targetGeometryRadius_checks code target r near
  have heavy : v ≠ light := by cases b <;> decide +kernel
  by_cases lightDest : y = light
  · subst y
    have far : 3 ≤ distance v light := by cases b <;> decide +kernel
    have raw := target_transfer_le_fibre code model target fit positive outer near v light vIn yIn apart 2 far
    have shaped : QProb.Equiv (QProb.mul (QProb.scale C (oddsPower r 2)) (oddsPower s 2)) (QProb.scale (1600*C) R) := by
      simp only [s,R,QProb.Equiv,QProb.mul,QProb.scale,oddsPower,QProb.one,Nat.mul_one]
      rw [show (1600 : Nat) = 40*40 from rfl]
      ac_rfl
    have mass := QProb.le_trans raw (QProb.le_congr (QProb.equiv_refl _) shaped
      (QProb.mul_le_mul otherBound (QProb.le_refl (oddsPower s 2))))
    have cap := target_nats_bit_cap 6 (target_rejection_log_cap code model target fit positive v light vIn yIn H.2.2.1)
    have rawScore := transfer_score_le_product (p v light) _ _ _ mass cap (qNonneg (QProb.ofNat 6))
    have scoreEq : Equiv (mul (qreal (QProb.scale (1600*C) R)) (qreal (QProb.ofNat 6)))
        (qreal (QProb.scale (9600*C) R)) := by
      refine equiv_trans (mulReal _ _) (eqReal ?_)
      simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_one]
      rw [show (9600 : Nat) = 1600*6 from rfl]
      ac_rfl
    exact (le_congr (equiv_refl _) scoreEq).mp rawScore
  · have far := code_separated_two code v vIn y yIn apart.symm
    have raw := target_transfer_le_fibre code model target fit positive outer near v y vIn yIn apart 1 far
    have shaped : QProb.Equiv (QProb.mul (QProb.scale C (oddsPower r 2)) (oddsPower s 1))
        (QProb.scale (40*C) (oddsPower r 3)) := by
      simp only [s,QProb.Equiv,QProb.mul,QProb.scale,oddsPower,QProb.one,Nat.mul_one]
      ac_rfl
    have mass := QProb.le_trans raw (QProb.le_congr (QProb.equiv_refl _) shaped
      (QProb.mul_le_mul otherBound (QProb.le_refl (oddsPower s 1))))
    have scoreEq := tied_target_log_zero v y vIn yIn heavy lightDest
    have zeroTarget : Equiv (nats (flipScore target v y)) zero :=
      equiv_trans (mul_congr (ExactLog.interpret_congr scoreEq) (equiv_refl _))
        (equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _))
    let e := QProb.scale 20 r
    have logCap : LE (nats (flipScore B v y)) (qreal e) :=
      (le_congr (equiv_refl _) (equiv_trans (add_congr zeroTarget (equiv_refl (qreal e))) (zero_add _))).mp
        (target_rejection_log_upper code model target fit positive v y vIn yIn H.2.2.1)
    have rawScore := transfer_score_le_product (p v y) _ _ _ mass logCap (qNonneg e)
    have scoreEq : Equiv (mul (qreal (QProb.scale (40*C) (oddsPower r 3))) (qreal e))
        (qreal (QProb.scale (800*C) R)) := by
      refine equiv_trans (mulReal _ _) (eqReal ?_)
      simp only [R,e,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
      rw [show (800 : Nat) = 40*20 from rfl]
      ac_rfl
    have larger : 800*C ≤ 9600*C := Nat.mul_le_mul_right C (by decide)
    exact le_trans ((le_congr (equiv_refl _) scoreEq).mp rawScore) (scale_mono R larger)

/-- Common quartic allowance per ordered cell. -/
def tiedCellError : Nat := tiedPairError+tiedLightError+9600*tiedChargeConstant

private theorem main_matrix (b : Bool) (pair third : ConstructiveReal) :
    let h := heavyWord b
    let v := otherHeavyWord b
    let cells := code.grid.cells
    let main := fun x y => if x = h then (if y = v then pair else if y = light then third else zero) else zero
    Equiv (listSum (cells.map fun x => listSum (cells.map (main x)))) (add pair third) := by
  intro h v cells main
  let keep := fun x => decide (x = h)
  let reach := fun y => decide (y = v ∨ y = light)
  have fine : cells.filter keep = [h] := by cases b <;> decide +kernel
  have destinations : cells.filter reach = [v,light] := by cases b <;> decide +kernel
  have mainRows := listSum_filter_zero cells keep (fun x => listSum (cells.map (main x))) (fun x _ dropped => by
    have missing : x ≠ h := fun eq => by
      change decide (x = h) = false at dropped
      rw [decide_eq_true eq] at dropped
      cases dropped
    refine equiv_trans (listSum_map_congr cells (main x) (fun _ => zero) (fun y _ => ?_))
      (equiv_trans (EntropyTaylor.listSum_const cells zero) (mul_zero _))
    rw [show main x y = zero from if_neg missing]
    exact equiv_refl _)
  have mainCols := listSum_filter_zero cells reach (main h) (fun y _ dropped => by
    have missing : ¬(y = v ∨ y = light) := fun eq => by
      change decide (y = v ∨ y = light) = false at dropped
      rw [decide_eq_true eq] at dropped
      cases dropped
    have out : main h y = zero := by
      unfold main
      rw [if_pos rfl,if_neg (fun same => missing (Or.inl same)),if_neg (fun same => missing (Or.inr same))]
    rw [out]
    exact equiv_refl _)
  have readRows : Equiv (listSum ((cells.filter keep).map fun x => listSum (cells.map (main x))))
      (listSum (cells.map (main h))) := by
    rw [fine]
    exact add_zero _
  have readCols : Equiv (listSum ((cells.filter reach).map (main h))) (add pair third) := by
    rw [destinations]
    have onPair : main h v = pair := by
      unfold main
      rw [if_pos rfl,if_pos rfl]
    have onThird : main h light = third := by
      have off : light ≠ v := by cases b <;> decide +kernel
      unfold main
      rw [if_pos rfl,if_neg off,if_pos rfl]
    change Equiv (add (main h v) (add (main h light) zero)) _
    rw [onPair,onThird]
    exact add_congr (equiv_refl _) (add_zero _)
  exact equiv_trans (equiv_symm mainRows) (equiv_trans readRows (equiv_trans (equiv_symm mainCols) readCols))

set_option maxHeartbeats 1600000 in
/-- The selected cubic objective bounds the full retained score
with a quartic remainder, even when both heavy fibres reject
and the seed law has extra labels. -/
theorem tied_dominant_cubic_upper {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (peak : QProb.LE (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model (heavyWord b)))
    (near : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (linear : QProb.LE (code.outsideMass model) (QProb.scale (2*tiedChargeConstant) (code.rejection model)))
    (otherBound : QProb.LE (code.rejectionAt model (otherHeavyWord b))
      (QProb.scale tiedChargeConstant (oddsPower (code.rejection model) 2))) :
    let r := code.rejection model
    LE (targetDominantScore code model)
      (add (mul (qreal (oddsPower r 3)) (qreal ⟨25,16,by decide⟩))
        (qreal (QProb.scale (9*tiedCellError) (oddsPower r 4)))) := by
  intro r
  let h := heavyWord b
  let v := otherHeavyWord b
  let B := code.rejectionLedger model
  let cells := code.grid.cells
  let R := oddsPower r 4
  let p := code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid))
  obtain ⟨w, double, triple⟩ := tied_peak_scores model fit b peak near outer linear
  let cube := qreal (oddsPower r 3)
  let K := qreal ⟨25,4,by decide⟩
  let pair := mul cube (mul K (qreal (doubleTerm w)))
  let third := if b then mul cube (mul K (mul lnTwo (qreal (tripleTerm w)))) else zero
  let error := qreal (QProb.scale tiedCellError R)
  let main := fun x y => if x = h then (if y = v then pair else if y = light then third else zero) else zero
  have raw := target_dominant_score_mono code model (fun x y => add (main x y) error) (fun x _ => by
    have noDiagonal : main x x = zero := by
      by_cases source : x = h
      · subst x
        have noPair : h ≠ v := by cases b <;> decide +kernel
        have noThird : h ≠ light := by cases b <;> decide +kernel
        unfold main
        rw [if_pos rfl,if_neg noPair,if_neg noThird]
      · exact if_neg source
    change LE zero (add (main x x) error)
    rw [noDiagonal]
    exact (le_congr (equiv_refl _) (equiv_symm (zero_add _))).mp (qNonneg _)) (fun x xIn y yIn apart => by
    change LE (mul (qreal (p x y)) (nats (flipScore B x y))) (add (main x y) error)
    by_cases source : x = h
    · subst x
      by_cases pairDest : y = v
      · subst y
        unfold main
        rw [if_pos rfl,if_pos rfl]
        have c : tiedPairError ≤ tiedCellError := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        exact le_trans double (add_le_add (le_refl pair) (scale_mono R c))
      · have lightDest : y = light := by
          rcases tie_cells y yIn with firstCase | secondCase | thirdCase
          · cases b
            · exact False.elim (pairDest firstCase)
            · exact False.elim (apart firstCase)
          · cases b
            · exact False.elim (apart secondCase)
            · exact False.elim (pairDest secondCase)
          · exact thirdCase
        subst y
        unfold main
        rw [if_pos rfl,if_neg pairDest,if_pos rfl]
        have c : tiedLightError ≤ tiedCellError := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        exact le_trans triple (add_le_add (le_refl third) (scale_mono R c))
    · have plain : main x y = zero := if_neg source
      rw [plain]
      apply (le_congr (equiv_refl _) (equiv_symm (zero_add _))).mp
      have more := (targetGeometryRadius_checks code target r near).2.2.1
      by_cases lightSource : x = light
      · subst x
        exact le_trans ((le_congr (equiv_refl _) (mul_zero _)).mp
          (mul_le_mul_nonnegative (qNonneg (p light y)) (tied_light_log_nonpositive model fit y yIn apart more))) (qNonneg _)
      · have other : x = v := by
          rcases tie_cells x xIn with firstCase | secondCase | thirdCase
          · cases b
            · exact firstCase
            · exact False.elim (source firstCase)
          · cases b
            · exact False.elim (source secondCase)
            · exact secondCase
          · exact False.elim (lightSource thirdCase)
        subst x
        exact le_trans (tied_other_score model fit b outer near otherBound y yIn apart)
          (scale_mono R (show 9600*tiedChargeConstant ≤ tiedCellError from Nat.le_add_left _ _)))
  let rowError := mul (qreal (QProb.ofNat 3)) error
  have spread : Equiv (listSum (cells.map (fun x => listSum (cells.map (fun y => add (main x y) error)))))
      (add (add pair third) (qreal (QProb.scale (9*tiedCellError) R))) := by
    refine equiv_trans (listSum_map_congr cells _ (fun x => add (listSum (cells.map (main x))) rowError)
      (fun x _ => equiv_trans (listSum_map_add cells (main x) (fun _ => error))
        (add_congr (equiv_refl _) (EntropyTaylor.listSum_const cells error)))) ?_
    refine equiv_trans (listSum_map_add cells _ _) (add_congr (main_matrix b pair third) ?_)
    refine equiv_trans (EntropyTaylor.listSum_const cells rowError) ?_
    change Equiv (mul (qreal (QProb.ofNat 3)) (mul (qreal (QProb.ofNat 3)) error)) _
    refine equiv_trans (mul_congr (equiv_refl _) (mulReal _ _)) (equiv_trans (mulReal _ _) (eqReal ?_))
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul,Nat.mul_assoc]
    rw [← Nat.mul_assoc 3 3]
  have lead : LE (add pair third) (mul cube (qreal ⟨25,16,by decide⟩)) := by
    have bounds := cubic_objective_upper w
    have cubeSign := qNonneg (oddsPower r 3)
    cases b
    · exact le_trans (add_zero pair).1 (mul_le_mul_nonnegative cubeSign bounds.2)
    · have factor : Equiv (add pair third) (mul cube (firstObjective w)) :=
        equiv_trans (equiv_symm (mul_add _ _ _)) (mul_congr (equiv_refl _) (equiv_symm (mul_add _ _ _)))
      exact (le_congr (equiv_symm factor) (equiv_refl _)).mp (mul_le_mul_nonnegative cubeSign bounds.1)
  exact le_trans ((le_congr (equiv_refl _) spread).mp raw) (add_le_add lead (le_refl _))

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
