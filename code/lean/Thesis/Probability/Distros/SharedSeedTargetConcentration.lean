import Thesis.Probability.Distros.SharedSeedTargetEntropy
import Thesis.Probability.Distros.SharedSeedNonuniformLedger

/-!
# Quantitative rejection concentration at a unique heaviest word

A positive target cell differs strictly from a heavier cell by at
least one original target ticket. For small rejection, that gap
survives in the actual ledger: even assigning all rejection to the
lighter cell cannot close it. The entropy identity then charges a
positive log margin per unit of rejection assigned away from the
unique heaviest word. No assumption on seed size or seed masses is
used for this charge.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance targetConcentrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat}
    (code : Code n) (model : Protocol Z n) (target : Distro (Word n))

/-- The nonuniform ledger contains the actual accepted mass, plus the
actual rejection allocated to each listed word. -/
theorem targetRejectionLedger_pmf {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (w : Word n) (listed : w ∈ code.grid.cells) :
    QProb.Equiv ((code.rejectionLedger model).pmf w)
      (QProb.add (QProb.mul (model.proposal.probVal code.accept) (target.pmf w)) (code.rejectionAt model w)) :=
  QProb.equiv_trans (code.rejectionLedger_pmf_actual model w listed)
    (QProb.add_congr (fit.accepted_pmf code model w listed) (QProb.equiv_refl _))

/-- Conditioning can be removed with positive acceptance, even when
some rejection fibres themselves are empty. -/
theorem targetRejectionLedger_positive {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) :
    (code.rejectionLedger model).GridPositive code.grid := by
  intro w listed
  refine (QProb.equiv_num_pos_iff (targetRejectionLedger_pmf code model target fit w listed)).mpr ?_
  exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos fit.supported (positive w listed)) (code.rejectionAt model w).den_pos) _

/-- A quarter of one original target ticket. -/
def targetConcentrationRadius : PositiveRatio :=
  ⟨1,4*target.record.den,by decide,Nat.mul_pos (by decide) target.record.den_pos⟩

private theorem target_acceptance_half
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    QProb.LE SharedSeedAcceptance.half (model.proposal.probVal code.accept) := by
  let R := model.proposal
  let a := R.probVal code.accept
  let d := code.rejection model
  have two : 2 ≤ 4*target.record.den := Nat.le_trans (by decide)
    (Nat.le_mul_of_pos_right _ target.record.den_pos)
  have rejected : d.num*2 ≤ R.den := Nat.le_trans (Nat.mul_le_mul_left _ two)
    (by simpa only [QProb.LE,targetConcentrationRadius,PositiveRatio.toQProb,Nat.one_mul] using near)
  have total := (eventMass_add_complement R.atoms code.accept).trans R.total_mass
  change a.num+d.num = R.den at total
  change 1*R.den ≤ a.num*2
  omega

/-- Distinct target masses are separated by an integer ticket. At the
actual ledger the heaviest cell still exceeds every other cell by the
displayed positive rational amount, including at zero rejection. -/
theorem target_rejection_gap {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (center w : Word n) (centerIn : center ∈ code.grid.cells) (inside : w ∈ code.grid.cells)
    (heavier : QProb.LT (target.pmf w) (target.pmf center))
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    QProb.LE (QProb.add ((code.rejectionLedger model).pmf w) (targetConcentrationRadius target).toQProb)
      ((code.rejectionLedger model).pmf center) := by
  let R := model.proposal
  let a := R.probVal code.accept
  let step := (targetConcentrationRadius target).toQProb
  let D := target.record.den
  let ticket : QProb := ⟨1,D,target.record.den_pos⟩
  let v := target.pmf w
  let h := target.pmf center
  let r := code.rejectionAt model w
  let s := code.rejectionAt model center
  have oneTicket : QProb.LE (QProb.add v ticket) h := by
    refine QProb.le_congr (QProb.equiv_symm (QProb.add_mk_same_den D target.record.den_pos v.num 1))
      (QProb.equiv_refl h) ?_
    change (v.num+1)*D ≤ h.num*D
    have order : v.num < h.num := by
      change v.num*D < h.num*D at heavier
      by_cases order : v.num < h.num
      · exact order
      · exact False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_right D (Nat.le_of_not_gt order)) heavier)
    exact Nat.mul_le_mul_right D order
  have rejectionBelow : QProb.LE r (code.rejection model) :=
    QProb.le_congr (QProb.equiv_refl _) (model.tagged_output (complement code.accept))
      (model.tagged.probVal_mono _ _ (fun _ found => (Bool.and_eq_true_iff.mp found).2))
  have gapInKept : QProb.LE (QProb.add step step) (QProb.mul a ticket) := by
    have split : QProb.Equiv (QProb.add step step) (QProb.mul SharedSeedAcceptance.half ticket) := by
      refine QProb.equiv_trans (QProb.add_mk_same_den (4*D) step.den_pos 1 1) ?_
      change 2*(2*D) = 1*(4*D)
      simp only [← Nat.mul_assoc,Nat.one_mul]
    exact QProb.le_congr (QProb.equiv_symm split) (QProb.equiv_refl _)
      (QProb.mul_le_mul (target_acceptance_half code model target near) (QProb.le_refl _))
  have regrouped : QProb.LE (QProb.add (QProb.add (QProb.mul a v) r) step)
      (QProb.add (QProb.mul a v) (QProb.add step step)) :=
    QProb.le_congr (QProb.equiv_symm (QProb.add_assoc _ _ _)) (QProb.equiv_refl _)
      (QProb.add_le_add (QProb.le_refl _) (QProb.add_le_add (QProb.le_trans rejectionBelow near) (QProb.le_refl _)))
  have within : QProb.LE (QProb.add (QProb.mul a v) (QProb.add step step)) (QProb.mul a h) :=
    QProb.le_trans (QProb.add_le_add (QProb.le_refl _) gapInKept)
      (QProb.le_congr (QProb.mul_add_distrib _ _ _) (QProb.equiv_refl _)
        (QProb.mul_le_mul (QProb.le_refl _) oneTicket))
  have climb := QProb.le_trans regrouped (QProb.le_trans within (QProb.le_add_left (QProb.mul a h) s))
  exact QProb.le_congr
    (QProb.add_congr (QProb.equiv_symm (targetRejectionLedger_pmf code model target fit w inside)) (QProb.equiv_refl _))
    (QProb.equiv_symm (targetRejectionLedger_pmf code model target fit center centerIn)) climb

/-- Log margin for the entropy charge. The ratio is one plus the
guaranteed difference in ledger mass, using that no cell exceeds one. -/
def targetRejectionMargin : ExactLog :=
  let step := targetConcentrationRadius target
  ExactLog.log ⟨step.den+1,step.den,Nat.zero_lt_succ _,step.den_pos⟩

theorem target_rejection_log_margin {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (center w : Word n)
    (centerIn : center ∈ code.grid.cells) (inside : w ∈ code.grid.cells)
    (heavier : QProb.LT (target.pmf w) (target.pmf center))
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    ExactLog.LE (targetRejectionMargin target) (flipScore (code.rejectionLedger model) center w) := by
  let B := code.rejectionLedger model
  let step := targetConcentrationRadius target
  let v := B.pmf w
  let h := B.pmf center
  let margin : PositiveRatio := ⟨step.den+1,step.den,Nat.zero_lt_succ _,step.den_pos⟩
  have live := targetRejectionLedger_positive code model target fit positive
  have hv := live w inside
  have hh := live center centerIn
  let high : PositiveRatio := ⟨h.num,h.den,hh,h.den_pos⟩
  let low : PositiveRatio := ⟨v.num,v.den,hv,v.den_pos⟩
  have ratio := flipScore_log_ratio B center w hh hv
  refine (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.equiv_symm ratio)).mp ?_
  apply (ExactLog.log_le_log_iff margin (high.mul low.inv)).mpr
  have unit := B.record.probVal_le_one (singletonEvent w)
  have stepLaw : QProb.Equiv (QProb.add QProb.one step.toQProb) margin.toQProb := by
    simp only [QProb.Equiv,QProb.add,QProb.one,PositiveRatio.toQProb,margin,
      targetConcentrationRadius,step,Nat.one_mul,Nat.mul_one]
  have first : QProb.LE (QProb.mul v margin.toQProb) h := by
    apply QProb.le_trans ?_ (target_rejection_gap code model target fit center w centerIn inside heavier near)
    refine QProb.le_congr (QProb.equiv_trans
      (QProb.equiv_symm (QProb.mul_add_distrib _ _ _)) (QProb.mul_congr (QProb.equiv_refl _) stepLaw))
      (QProb.equiv_refl _) ?_
    exact QProb.add_le_add
      (QProb.le_congr (QProb.equiv_symm (QProb.mul_one _)) (QProb.equiv_refl _) (QProb.le_refl _))
      (QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _)
        (QProb.mul_le_mul unit (QProb.le_refl _)))
  change (step.den+1)*(h.den*v.num) ≤ (h.num*v.den)*step.den
  change (v.num*(step.den+1))*h.den ≤ h.num*(v.den*step.den) at first
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using first

/-- The nonuniform one-flip reference at the candidate's actual
acceptance charges all rejection to the heaviest word. Compared to
that reference, every unit of rejection away from it costs at least
the declared positive log margin in the repaired ledger. -/
theorem target_rejection_charge {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, w ≠ center → QProb.LT (target.pmf w) (target.pmf center)) (pivot : Fin n)
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    let a := model.proposal.probVal code.accept
    let ref := code.nonuniformOneFlip center a fit.supported (model.proposal.probVal_le_one code.accept)
      target targetSupport (positive center listed) listed pivot
    let B := code.rejectionLedger model
    let price := mul (targetRejectionMargin target).interpret lnTwo
    LE (listSum (code.grid.cells.map (fun w => if w = center then zero else
      mul (ofSignedRatio (code.rejectionAt model w).toSignedRatio) price)))
      (sub (mul (B.entropy code.grid (code.rejectionLedger_support model)).interpret lnTwo)
        (mul ref.cost.interpret lnTwo)) := by
  intro a ref B price
  have refSupport : ref.seed.AlmostSurely (fun w => w ∈ code.grid.cells) := ref.support
  have pu := model.proposal.probVal_le_one code.accept
  apply entropy_concentration_charge code.grid ref.seed B refSupport (code.rejectionLedger_support model)
    (targetRejectionLedger_positive code model target fit positive) center (code.rejectionAt model) price
  · intro w inside apart
    have profile := code.nonuniformOneFlip_seed_pmf center a fit.supported pu target targetSupport
      (positive center listed) listed pivot w
    rw [if_neg apart] at profile
    exact QProb.equiv_trans (targetRejectionLedger_pmf code model target fit w inside)
      (QProb.add_congr (QProb.equiv_symm (QProb.equiv_trans profile (QProb.add_zero _))) (QProb.equiv_refl _))
  · intro w inside apart
    have margin := target_rejection_log_margin code model target fit positive center w listed inside
      (heaviest w inside apart) near
    have nonneg : LE zero lnTwo := le_trans
      ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
        RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower
    exact mul_le_mul_nonnegative_right nonneg (ExactLog.interpret_mono margin)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
