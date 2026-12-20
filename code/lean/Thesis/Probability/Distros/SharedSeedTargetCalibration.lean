import Thesis.Probability.Distros.SharedSeedDistanceCalibration
import Thesis.Probability.Distros.SharedSeedTargetProduct

/-!
# Calibrate a rational product with an exact nonuniform accepted law

For a fixed direction, increasing the overall odds increases the
rejected ticket mass. Search a finite rational mesh for a point just
below the promised rejection budget. The target correction can be
performed at every mesh point in the search interval. It is an exact
reweighting of the seeds, so the mesh tolerance affects only the rate,
never the law of the accepted word.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance targetCalibrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Within the denominator-based radius, the corrected product
attains the exact target at rejection no greater than the promise
and no more than the given positive rational tolerance below it.
The tolerance does not enter the radius. The rate-zero case permits
the all-deterministic proposal. -/
theorem exists_calibrated_target_product {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (separated : SeparatedAt code 2) (center : Word n) (listed : center ∈ code.grid.cells)
    (centerLive : 0 < (target.pmf center).num) (weights : Weights n) (budget tolerance : QProb)
    (toleranceLive : 0 < tolerance.num)
    (near : QProb.LE budget ⟨1,4*target.record.den*target.record.den,
      Nat.mul_pos (Nat.mul_pos (by decide) target.record.den_pos) target.record.den_pos⟩) :
    ∃ parameter, QProb.LE parameter ⟨1,2*target.record.den,Nat.mul_pos (by decide) target.record.den_pos⟩ ∧
      let odds := Code.scaledOdds weights.prob parameter
      let model := code.targetProduct target center odds listed centerLive
      code.TargetFeasible model target (otherMass budget) ∧
        QProb.LE (code.rejection model) budget ∧ QProb.LE budget (QProb.add (code.rejection model) tolerance) := by
  let D := target.record.den
  let N := code.grid.cells.length
  let H := (target.pmf center).num
  let ceiling : PositiveRatio := ⟨1,2*D,by decide,Nat.mul_pos (by decide) target.record.den_pos⟩
  let factor := QProb.scale N (target.pmf center)
  have Dpos : 0 < D := target.record.den_pos
  have oneToD : 1 ≤ D := Dpos
  have Dtwo : 2 ≤ 2*D := by simpa using Nat.mul_le_mul_left 2 oneToD
  have ceilingSmall : QProb.LE ceiling.toQProb half := by
    change 1*2 ≤ 1*(2*D)
    simpa only [Nat.one_mul] using Dtwo
  have radius : budget.num*(4*D*D) ≤ budget.den := by
    simpa only [QProb.LE,Nat.one_mul] using near
  have twoSq : 2 ≤ 2*D*D := calc
    2 ≤ 2*D := Dtwo
    _ ≤ 2*D*D := Nat.le_mul_of_pos_right _ Dpos
  have strict : budget.num < budget.den := by
    have slope : 2 ≤ 4*D*D := Nat.le_trans twoSq
      (Nat.mul_le_mul_right D (Nat.mul_le_mul_right D (by decide)))
    have twice := Nat.le_trans (Nat.mul_le_mul_left budget.num slope) radius
    have denLive := budget.den_pos
    omega
  have cap : QProb.LE factor (QProb.ofNat N) := by
    have light := num_le_den (target.record.probVal_le_one (singletonEvent center))
    change (N*H)*1 ≤ N*D
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N light
  have endCovers : QProb.LE (code.oddsTarget budget strict) (QProb.mul factor ceiling.toQProb) := by
    change (N*budget.num)*(D*(2*D)) ≤ (N*H*1)*(budget.den-budget.num)
    have plus : 2*D*D + 1 ≤ 4*D*D := calc
      _ ≤ 2*D*D + 2*D*D := Nat.add_le_add_left (Nat.le_trans (show 1 ≤ 2 by decide) twoSq) _
      _ = _ := by rw [← Nat.add_mul,← Nat.add_mul]
    have used := Nat.le_trans (Nat.mul_le_mul_left budget.num plus) radius
    rw [Nat.mul_add,Nat.mul_one] at used
    have below : budget.num*(2*D*D) ≤ budget.den-budget.num := by omega
    have more := Nat.le_trans below (Nat.le_mul_of_pos_left _ centerLive)
    rw [Nat.mul_one (N*H)]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left N more
  obtain ⟨parameter,inside,below,close⟩ := exists_scaled_odds_mesh code center listed weights
    ceiling ceilingSmall factor N cap budget tolerance strict toleranceLive endCovers
  let odds := Code.scaledOdds weights.prob parameter
  let model := code.targetProduct target center odds listed centerLive
  have small : ∀ i, QProb.LT (odds i) QProb.one :=
    scaled_lt_one weights parameter (QProb.le_trans inside ceilingSmall)
  have room : ∀ i, QProb.LE (odds i) ⟨1,D,Dpos⟩ := by
    intro i
    have step := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one parameter)
      (QProb.mul_le_mul (QProb.le_refl parameter) (weights.bounded i))
    exact QProb.le_trans step (QProb.le_trans inside (by
      change 1*D ≤ 1*(2*D)
      simpa only [Nat.one_mul] using Nat.le_mul_of_pos_left D (by decide : 0 < 2)))
  have fits := code.targetProduct_fits_of_small target center odds listed positive separated small room
  have fit := code.targetProduct_feasible target center odds listed centerLive targetSupport fits
    (code.targetProduct_center_positive center odds listed)
  have exactReject := code.targetProduct_rejection_odds target center odds listed centerLive targetSupport fits small
  have rejectMeets := QProb.le_congr (QProb.equiv_symm exactReject) (QProb.equiv_refl _) below
  have rejectClose := QProb.le_congr (QProb.equiv_refl _)
    (QProb.add_congr (QProb.equiv_symm exactReject) (QProb.equiv_refl _)) close
  have dlaw := model.proposal.probVal_le_one (complement code.accept)
  have bunit : QProb.LE budget QProb.one := by
    simpa only [QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using Nat.le_of_lt strict
  have arranged := otherMass_antitone rejectMeets dlaw bunit
  have actualAcceptance : QProb.Equiv (otherMass (code.rejection model)) (model.proposal.probVal code.accept) := by
    let R := model.proposal
    change (R.den-(code.rejection model).num)*R.den = (R.probVal code.accept).num*R.den
    have total := (eventMass_add_complement R.atoms code.accept).trans R.total_mass
    change (R.probVal code.accept).num+(code.rejection model).num = R.den at total
    exact congrArg (·*R.den) (by omega)
  exact ⟨parameter,inside,⟨fit.supported,QProb.le_congr (QProb.equiv_refl _) actualAcceptance arranged,fit.same⟩,
    rejectMeets,rejectClose⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
