import Thesis.Probability.Distros.PartialMomentSupportBounds

namespace Thesis.Probability.Examples.ExactMomentSupportBounds

open Distros
open IntegerLinearAlgebra

/-!
# Exact support boundary and catalogue on a small simplex

The boundary test starts with one zero cell and removes another one
while increasing the objective. The catalogue test forces one Boolean
cell to have mass zero. Its singleton mask and the full mask are both
feasible, and both carry the same normalized point.
-/

private def zeroThird : Matrix 1 3 := fun _ i => if i.val = 2 then 1 else 0

private def current (i : Fin 3) : Nat := if i.val = 2 then 0 else 1

private def reference (i : Fin 3) : Nat := if i.val = 0 then 2 else 0

private def reward (i : Fin 3) : Int := if i.val = 1 then 1 else 0

private def boundary := AffineSupportReduction.boundaryAway zeroThird current reference reward 0
  (by decide) (by decide) (fun row => by
    have same : row = 0 := Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ row.isLt))
    subst row
    decide)
  (fun i oldZero => by
    have last : i.val = 2 := by
      by_cases atLast : i.val = 2
      · exact atLast
      · have impossible : (1 : Nat) = 0 := by simpa only [current, if_neg atLast] using oldZero
        exact False.elim (Nat.noConfusion impossible)
    have notFirst : i.val ≠ 0 := by omega
    simp only [reference, if_neg notFirst])
  (by decide)

theorem boundary_removes_one_positive_cell_and_keeps_the_old_zero :
    boundary.newWeights 0 = 0 ∧ boundary.newWeights 1 = 2 ∧ boundary.newWeights 2 = 0 := by
  decide +kernel

private def problem : PartialMomentProblem Bool :=
  ⟨[false, true], false, by decide, by decide,
    [.exact (fun bit => if bit then 1 else 0) SignedRatio.zero]⟩

theorem catalogue_checks_all_masks : problem.supportPoints.length = 2 := by
  decide +kernel

end Thesis.Probability.Examples.ExactMomentSupportBounds
