import Thesis.Probability.Distros.SharedSeedOddsProduct
import Thesis.Probability.FiniteLinearResponse

/-!
Choose rational odds on a finite parameter mesh. A rational Lipschitz
bound for the rejected odds polynomial certifies how close the
achieved rejection is to the requested budget. The selected point
comes from the feasible side, which matters for an at-least
acceptance constraint.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance oddsCalibrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem qProb_order_of_not_le {p q : QProb} (bad : ¬ QProb.LE p q) : QProb.LE q p := by
  rcases Nat.le_total (p.num*q.den) (q.num*p.den) with a | b
  · exact False.elim (bad a)
  · exact b

private theorem adjacent_boundary (test : Nat → Bool) (low : test 0 = true) (finish : Nat) :
    ∃ k, k ≤ finish ∧ test k = true ∧ (k = finish ∨ test (k+1) = false) := by
  induction finish with
  | zero => exact ⟨0,Nat.le_refl _,low,Or.inl rfl⟩
  | succ finish ih =>
    cases h : test (finish+1)
    · obtain ⟨k,le,yes,casesAt⟩ := ih
      refine ⟨k,Nat.le_trans le (Nat.le_succ finish),yes,Or.inr ?_⟩
      rcases casesAt with equal | no
      · rw [equal,h]
      · exact no
    · exact ⟨finish+1,Nat.le_refl _,h,Or.inl rfl⟩

/-- A finite rational mesh brackets the target from below, with the
stated one-step gap. The proof does not assume any real-valued
inverse or attainment at an irrational mesh point. -/
theorem finite_mesh_from_below (sample : Nat → QProb) (target accuracy : QProb) (finish : Nat)
    (low : QProb.LE (sample 0) target) (high : QProb.LE target (sample finish))
    (steps : ∀ k, k < finish → QProb.LE (sample (k+1)) (QProb.add (sample k) accuracy)) :
    ∃ k, k ≤ finish ∧ QProb.LE (sample k) target ∧
      QProb.LE target (QProb.add (sample k) accuracy) := by
  let test := fun k => decide (QProb.LE (sample k) target)
  obtain ⟨k, inside, passes, endPoint⟩ := adjacent_boundary test (decide_eq_true low) finish
  refine ⟨k,inside,of_decide_eq_true passes,?_⟩
  by_cases last : k = finish
  · subst k
    exact QProb.le_trans high (QProb.le_add_left _ _)
  · have next := endPoint.elim (fun h => False.elim (last h)) id
    exact QProb.le_trans (qProb_order_of_not_le (decide_eq_false_iff_not.mp next))
      (steps k (Nat.lt_of_le_of_ne inside last))

private theorem one_le_product_den (N : Nat) (positive : 0 < N) (x y : QProb) :
    N*(x.den*y.den) ≤ (N*x.den+x.num)*(N*y.den+y.num) := by
  have large := Nat.mul_le_mul (Nat.le_add_right (N*x.den) x.num)
    (Nat.le_add_right (N*y.den) y.num)
  have simple : N * (x.den * y.den) ≤ (N*x.den)*(N*y.den) := by
    have order := Nat.mul_le_mul_right ((N*x.den)*y.den) (show 1 ≤ N from positive)
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using order
  exact Nat.le_trans simple large

variable {n : Nat} (code : Code n)

/-- Mapping odds mass to rejection, `B/(N+B)`, is monotone. -/
theorem oddsMixtureRejection_mono {x y : QProb} (ordered : QProb.LE x y) :
    QProb.LE (code.oddsMixtureRejection x) (code.oddsMixtureRejection y) := by
  let N := code.grid.cells.length
  change x.num*(N*y.den+y.num) ≤ y.num*(N*x.den+x.num)
  have scaled := Nat.mul_le_mul_left N ordered
  have both := Nat.add_le_add_right scaled (x.num*y.num)
  simpa only [QProb.LE,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using both

/-- The rejection map is 1-Lipschitz in rational odds mass, for every
nonempty code. A bracket in odds therefore gives a bracket in the
actual unconditional rejection. -/
theorem oddsMixtureRejection_le_add {x y e : QProb} (ordered : QProb.LE x (QProb.add y e)) :
    QProb.LE (code.oddsMixtureRejection x) (QProb.add (code.oddsMixtureRejection y) e) := by
  let N := code.grid.cells.length
  let dx := N*x.den+x.num
  let dy := N*y.den+y.num
  change x.num*(dy*e.den) ≤ (y.num*e.den+e.num*dy)*dx
  have first : (x.num*y.den)*e.den ≤ (y.num*x.den)*e.den + e.num*(x.den*y.den) := by
    simpa only [QProb.LE,QProb.add,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ordered
  have widened := Nat.mul_le_mul_left N first
  rw [Nat.mul_add] at widened
  have second : N*(e.num*(x.den*y.den)) ≤ e.num*(dy*dx) := by
    have up := Nat.mul_le_mul_left e.num (one_le_product_den N code.positive x y)
    simpa only [dx,dy,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using up
  have increase := Nat.le_trans widened (Nat.add_le_add_left second _)
  have paired := Nat.add_le_add_right increase (x.num*y.num*e.den)
  simpa only [dx,dy,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,
    Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using paired

/-- The odds target corresponding to an exact positive acceptance
budget `1-epsilon`; the numerator uses `N epsilon`. -/
def oddsTarget (epsilon : QProb) (strict : epsilon.num < epsilon.den) : QProb :=
  ⟨code.grid.cells.length * epsilon.num, epsilon.den-epsilon.num, Nat.sub_pos_of_lt strict⟩

theorem oddsMixtureRejection_target (epsilon : QProb) (strict : epsilon.num < epsilon.den) :
    QProb.Equiv (code.oddsMixtureRejection (code.oddsTarget epsilon strict)) epsilon := by
  let N := code.grid.cells.length
  change (N*epsilon.num)*epsilon.den = epsilon.num*(N*(epsilon.den-epsilon.num)+N*epsilon.num)
  rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt strict)]
  ac_rfl

/-- The finite mesh returns a probability below the budget and within
the requested rational tolerance. A separate event-support proof of
the chosen protocol supplies its exact conditioned law. -/
theorem oddsMesh_rejection_budget (epsilon : QProb) (strict : epsilon.num < epsilon.den)
    (sample : Nat → QProb) (accuracy : QProb) (finish : Nat)
    (low : QProb.LE (sample 0) (code.oddsTarget epsilon strict))
    (high : QProb.LE (code.oddsTarget epsilon strict) (sample finish))
    (step : ∀ k, k < finish → QProb.LE (sample (k+1)) (QProb.add (sample k) accuracy)) :
    ∃ k, k ≤ finish ∧ QProb.LE (code.oddsMixtureRejection (sample k)) epsilon ∧
      QProb.LE epsilon (QProb.add (code.oddsMixtureRejection (sample k)) accuracy) := by
  obtain ⟨k, inside, left, right⟩ := finite_mesh_from_below sample (code.oddsTarget epsilon strict) accuracy
    finish low high step
  have exactTarget := code.oddsMixtureRejection_target epsilon strict
  exact ⟨k,inside,
    QProb.le_congr (QProb.equiv_refl _) exactTarget (code.oddsMixtureRejection_mono left),
    QProb.le_congr exactTarget (QProb.equiv_refl _) (code.oddsMixtureRejection_le_add right)⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
