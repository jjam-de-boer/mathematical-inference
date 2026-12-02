import Thesis.Probability.Distros.RationalLinearProjection
import Thesis.Probability.Distros.FiniteGridMoments
import Thesis.Probability.RationalApproximation

/-!
# Universal upper bounds on a nonempty rational fiber

Retain the parameter coordinates and eliminate everything except the
objective coordinate. In each nonempty fiber the actual maximum is the
smallest upper endpoint, if there is one. Bounding that maximum by a
tolerance means satisfying at least one of the corresponding parameter
inequalities. This keeps equality safe and allows a nonconvex safe
region in the retained parameters.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

inductive FibreUpper (rows : List (Inequality (n + 1))) (parameter : Fin n → SignedRatio) where
  | attained (maximum : SignedRatio) (fits : Satisfies rows (extend parameter maximum))
      (bound : ∀ current, Satisfies rows (extend parameter current) → LE current maximum)
      (source : ∃ row ∈ rows, 0 < row.pivot ∧ maximum = row.upperValue parameter)
  | unbounded (beyond : ∀ threshold, {current : SignedRatio //
      Satisfies rows (extend parameter current) ∧ ¬ LE current threshold})

private theorem upperList_iff (rows : List (Inequality (n + 1))) (parameter : Fin n → SignedRatio)
    (value : SignedRatio) :
    value ∈ upperBounds rows parameter ↔ ∃ row ∈ rows, 0 < row.pivot ∧ value = row.upperValue parameter := by
  constructor
  · intro member
    obtain ⟨row, filtered, equal⟩ := List.mem_map.mp member
    exact ⟨row, (List.mem_filter.mp filtered).1, of_decide_eq_true (List.mem_filter.mp filtered).2, equal.symm⟩
  · rintro ⟨row, listed, positive, rfl⟩
    exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨listed, decide_eq_true positive⟩, rfl⟩

private theorem agreesBelow (rows : List (Inequality (n + 1))) (parameter : Fin n → SignedRatio)
    (seed target : SignedRatio) (fits : Satisfies rows (extend parameter seed))
    (above : LE seed target) (upper : ∀ value ∈ upperBounds rows parameter, LE target value) :
    Satisfies rows (extend parameter target) := by
  intro row listed
  by_cases positive : 0 < row.pivot
  · apply (row.holds_upper_iff parameter target positive).mpr
    exact upper _ ((upperList_iff rows parameter _).mpr ⟨row, listed, positive, rfl⟩)
  · by_cases negative : row.pivot < 0
    · exact (row.holds_lower_iff parameter target negative).mpr
        (le_trans ((row.holds_lower_iff parameter seed negative).mp (fits row listed)) above)
    · have zero : row.pivot = 0 := by omega
      exact (row.holds_zero_iff parameter target zero).mpr ((row.holds_zero_iff parameter seed zero).mp (fits row listed))

private theorem addOne_le_false (value : SignedRatio) : ¬ LE (add value one) value := by
  intro le
  have rewritten : LE (add one value) (add zero value) :=
    (le_congr (add_comm _ _) (equiv_symm (zero_add _))).mp le
  exact (by decide : ¬ LE one zero) ((add_le_add_right_iff _ _ _).mp rewritten)

/-- A finite minimum is attained whenever the fiber has an upper row.
With only lower and constant rows, a larger point keeps every row true. -/
def fibreUpper (rows : List (Inequality (n + 1))) (parameter : Fin n → SignedRatio)
    (seed : SignedRatio) (fits : Satisfies rows (extend parameter seed)) : FibreUpper rows parameter := by
  cases upperList : upperBounds rows parameter with
  | nil =>
    apply FibreUpper.unbounded
    intro threshold
    let largest := selectMax seed [threshold]
    let value := add largest one
    have seedLE := selectMax_bounds seed [threshold] seed (List.mem_cons_self ..)
    have thresholdLE := selectMax_bounds seed [threshold] threshold (by simp)
    have forward : LE largest value :=
      (le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl largest) (by decide : LE zero one))
    refine ⟨value, agreesBelow rows parameter seed value fits (le_trans seedLE forward) ?_, ?_⟩
    · intro bound listed
      rw [upperList] at listed
      exact False.elim (List.not_mem_nil listed)
    · intro low
      exact addOne_le_false largest (le_trans low thresholdLE)
  | cons first rest =>
    let maximum := selectMin first rest
    have inBounds : maximum ∈ upperBounds rows parameter := by
      rw [upperList]
      exact selectMin_mem first rest
    have upper : ∀ current, Satisfies rows (extend parameter current) → LE current maximum := by
      intro current currentFits
      obtain ⟨row, listed, positive, equal⟩ := (upperList_iff rows parameter maximum).mp inBounds
      rw [equal]
      exact (row.holds_upper_iff parameter current positive).mp (currentFits row listed)
    refine .attained maximum (agreesBelow rows parameter seed maximum fits (upper seed fits) ?_) upper
      ((upperList_iff rows parameter _).mp inBounds)
    intro value listed
    rw [upperList] at listed
    exact selectMin_bounds first rest value listed

def Inequality.upperGuard (row : Inequality (n + 1)) (threshold : SignedRatio) : Inequality n :=
  ⟨fun i => -row.trim.coefficients i, sub (scaleInt row.pivot threshold) row.bound⟩

theorem Inequality.upperGuard_iff (row : Inequality (n + 1)) (threshold : SignedRatio)
    (parameter : Fin n → SignedRatio) (positive : 0 < row.pivot) :
    (row.upperGuard threshold).Holds parameter ↔ LE (row.upperValue parameter) threshold := by
  change LE (dot n (fun i => -row.trim.coefficients i) parameter) _ ↔ _
  refine (le_congr (dot_neg_coefficients n _ _) (equiv_refl _)).trans ?_
  refine (add_le_iff_le_sub (neg (dot n row.trim.coefficients parameter)) row.bound _).symm.trans ?_
  refine (le_congr (add_comm _ _) (equiv_refl _)).trans ?_
  simp only [Inequality.upperValue, dif_pos positive]
  simpa only [Int.toNat_of_nonneg (show 0 ≤ row.pivot by omega)] using
    (le_scaleInt_iff_divide_le row.pivot.toNat (by omega) (row.residual parameter) threshold)

def upperGuards (rows : List (Inequality (n + 1))) (threshold : SignedRatio) : List (Inequality n) :=
  (rows.filter (fun row => decide (0 < row.pivot))).map (fun row => row.upperGuard threshold)

/-- Construct a disjunction of checked inequalities in parameter space
for the universal bound, with feasibility of this fiber as a premise. -/
theorem fibre_safe_iff (rows : List (Inequality (n + 1))) (parameter : Fin n → SignedRatio)
    (seed threshold : SignedRatio) (fits : Satisfies rows (extend parameter seed)) :
    (∀ current, Satisfies rows (extend parameter current) → LE current threshold) ↔
      ∃ guard ∈ upperGuards rows threshold, guard.Holds parameter := by
  constructor
  · intro safe
    cases fibreUpper rows parameter seed fits with
    | unbounded beyond =>
      let point := beyond threshold
      exact False.elim (point.property.2 (safe point.val point.property.1))
    | attained maximum valid _ source =>
      obtain ⟨row, listed, positive, equal⟩ := source
      exact ⟨row.upperGuard threshold,
        List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, decide_eq_true positive⟩),
        (row.upperGuard_iff threshold parameter positive).mpr (equal ▸ safe maximum valid)⟩
  · rintro ⟨guard, member, holds⟩ current currentFits
    obtain ⟨row, filtered, rfl⟩ := List.mem_map.mp member
    have listed := (List.mem_filter.mp filtered).1
    have positive := of_decide_eq_true (List.mem_filter.mp filtered).2
    exact le_trans ((row.holds_upper_iff parameter current positive).mp (currentFits row listed))
      ((row.upperGuard_iff threshold parameter positive).mp holds)

end Thesis.Probability.Distros.RationalLinear
