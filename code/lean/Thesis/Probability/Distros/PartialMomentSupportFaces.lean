import Thesis.Probability.Distros.PartialMomentProblem
import Thesis.Probability.FiniteSupportCatalogue

namespace Thesis.Probability.Distros.PartialMomentProblem

open RationalLinear

/-!
# A feasible rational representative for each nonempty support face

A mask forbids positive weight outside its selected cells. Inside the
mask, a zero weight is still allowed, so these are closed support faces.
The ordinary simplex rows already impose nonnegativity. An extra unit
row for each unselected cell forces its mass to be zero. The original
moment intervals stay in the system.

A finite Boolean enumeration and the exact linear solver return one
representative per feasible face. In particular, every feasible vector
has a representative supported inside its own positive coordinates.
-/

variable (problem : PartialMomentProblem A)

private def zeroRow (cell : Fin n) : Inequality n :=
  ⟨fun index => if index = cell then 1 else 0, SignedRatio.zero⟩

private def faceRows (mask : Fin problem.cells.length → Bool) : List (Inequality problem.cells.length) :=
  problem.rows ++ ((List.finRange problem.cells.length).filter (fun index => !mask index)).map zeroRow

/-- Feasibility on a closed support face, with the computed rational
coordinate vector and the actual zero-coordinate constraints. -/
structure FacePoint (mask : Fin problem.cells.length → Bool) where
  values : Fin problem.cells.length → SignedRatio
  feasible : problem.VectorHolds values
  zeroOutside : ∀ index, mask index = false → (values index).num = 0

private theorem zeroRow_iff (values : Fin n → SignedRatio) (simplex : Simplex values) (cell : Fin n) :
    (zeroRow cell).Holds values ↔ (values cell).num = 0 := by
  change SignedRatio.LE (dot n (fun index => if index = cell then 1 else 0) values) SignedRatio.zero ↔ _
  rw [SignedRatio.le_congr (dot_unit n cell values) (SignedRatio.equiv_refl _), SignedRatio.le_iff_cross]
  change (values cell).num * (1 : Int) ≤ (0 : Int) * (values cell).den ↔ _
  rw [Int.mul_one, Int.zero_mul]
  have nonnegative := simplex.1 cell
  change 0 ≤ (values cell).num at nonnegative
  exact ⟨fun upper => Int.le_antisymm upper nonnegative, Int.le_of_eq⟩

private theorem faceRows_iff (mask : Fin problem.cells.length → Bool)
    (values : Fin problem.cells.length → SignedRatio) :
    Satisfies (problem.faceRows mask) values ↔
      problem.VectorHolds values ∧ ∀ index, mask index = false → (values index).num = 0 := by
  constructor
  · intro valid
    have base := (problem.rows_iff values).mp (fun row listed => valid row (List.mem_append_left _ listed))
    refine ⟨base, fun index hidden => (zeroRow_iff values base.1 index).mp (valid _ ?_)⟩
    apply List.mem_append_right
    apply List.mem_map_of_mem
    exact List.mem_filter.mpr ⟨List.mem_finRange index, by rw [hidden]; rfl⟩
  · rintro ⟨base, zeros⟩ row listed
    rcases List.mem_append.mp listed with original | restricted
    · exact (problem.rows_iff values).mpr base row original
    · rcases List.mem_map.mp restricted with ⟨index, selected, same⟩
      cases same
      have hidden : mask index = false := by
        have accepted := (List.mem_filter.mp selected).2
        cases tested : mask index with
        | false => rfl
        | true =>
          rw [tested] at accepted
          cases accepted
      exact (zeroRow_iff values base.1 index).mpr (zeros index hidden)

inductive FaceResult (mask : Fin problem.cells.length → Bool) where
  | feasible (point : problem.FacePoint mask)
  | infeasible (excluded : problem.FacePoint mask → False)

/-- A face can be decided independently, with either a useful exact
point or a proof that no point on that mask satisfies the original rows. -/
def solveFace (mask : Fin problem.cells.length → Bool) : problem.FaceResult mask :=
  match RationalLinear.solvePruned problem.cells.length (problem.faceRows mask) with
  | .feasible values valid =>
    let fit := (problem.faceRows_iff mask values).mp valid
    .feasible ⟨values, fit.1, fit.2⟩
  | .infeasible certificate =>
    .infeasible (fun point =>
      certificate.not_exists ⟨point.values, (problem.faceRows_iff mask point.values).mpr
        ⟨point.feasible, point.zeroOutside⟩⟩)

abbrev SupportPoint := (mask : Fin problem.cells.length → Bool) × problem.FacePoint mask

private def admitFace (mask : Fin problem.cells.length → Bool) : List problem.SupportPoint :=
  match problem.solveFace mask with
  | .feasible point => [⟨mask, point⟩]
  | .infeasible _ => []

/-- The catalogue has one point for every feasible mask. The same
rational vector may represent several different masks. -/
def supportPoints : List problem.SupportPoint :=
  (FiniteSupportCatalogue.patterns problem.cells.length).flatMap problem.admitFace

theorem supportPoints_at (mask : Fin problem.cells.length → Bool) (point : problem.FacePoint mask) :
    ∃ candidate : problem.FacePoint mask, (⟨mask, candidate⟩ : problem.SupportPoint) ∈ problem.supportPoints := by
  cases result : problem.solveFace mask with
  | feasible candidate =>
    refine ⟨candidate, List.mem_flatMap_of_mem (FiniteSupportCatalogue.patterns_complete mask) ?_⟩
    rw [admitFace, result]
    exact List.mem_cons_self
  | infeasible excluded => exact False.elim (excluded point)

def positiveMask (values : Fin n → SignedRatio) : Fin n → Bool :=
  fun index => decide (0 < (values index).num)

/-- Even when the input has enormous denominators, its support mask is
finite. The point selected for that mask uses only its positive cells. -/
theorem supportPoints_at_values (values : Fin problem.cells.length → SignedRatio)
    (feasible : problem.VectorHolds values) :
    ∃ candidate : problem.FacePoint (positiveMask values),
      (⟨positiveMask values, candidate⟩ : problem.SupportPoint) ∈ problem.supportPoints := by
  apply problem.supportPoints_at (positiveMask values)
  refine ⟨values, feasible, ?_⟩
  intro index hidden
  have nonnegative := feasible.1.1 index
  change 0 ≤ (values index).num at nonnegative
  have notPositive : ¬ 0 < (values index).num := by
    intro positive
    change decide (0 < (values index).num) = false at hidden
    rw [decide_eq_true positive] at hidden
    cases hidden
  omega

end Thesis.Probability.Distros.PartialMomentProblem
