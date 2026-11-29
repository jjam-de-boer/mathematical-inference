import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Solve finite moment problems after removing forced-zero cells

A nonnegative response with an upper bound of zero forbids positive mass
on every cell where the response is positive. Apply this fact before
elimination, retaining the same moment constraints and lifting the
solver's witnesses and bounds to the original grid.
-/

namespace Thesis.Probability.Distros.PartialMomentProblem

private theorem signedSum_nonnegative (values : List Int)
    (nonnegative : ∀ value ∈ values, 0 ≤ value) : 0 ≤ values.sum := by
  induction values with
  | nil => exact Int.le_refl _
  | cons head tail ih =>
    exact Int.add_nonneg (nonnegative head (List.mem_cons_self ..))
      (ih (fun value listed => nonnegative value (List.mem_cons_of_mem _ listed)))

private theorem signedAtomMass_positive (atoms : List (A × Nat)) (response : A → Int)
    (nonnegative : ∀ atom ∈ atoms, 0 < atom.2 → 0 ≤ response atom.1)
    (hit : ∃ atom ∈ atoms, 0 < atom.2 ∧ 0 < response atom.1) :
    0 < FiniteProbRecord.signedAtomMass atoms response := by
  induction atoms with
  | nil => obtain ⟨_, member, _⟩ := hit; exact False.elim (List.not_mem_nil member)
  | cons head tail ih =>
    have tailNonnegative atom (listed : atom ∈ tail) := nonnegative atom (List.mem_cons_of_mem _ listed)
    have termNonnegative (atom : A × Nat) (bound : 0 < atom.2 → 0 ≤ response atom.1) :
        0 ≤ (atom.2 : Int) * response atom.1 := by
      by_cases weight : 0 < atom.2
      · exact Int.mul_nonneg (Int.natCast_nonneg _) (bound weight)
      · have zero : atom.2 = 0 := by omega
        simp [zero]
    obtain ⟨atom, listed, weight, positive⟩ := hit
    change 0 < (head.2 : Int) * response head.1 + FiniteProbRecord.signedAtomMass tail response
    rcases List.mem_cons.mp listed with same | later
    · subst atom
      have restNonnegative : 0 ≤ FiniteProbRecord.signedAtomMass tail response := by
        unfold FiniteProbRecord.signedAtomMass
        apply signedSum_nonnegative
        intro value present
        obtain ⟨atom, member, rfl⟩ := List.mem_map.mp present
        exact termNonnegative atom (tailNonnegative atom member)
      have weighted := Int.mul_pos (show 0 < (head.2 : Int) by omega) positive
      omega
    · have headNonnegative := termNonnegative head (nonnegative head (List.mem_cons_self ..))
      have restPositive := ih tailNonnegative ⟨atom, later, weight, positive⟩
      omega

private def ForcesZero (problem : PartialMomentProblem A) (row : MomentInterval A) : Prop :=
  row.upper.num = 0 ∧ ∀ cell ∈ problem.cells, 0 ≤ row.response cell

private instance (problem : PartialMomentProblem A) (row : MomentInterval A) :
    Decidable (ForcesZero problem row) := by
  unfold ForcesZero
  infer_instance

private def keep (problem : PartialMomentProblem A) (cell : A) : Bool :=
  decide (∀ row ∈ problem.intervals, ForcesZero problem row → ¬ 0 < row.response cell)

private theorem survives (problem : PartialMomentProblem A) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ problem.cells))
    (moments : ∀ row ∈ problem.intervals, row.LawHolds law) :
    law.AlmostSurely (fun cell => problem.keep cell = true) := by
  intro atom listed weight
  apply decide_eq_true
  intro row rowListed zero positive
  have mass := signedAtomMass_positive law.record.atoms row.response
    (fun other member supported => zero.2 other.1 (support other member supported))
    ⟨atom, listed, weight, positive⟩
  have upper := (SignedRatio.le_congr (law.rationalExpectation_int row.response)
    ((SignedRatio.equiv_zero_iff row.upper).mpr zero.1)).mp (moments row rowListed).2
  simp only [SignedRatio.LE, SignedRatio.Nonnegative, SignedRatio.sub, SignedRatio.add,
    SignedRatio.neg, SignedRatio.zero, SignedMoment.toRatio, Distro.signedExpectation,
    Int.zero_mul, Int.zero_add] at upper
  change 0 < law.record.signedMass row.response at mass
  omega

/-- If all cells are ruled out, fall back to the original grid to let the
same exact solver produce the refutation. -/
private def reduced (problem : PartialMomentProblem A) : PartialMomentProblem A :=
  if nonempty : 0 < (problem.cells.filter problem.keep).length then
    { problem with
      cells := problem.cells.filter problem.keep
      nonempty := nonempty
      distinct := problem.distinct.filter _ }
  else problem

private theorem reduced_intervals (problem : PartialMomentProblem A) :
    problem.reduced.intervals = problem.intervals := by
  unfold reduced
  split <;> rfl

private theorem reduced_subset (problem : PartialMomentProblem A) :
    ∀ cell ∈ problem.reduced.cells, cell ∈ problem.cells := by
  intro cell listed
  unfold reduced at listed
  split at listed
  · exact (List.mem_filter.mp listed).1
  · exact listed

private theorem reduced_support (problem : PartialMomentProblem A) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ problem.cells))
    (moments : ∀ row ∈ problem.intervals, row.LawHolds law) :
    law.AlmostSurely (fun cell => cell ∈ problem.reduced.cells) := by
  intro atom listed weight
  unfold reduced
  split
  · exact List.mem_filter.mpr ⟨support atom listed weight, problem.survives law support moments atom listed weight⟩
  · exact support atom listed weight

private theorem expand_support (problem : PartialMomentProblem A)
    (law : problem.reduced.CompatibleLaw) : law.distro.AlmostSurely (fun cell => cell ∈ problem.cells) :=
  fun atom listed weight => problem.reduced_subset _ (law.support atom listed weight)

private theorem expand_moments (problem : PartialMomentProblem A)
    (law : problem.reduced.CompatibleLaw) (row : MomentInterval A) (member : row ∈ problem.intervals) :
    row.LawHolds law.distro :=
  law.moments row (problem.reduced_intervals.symm ▸ member)

/-- Repack a compatible distribution on the declared grid, retaining
explicitly stored zero cells for the public compatible-law certificate. -/
def completeLaw (problem : PartialMomentProblem A) [DecidableEq A] (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ problem.cells))
    (moments : ∀ row ∈ problem.intervals, row.LawHolds law) : problem.CompatibleLaw :=
  problem.lawOfVector (gridMasses law problem.cells problem.default)
    (problem.vectorOfLaw law support moments)

private def expand (problem : PartialMomentProblem A) [DecidableEq A]
    (law : problem.reduced.CompatibleLaw) : problem.CompatibleLaw :=
  problem.completeLaw law.distro (problem.expand_support law) (problem.expand_moments law)

private theorem expand_expectation (problem : PartialMomentProblem A) [DecidableEq A]
    (law : problem.reduced.CompatibleLaw) (response : A → Int) :
    SignedRatio.Equiv ((problem.expand law).distro.rationalExpectation (integerResponse response))
      (law.distro.rationalExpectation (integerResponse response)) :=
  SignedRatio.equiv_trans (simplexGrid_integer_expectation _ _ _
    (problem.vectorOfLaw law.distro (problem.expand_support law) (problem.expand_moments law)).1
      problem.nonempty response)
    (SignedRatio.equiv_symm (gridMasses_integer_expectation law.distro problem.cells problem.default
      problem.distinct (problem.expand_support law) response))

private theorem excludes (problem : PartialMomentProblem A) [DecidableEq A]
    (certificate : RationalLinear.Infeasibility problem.reduced.cells.length problem.reduced.rows) :
    ¬ Nonempty problem.CompatibleLaw := by
  rintro ⟨law⟩
  exact problem.reduced.refutation_not_realizable certificate
    ⟨law.distro, problem.reduced_support law.distro law.support law.moments, fun row member =>
      law.moments row (problem.reduced_intervals ▸ member)⟩

inductive ZeroSupportResult (problem : PartialMomentProblem A) (result : Type) where
  | ok (accepted : result)
  | error (excluded : ¬ Nonempty problem.CompatibleLaw)

/-- Exact feasibility on the usual moment constraints, with positive mass
restricted to cells that survive the zero-bound checks. -/
def solveZeroSupport [DecidableEq A] (problem : PartialMomentProblem A) :
    ZeroSupportResult problem problem.CompatibleLaw :=
  match problem.reduced.solvePruned with
  | .feasible law => .ok (problem.expand law)
  | .infeasible certificate => .error (problem.excludes certificate)

/-- Attained sharp bounds in the original feasible class. -/
def boundsZeroSupport [DecidableEq A] (problem : PartialMomentProblem A) (response : A → Int) :
    ZeroSupportResult problem (problem.SharpBounds response) :=
  match problem.reduced.solveBounds response with
  | .infeasible certificate => .error (problem.excludes certificate)
  | .bounded sharp => .ok
    ⟨sharp.lower, sharp.upper, problem.expand sharp.lowerLaw, problem.expand sharp.upperLaw,
      SignedRatio.equiv_trans (problem.expand_expectation sharp.lowerLaw response) sharp.lower_attained,
      SignedRatio.equiv_trans (problem.expand_expectation sharp.upperLaw response) sharp.upper_attained,
      fun μ support moments =>
        sharp.bounds μ (problem.reduced_support μ support moments)
          (fun row member => moments row (problem.reduced_intervals ▸ member))⟩

end Thesis.Probability.Distros.PartialMomentProblem
