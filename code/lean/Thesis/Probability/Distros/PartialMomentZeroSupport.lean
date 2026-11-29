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
    (atom : A × Nat) (listed : atom ∈ atoms) (weight : 0 < atom.2)
    (positive : 0 < response atom.1) : 0 < FiniteProbRecord.signedAtomMass atoms response := by
  induction atoms with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons head tail ih =>
    have tailNonnegative atom (inTail : atom ∈ tail) := nonnegative atom (List.mem_cons_of_mem _ inTail)
    have termNonnegative (atom : A × Nat) (bound : 0 < atom.2 → 0 ≤ response atom.1) :
        0 ≤ (atom.2 : Int) * response atom.1 := by
      by_cases weight : 0 < atom.2
      · exact Int.mul_nonneg (Int.natCast_nonneg _) (bound weight)
      · have zero : atom.2 = 0 := Nat.eq_zero_of_not_pos weight
        simp [zero]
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
      have restPositive := ih tailNonnegative later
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
    atom listed weight positive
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

private theorem completeLaw_expectation (problem : PartialMomentProblem A) [DecidableEq A]
    (law : Distro A) (support : law.AlmostSurely (fun cell => cell ∈ problem.cells))
    (moments : ∀ row ∈ problem.intervals, row.LawHolds law) (response : A → Int) :
    SignedRatio.Equiv ((problem.completeLaw law support moments).distro.rationalExpectation
      (integerResponse response)) (law.rationalExpectation (integerResponse response)) :=
  SignedRatio.equiv_trans (simplexGrid_integer_expectation _ _ _
    (problem.vectorOfLaw law support moments).1 problem.nonempty response)
    (SignedRatio.equiv_symm (gridMasses_integer_expectation law problem.cells problem.default
      problem.distinct support response))

private theorem expand_expectation (problem : PartialMomentProblem A) [DecidableEq A]
    (law : problem.reduced.CompatibleLaw) (response : A → Int) :
    SignedRatio.Equiv ((problem.expand law).distro.rationalExpectation (integerResponse response))
      (law.distro.rationalExpectation (integerResponse response)) :=
  problem.completeLaw_expectation law.distro (problem.expand_support law) (problem.expand_moments law) response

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

/-- Try to attain a proposed objective value by solving the evidence on
the cells that individually have that value. Failure here only leads to
the complete optimizer. -/
private def tryEndpoint [DecidableEq A] (problem : PartialMomentProblem A) (response : A → Int)
    (value : SignedRatio) :
    Option {law : problem.CompatibleLaw //
      SignedRatio.Equiv (law.distro.rationalExpectation (integerResponse response)) value} := by
  let selected := problem.cells.filter (fun cell => decide (SignedRatio.Equiv (integerResponse response cell) value))
  if nonempty : 0 < selected.length then
    let p : PartialMomentProblem A :=
      { problem with cells := selected, nonempty := nonempty, distinct := problem.distinct.filter _ }
    match p.solvePruned with
    | .infeasible _ => exact none
    | .feasible candidate =>
      have support : candidate.distro.AlmostSurely (fun cell => cell ∈ problem.cells) :=
        fun atom listed weight => (List.mem_filter.mp (candidate.support atom listed weight)).1
      have equal : candidate.distro.AlmostSurely
          (fun cell => SignedRatio.Equiv (integerResponse response cell) value) :=
        fun atom listed weight => of_decide_eq_true
          (List.mem_filter.mp (candidate.support atom listed weight)).2
      have lower := candidate.distro.rationalExpectation_mono (fun _ => value) (integerResponse response)
        (fun atom listed weight => (SignedRatio.le_congr (SignedRatio.equiv_refl _)
          (equal atom listed weight)).mpr (SignedRatio.le_refl _))
      have upper := candidate.distro.rationalExpectation_mono (integerResponse response) (fun _ => value)
        (fun atom listed weight => (SignedRatio.le_congr (equal atom listed weight)
          (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl _))
      have constant := candidate.distro.rationalExpectation_constant value
      have attained := SignedRatio.equiv_of_le_of_le
        ((SignedRatio.le_congr (SignedRatio.equiv_refl _) constant).mp upper)
        ((SignedRatio.le_congr constant (SignedRatio.equiv_refl _)).mp lower)
      exact some ⟨problem.completeLaw candidate.distro support candidate.moments,
        SignedRatio.equiv_trans
          (problem.completeLaw_expectation candidate.distro support candidate.moments response) attained⟩
  else exact none

private def tryCellExtrema [DecidableEq A] (problem : PartialMomentProblem A) (response : A → Int) :
    Option (problem.SharpBounds response) := do
  let first := integerResponse response (problem.cells[0]'(problem.nonempty))
  let values := problem.cells.map (integerResponse response)
  let lower := SignedRatio.selectMin first values
  let upper := SignedRatio.selectMax first values
  let lo ← problem.tryEndpoint response lower
  let hi ← problem.tryEndpoint response upper
  return ⟨lower, upper, lo.val, hi.val, lo.property, hi.property, fun μ support _ => by
    have atomValue (cell : A) (listed : cell ∈ problem.cells) :
        integerResponse response cell ∈ first :: values :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem listed)
    have above := μ.rationalExpectation_mono (fun _ => lower) (integerResponse response)
      (fun atom listed weight => SignedRatio.selectMin_bounds _ _ _ (atomValue _ (support atom listed weight)))
    have below := μ.rationalExpectation_mono (integerResponse response) (fun _ => upper)
      (fun atom listed weight => SignedRatio.selectMax_bounds _ _ _ (atomValue _ (support atom listed weight)))
    exact ⟨(SignedRatio.le_congr (μ.rationalExpectation_constant _) (SignedRatio.equiv_refl _)).mp above,
      (SignedRatio.le_congr (SignedRatio.equiv_refl _) (μ.rationalExpectation_constant _)).mp below⟩⟩

/-- Attained sharp bounds in the original feasible class. -/
def boundsZeroSupport [DecidableEq A] (problem : PartialMomentProblem A) (response : A → Int) :
    ZeroSupportResult problem (problem.SharpBounds response) :=
  let outcome : problem.reduced.BoundResult response := match problem.reduced.tryCellExtrema response with
    | some sharp => .bounded sharp
    | none => problem.reduced.solveBounds response
  match outcome with
  | .infeasible certificate => .error (problem.excludes certificate)
  | .bounded sharp => .ok
    ⟨sharp.lower, sharp.upper, problem.expand sharp.lowerLaw, problem.expand sharp.upperLaw,
      SignedRatio.equiv_trans (problem.expand_expectation sharp.lowerLaw response) sharp.lower_attained,
      SignedRatio.equiv_trans (problem.expand_expectation sharp.upperLaw response) sharp.upper_attained,
      fun μ support moments =>
        sharp.bounds μ (problem.reduced_support μ support moments)
          (fun row member => moments row (problem.reduced_intervals ▸ member))⟩

end Thesis.Probability.Distros.PartialMomentProblem
