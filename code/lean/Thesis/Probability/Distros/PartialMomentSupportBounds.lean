import Thesis.Probability.Distros.PartialMomentSupportFaces
import Thesis.Probability.Distros.RationalSupportBoundary

namespace Thesis.Probability.Distros.PartialMomentProblem

open RationalLinear

/-!
# One finite catalogue attains all linear extrema for exact moments

For a feasible starting vector, take the catalogue representative of its
positive support. If its objective is at least as large, it already gives
a bound. Otherwise, move away from it to the first support boundary. The
new vector keeps all fixed moments, improves the objective, and has
strictly fewer positive coordinates. Induction supplies a catalogue entry
with at least the starting objective. Negating the objective gives the
dual bound using the same catalogue.

The exactness condition on the moments matters: a strict interval can
stop the movement at a moment boundary before the support shrinks.
-/

variable (problem : PartialMomentProblem A)

def HasExactMoments : Prop :=
  ∀ constraint ∈ problem.intervals, SignedRatio.Equiv constraint.lower constraint.upper

private def positiveCount (values : Fin n → SignedRatio) : Nat :=
  ((List.finRange n).filter (positiveMask values)).length

private theorem positiveCount_lt {old moved : Fin n → SignedRatio} (valid : Simplex old)
    (zeros : ∀ i, (old i).num = 0 → (moved i).num = 0)
    (drops : ∃ i, 0 < (old i).num ∧ (moved i).num = 0) :
    positiveCount moved < positiveCount old := by
  rcases drops with ⟨i, before, after⟩
  have stays (i : Fin n) : (positiveMask moved i && positiveMask old i) = positiveMask moved i := by
    cases active : positiveMask moved i with
    | false => rfl
    | true =>
      change decide (0 < (moved i).num) = true at active
      have positive := of_decide_eq_true active
      have oldNonnegative := valid.1 i
      change 0 ≤ (old i).num at oldNonnegative
      have oldNonzero : (old i).num ≠ 0 := fun oldZero => (Int.ne_of_gt positive) (zeros i oldZero)
      have oldPositive : 0 < (old i).num := Int.lt_of_not_ge fun nonpositive =>
        oldNonzero (Int.le_antisymm nonpositive oldNonnegative)
      have oldActive : positiveMask old i = true := decide_eq_true oldPositive
      rw [oldActive]
      rfl
  have oldMember : i ∈ (List.finRange n).filter (positiveMask old) :=
    List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true before⟩
  have newInactive : positiveMask moved i = false := by
    change decide (0 < (moved i).num) = false
    rw [after]
    rfl
  have smaller := AffineSupportReduction.filter_length_lt_of_rejected
    ((List.finRange n).filter (positiveMask old)) (positiveMask moved) i oldMember newInactive
  rw [List.filter_filter, funext stays] at smaller
  exact smaller

private theorem dot_eq_target (exactMoments : problem.HasExactMoments)
    {values : Fin problem.cells.length → SignedRatio} (valid : problem.VectorHolds values)
    (constraint : MomentInterval A) (listed : constraint ∈ problem.intervals) :
    SignedRatio.Equiv (dot problem.cells.length (constraint.coefficients problem.cells problem.default) values)
      constraint.lower := by
  have bounds := valid.2 constraint listed
  exact SignedRatio.equiv_of_le_of_le
    ((SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm (exactMoments constraint listed))).mp bounds.2)
    bounds.1

private theorem improvingSupport (exactMoments : problem.HasExactMoments)
    {values reference : Fin problem.cells.length → SignedRatio}
    (valid : problem.VectorHolds values) (referenceValid : problem.VectorHolds reference)
    (zeros : ∀ i, (values i).num = 0 → (reference i).num = 0)
    (coefficients : Fin problem.cells.length → Int)
    (worse : ¬ SignedRatio.LE (dot problem.cells.length coefficients values)
      (dot problem.cells.length coefficients reference)) :
    ∃ moved, problem.VectorHolds moved ∧ positiveCount moved < positiveCount values ∧
      SignedRatio.LE (dot problem.cells.length coefficients values) (dot problem.cells.length coefficients moved) := by
  let matrix : IntegerLinearAlgebra.Matrix problem.intervals.length problem.cells.length :=
    fun row => (problem.intervals.get row).coefficients problem.cells problem.default
  have moments (row : Fin problem.intervals.length) :
      SignedRatio.Equiv (dot problem.cells.length (matrix row) values) (dot problem.cells.length (matrix row) reference) := by
    have listed := List.getElem_mem (l := problem.intervals) row.isLt
    exact SignedRatio.equiv_trans (problem.dot_eq_target exactMoments valid _ listed)
      (SignedRatio.equiv_symm (problem.dot_eq_target exactMoments referenceValid _ listed))
  rcases RationalLinear.moveAway matrix values reference valid.1 referenceValid.1 moments zeros coefficients worse with
    ⟨moved, simplex, preservations, oldZeros, drops, better⟩
  refine ⟨moved, ⟨simplex, ?_⟩, positiveCount_lt valid.1 oldZeros drops, better⟩
  intro constraint listed
  obtain ⟨index, bounded, equal⟩ := List.getElem_of_mem listed
  have retained := preservations ⟨index, bounded⟩
  change SignedRatio.Equiv
    (dot problem.cells.length (problem.intervals[index].coefficients problem.cells problem.default) moved)
    (dot problem.cells.length (problem.intervals[index].coefficients problem.cells problem.default) values) at retained
  rw [equal] at retained
  have original := valid.2 constraint listed
  exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) retained).mpr original.1,
    (SignedRatio.le_congr retained (SignedRatio.equiv_refl _)).mpr original.2⟩

/-- The catalogue is objective-independent. Every feasible vector is
dominated along an arbitrary integer linear response by a listed point. -/
theorem supportPoints_upper (exactMoments : problem.HasExactMoments)
    (coefficients : Fin problem.cells.length → Int) (values : Fin problem.cells.length → SignedRatio)
    (valid : problem.VectorHolds values) :
    ∃ candidate ∈ problem.supportPoints, SignedRatio.LE
      (dot problem.cells.length coefficients values) (dot problem.cells.length coefficients candidate.2.values) := by
  suffices descend : ∀ count, ∀ point, problem.VectorHolds point → positiveCount point = count →
      ∃ candidate ∈ problem.supportPoints, SignedRatio.LE
        (dot problem.cells.length coefficients point) (dot problem.cells.length coefficients candidate.2.values) from
    descend (positiveCount values) values valid rfl
  intro count
  induction count using Nat.strongRecOn with
  | ind count ih =>
    intro point feasible size
    obtain ⟨candidate, listed⟩ := problem.supportPoints_at_values point feasible
    by_cases bounded : SignedRatio.LE (dot problem.cells.length coefficients point)
        (dot problem.cells.length coefficients candidate.values)
    · exact ⟨⟨positiveMask point, candidate⟩, listed, bounded⟩
    · have zeros (index : Fin problem.cells.length) (oldZero : (point index).num = 0) :
          (candidate.values index).num = 0 := by
        apply candidate.zeroOutside
        change decide (0 < (point index).num) = false
        rw [oldZero]
        rfl
      obtain ⟨moved, movedFeasible, fewer, improves⟩ :=
        problem.improvingSupport exactMoments feasible candidate.feasible zeros coefficients bounded
      rw [size] at fewer
      obtain ⟨best, found, covers⟩ := ih (positiveCount moved) fewer moved movedFeasible rfl
      exact ⟨best, found, SignedRatio.le_trans improves covers⟩

/-- The same finite family dominates in the other direction. -/
theorem supportPoints_lower (exactMoments : problem.HasExactMoments)
    (coefficients : Fin problem.cells.length → Int) (values : Fin problem.cells.length → SignedRatio)
    (valid : problem.VectorHolds values) :
    ∃ candidate ∈ problem.supportPoints, SignedRatio.LE
      (dot problem.cells.length coefficients candidate.2.values) (dot problem.cells.length coefficients values) := by
  obtain ⟨candidate, listed, bound⟩ := problem.supportPoints_upper exactMoments (fun i => -coefficients i) values valid
  exact ⟨candidate, listed, (SignedRatio.neg_le_neg_iff _ _).mp
    ((SignedRatio.le_congr (dot_neg_coefficients _ coefficients values)
      (dot_neg_coefficients _ coefficients candidate.2.values)).mp bound)⟩


/-- The finite rational response of a coordinate vector, before clearing
the response coefficients. Other districts generally give rational
rather than integer coefficients when held fixed. -/
def rationalObjective (coefficients values : Fin n → SignedRatio) : SignedRatio :=
  SignedRatio.listSum ((List.finRange n).map (fun index => SignedRatio.mul (coefficients index) (values index)))

/-- Evaluating a rational score agrees with the integer dot product
after dividing by the positive denominator-clearing factor. -/
theorem rationalObjective_cleared (coefficients values : Fin n → SignedRatio)
    (cleared : FiniteDenominatorClearing.Cleared coefficients) :
    SignedRatio.Equiv (rationalObjective coefficients values)
      (SignedRatio.mul ⟨1, cleared.denominator, cleared.positive⟩ (dot n cleared.numerator values)) := by
  let scale : SignedRatio := ⟨1, cleared.denominator, cleared.positive⟩
  let terms := fun index => SignedRatio.scaleInt (cleared.numerator index) (values index)
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr _ _
    (fun index => SignedRatio.mul scale (terms index)) ?_) ?_
  · intro i
    refine SignedRatio.equiv_trans
      (SignedRatio.mul_congr (SignedRatio.equiv_symm (cleared.represents i)) (SignedRatio.equiv_refl _)) ?_
    simp only [SignedRatio.Equiv, SignedRatio.mul, terms, scale, SignedRatio.scaleInt, Nat.one_mul,
      Int.one_mul, Int.natCast_mul]
  · refine SignedRatio.equiv_trans ?_
      (SignedRatio.mul_congr (SignedRatio.equiv_refl scale) (SignedRatio.equiv_symm (dot_sum n cleared.numerator values)))
    simpa only [List.map_map, Function.comp_def] using
      (SignedRatio.equiv_symm (SignedRatio.mul_listSum scale ((List.finRange n).map terms)))

/-- Clearing rational response coefficients leaves the same finite
catalogue and preserves the upper comparison. -/
theorem supportPoints_rational_upper (exactMoments : problem.HasExactMoments)
    (coefficients values : Fin problem.cells.length → SignedRatio) (valid : problem.VectorHolds values) :
    ∃ candidate ∈ problem.supportPoints, SignedRatio.LE
      (rationalObjective coefficients values) (rationalObjective coefficients candidate.2.values) := by
  let cleared := FiniteDenominatorClearing.clear coefficients
  obtain ⟨candidate, listed, order⟩ := problem.supportPoints_upper exactMoments cleared.numerator values valid
  exact ⟨candidate, listed, (SignedRatio.le_congr (rationalObjective_cleared coefficients values cleared)
    (rationalObjective_cleared coefficients candidate.2.values cleared)).mpr
      (SignedRatio.mul_le_mul_nonnegative (factor := ⟨1, cleared.denominator, cleared.positive⟩)
        (Int.le_of_lt Int.zero_lt_one) order)⟩

/-- The lower comparison uses the same positive clearing factor. -/
theorem supportPoints_rational_lower (exactMoments : problem.HasExactMoments)
    (coefficients values : Fin problem.cells.length → SignedRatio) (valid : problem.VectorHolds values) :
    ∃ candidate ∈ problem.supportPoints, SignedRatio.LE
      (rationalObjective coefficients candidate.2.values) (rationalObjective coefficients values) := by
  let cleared := FiniteDenominatorClearing.clear coefficients
  obtain ⟨candidate, listed, order⟩ := problem.supportPoints_lower exactMoments cleared.numerator values valid
  exact ⟨candidate, listed, (SignedRatio.le_congr (rationalObjective_cleared coefficients candidate.2.values cleared)
    (rationalObjective_cleared coefficients values cleared)).mpr
      (SignedRatio.mul_le_mul_nonnegative (factor := ⟨1, cleared.denominator, cleared.positive⟩)
        (Int.le_of_lt Int.zero_lt_one) order)⟩

end Thesis.Probability.Distros.PartialMomentProblem
