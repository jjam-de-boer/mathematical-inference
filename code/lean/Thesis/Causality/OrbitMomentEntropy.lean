import Thesis.Causality.OrbitQuotientEntropy
import Thesis.Probability.Distros.EntropyMomentConvex

/-!
# Exact moment constraints on orbit probabilities

If a moment response is constant on every orbit, its reduced response
is obtained by evaluating one representative. The same interval
bounds apply. No group enumeration is needed to form this reduced row.
A forced-zero orbit can be expressed by a zero upper bound on its
indicator response, and the lift then gives zero at every state there.

The two optimization directions preserve the best value. Compression
can improve a feasible law's objective by symmetrizing it, while
lifting any reduced feasible law achieves exactly its reduced
objective. The statements compare all upper bounds and transfer finite
optimality gaps, so attaining a rational optimizer is unnecessary.
-/

namespace Thesis.Causality.FiniteSymmetry.OrbitQuotient

open Probability Probability.Distros

variable {G : Group} {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

/-- Every original moment observable is constant along the action.
This hypothesis permits the direct representative formula for the
reduced coefficients, including rows that enforce zero orbit mass. -/
def InvariantMoments (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A) : Prop :=
  ∀ row ∈ problem.intervals, ∀ g value, row.response (quotient.action.act g value) = row.response value

private def reduceRow (quotient : OrbitQuotient G A B) (row : MomentInterval A) : MomentInterval B :=
  ⟨row.response ∘ quotient.representative, row.lower, row.upper⟩

/-- Replace the states by orbit labels and evaluate each invariant
response once on each orbit. Interval endpoints are retained exactly. -/
def reduceProblem (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A) :
    PartialMomentProblem B where
  cells := quotient.target.cells
  default := quotient.label problem.default
  nonempty := List.length_pos_of_mem (quotient.targetComplete (quotient.label problem.default))
  distinct := quotient.target.distinct
  intervals := problem.intervals.map quotient.reduceRow

omit [DecidableEq B] in
private theorem row_mean_lift (quotient : OrbitQuotient G A B) (row : MomentInterval A) (law : Distro B)
    (fixed : ∀ g value, row.response (quotient.action.act g value) = row.response value) :
    SignedRatio.Equiv (row.mean (quotient.lift law)) ((quotient.reduceRow row).mean law) := by
  let score : A → SignedRatio := fun value => ⟨row.response value, 1, Nat.zero_lt_one⟩
  unfold MomentInterval.mean lift
  refine SignedRatio.equiv_trans (quotient.action.average_rationalExpectation (law.map quotient.representative)
    score (fun g value => by
      change SignedRatio.Equiv ⟨row.response (quotient.action.act g value), 1, _⟩ ⟨row.response value, 1, _⟩
      rw [fixed g value]
      exact SignedRatio.equiv_refl _)) ?_
  rw [Distro.rationalExpectation_map]
  exact SignedRatio.equiv_refl _

omit [DecidableEq B] in
private theorem row_mean_compress (quotient : OrbitQuotient G A B) (row : MomentInterval A) (law : Distro A)
    (fixed : ∀ g value, row.response (quotient.action.act g value) = row.response value) :
    SignedRatio.Equiv ((quotient.reduceRow row).mean (quotient.compress law)) (row.mean law) := by
  unfold MomentInterval.mean compress
  rw [Distro.rationalExpectation_map]
  apply law.rationalExpectation_congr
  intro value
  have same := (quotient.sameOrbit (quotient.representative (quotient.label value)) value).mp
    (quotient.covers (quotient.label value)).symm
  obtain ⟨g, reached⟩ := (quotient.action.orbitEvent_true_iff ..).mp same
  have equal := fixed g (quotient.representative (quotient.label value))
  rw [reached] at equal
  unfold reduceRow
  change SignedRatio.Equiv ⟨row.response (quotient.representative (quotient.label value)), 1, _⟩
    ⟨row.response value, 1, _⟩
  rw [equal]
  exact SignedRatio.equiv_refl _

private theorem holds_mean_iff {X : Type _} {Y : Type _} (row : MomentInterval X) (other : MomentInterval Y)
    (left : Distro X) (right : Distro Y) (lower : row.lower = other.lower) (upper : row.upper = other.upper)
    (mean : SignedRatio.Equiv (row.mean left) (other.mean right)) :
    row.LawHolds left ↔ other.LawHolds right := by
  unfold MomentInterval.LawHolds
  rw [lower, upper]
  exact and_congr (SignedRatio.le_congr (SignedRatio.equiv_refl _) mean)
    (SignedRatio.le_congr mean (SignedRatio.equiv_refl _))

/-- Every feasible microstate law compresses to an exactly feasible
reduced law, even when some original cells are null. -/
theorem compress_admissible (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (invariant : quotient.InvariantMoments problem) (law : Distro A) (valid : problem.Admissible law) :
    (quotient.reduceProblem problem).Admissible (quotient.compress law) := by
  refine ⟨quotient.targetSupport _, ?_⟩
  intro row listed
  rcases List.mem_map.mp listed with ⟨original, member, rfl⟩
  exact (holds_mean_iff (quotient.reduceRow original) original (quotient.compress law) law rfl rfl
    (quotient.row_mean_compress original law (invariant original member))).mpr (valid.2 original member)

/-- Uniform lifting recovers exact feasibility on the declared microstate
domain. Explicit zero-mass constraints remain among the original rows. -/
theorem lift_admissible (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells) (invariant : quotient.InvariantMoments problem)
    (law : Distro B) (valid : (quotient.reduceProblem problem).Admissible law) :
    problem.Admissible (quotient.lift law) := by
  refine ⟨fun atom _ _ => complete atom.1, ?_⟩
  intro row listed
  exact (holds_mean_iff row (quotient.reduceRow row) (quotient.lift law) law rfl rfl
    (quotient.row_mean_lift row law (invariant row listed))).mpr
    (valid.2 (quotient.reduceRow row) (List.mem_map_of_mem listed))

/-- Equality of the sets of global upper bounds expresses equality of
optimal values even when the real optimum has no rational feasible law. -/
theorem upperBound_iff (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells) (invariant : quotient.InvariantMoments problem)
    (upper : ExactLog) :
    (∀ law, problem.Admissible law → ExactLog.LE (law.entropy quotient.source (quotient.sourceSupport law)) upper) ↔
    (∀ law, (quotient.reduceProblem problem).Admissible law → ExactLog.LE (quotient.entropyObjective law) upper) := by
  constructor
  · intro bound law valid
    exact (ExactLog.le_congr (quotient.entropy_lift law) (ExactLog.equiv_refl _)).mp
      (bound (quotient.lift law) (quotient.lift_admissible problem complete invariant law valid))
  · intro bound law valid
    exact ExactLog.le_trans (quotient.entropy_le_compress_objective law)
      (bound (quotient.compress law) (quotient.compress_admissible problem invariant law valid))

/-- A reduced exactly feasible solution and its global objective gap
lift to a feasible original solution with the very same gap. -/
theorem lift_gap (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells) (invariant : quotient.InvariantMoments problem)
    (law : Distro B) (valid : (quotient.reduceProblem problem).Admissible law) (error : ExactLog)
    (bound : ∀ other, (quotient.reduceProblem problem).Admissible other →
      ExactLog.LE (quotient.entropyObjective other) (ExactLog.add (quotient.entropyObjective law) error)) :
    problem.Admissible (quotient.lift law) ∧
      ∀ other, problem.Admissible other → ExactLog.LE (other.entropy quotient.source (quotient.sourceSupport other))
        (ExactLog.add ((quotient.lift law).entropy quotient.source (quotient.sourceSupport _)) error) := by
  refine ⟨quotient.lift_admissible problem complete invariant law valid, ?_⟩
  have original := (quotient.upperBound_iff problem complete invariant _).mpr bound
  intro other compatible
  exact (ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.add_congr (ExactLog.equiv_symm (quotient.entropy_lift law)) (ExactLog.equiv_refl _))).mp
    (original other compatible)

/-- Compression preserves a certified near-optimality gap and may
increase the witness objective by resolving asymmetry within its orbits. -/
theorem compress_gap (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells) (invariant : quotient.InvariantMoments problem)
    (law : Distro A) (valid : problem.Admissible law) (error : ExactLog)
    (bound : ∀ other, problem.Admissible other → ExactLog.LE (other.entropy quotient.source (quotient.sourceSupport other))
      (ExactLog.add (law.entropy quotient.source (quotient.sourceSupport law)) error)) :
    (quotient.reduceProblem problem).Admissible (quotient.compress law) ∧
      ∀ other, (quotient.reduceProblem problem).Admissible other → ExactLog.LE (quotient.entropyObjective other)
        (ExactLog.add (quotient.entropyObjective (quotient.compress law)) error) := by
  refine ⟨quotient.compress_admissible problem invariant law valid, ?_⟩
  have reduced := (quotient.upperBound_iff problem complete invariant _).mp bound
  intro other compatible
  exact ExactLog.le_trans (reduced other compatible)
    ((ExactLog.add_le_add_right_iff _ _ _).mpr (quotient.entropy_le_compress_objective law))

private def averagedRow (quotient : OrbitQuotient G A B) (row : MomentInterval A) : MomentInterval B :=
  ⟨quotient.action.sumIntegerScore row.response ∘ quotient.representative,
    SignedRatio.scaleNat G.order row.lower, SignedRatio.scaleNat G.order row.upper⟩

/-- In the general stable-class case a row may move to another row
under the action. Evaluate each original constraint on the uniform
orbit lift. Clearing the common group-order denominator gives integer
coefficients and scaled rational endpoints for every original row. -/
def averagedProblem (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A) :
    PartialMomentProblem B :=
  { quotient.reduceProblem problem with intervals := problem.intervals.map quotient.averagedRow }

private theorem scale_order {size : Nat} (positive : 0 < size) (left right : SignedRatio) :
    SignedRatio.LE (SignedRatio.scaleNat size left) (SignedRatio.scaleNat size right) ↔ SignedRatio.LE left right := by
  have sizePositive : (0 : Int) < (size : Int) := Int.ofNat_lt.mpr positive
  unfold SignedRatio.LE SignedRatio.Nonnegative SignedRatio.sub SignedRatio.add SignedRatio.neg SignedRatio.scaleNat
  change 0 ≤ ((size : Int) * right.num) * (left.den : Int) +
    -((size : Int) * left.num) * (right.den : Int) ↔
      0 ≤ right.num * (left.den : Int) + (-left.num) * (right.den : Int)
  have factor : ((size : Int) * right.num) * (left.den : Int) + -((size : Int) * left.num) * (right.den : Int) =
      (right.num * (left.den : Int) + (-left.num) * (right.den : Int)) * (size : Int) := by
    simp only [Int.add_mul, Int.neg_mul, Int.mul_neg]
    ac_rfl
  rw [factor]
  exact Int.mul_nonneg_iff_of_pos_right sizePositive

omit [DecidableEq B] in
private theorem averagedRow_holds (quotient : OrbitQuotient G A B) (row : MomentInterval A) (law : Distro B) :
    (quotient.averagedRow row).LawHolds law ↔ row.LawHolds (quotient.lift law) := by
  have evaluated : SignedRatio.Equiv ((quotient.averagedRow row).mean law)
      (SignedRatio.scaleNat G.order (row.mean (quotient.lift law))) := by
    have summed := quotient.action.rationalExpectation_sumIntegerScore (law.map quotient.representative) row.response
    rw [Distro.rationalExpectation_map] at summed
    exact summed
  unfold MomentInterval.LawHolds
  exact and_congr
    ((SignedRatio.le_congr (SignedRatio.equiv_refl _) evaluated).trans
      (scale_order G.order_positive row.lower (row.mean (quotient.lift law))))
    ((SignedRatio.le_congr evaluated (SignedRatio.equiv_refl _)).trans
      (scale_order G.order_positive (row.mean (quotient.lift law)) row.upper))

/-- The averaged rows preserve exact feasibility even for constraints
which are stable only as a family. No constraint is discarded. -/
theorem averaged_admissible_iff (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells) (law : Distro B) :
    (quotient.averagedProblem problem).Admissible law ↔ problem.Admissible (quotient.lift law) := by
  constructor
  · intro valid
    exact ⟨fun atom _ _ => complete atom.1, fun row member =>
      (quotient.averagedRow_holds row law).mp (valid.2 _ (List.mem_map_of_mem member))⟩
  · intro valid
    refine ⟨quotient.targetSupport law, ?_⟩
    intro row listed
    rcases List.mem_map.mp listed with ⟨original, member, rfl⟩
    exact (quotient.averagedRow_holds original law).mpr (valid.2 original member)

/-- In a stable moment problem, the original feasible law can be
averaged before applying the explicit uniform-lift constraints. -/
theorem compress_averaged_admissible (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells)
    (stable : ∀ g law, problem.Admissible law → problem.Admissible (law.map (quotient.action.act g)))
    (law : Distro A) (valid : problem.Admissible law) :
    (quotient.averagedProblem problem).Admissible (quotient.compress law) := by
  have lawClosed {left right : Distro A} (same : left.SameLaw right) (fitted : problem.Admissible left) :
      problem.Admissible right := by
    refine ⟨fun atom _ _ => complete atom.1, ?_⟩
    intro row member
    have expected : SignedRatio.Equiv (row.mean left) (row.mean right) :=
      SignedRatio.equiv_trans (left.rationalExpectation_int row.response)
        (SignedRatio.equiv_trans (SignedMoment.toRatio_congr (same.signedExpectation row.response))
          (SignedRatio.equiv_symm (right.rationalExpectation_int row.response)))
    exact (holds_mean_iff row row left right rfl rfl expected).mp (fitted.2 row member)
  have average := quotient.action.average_in_convex_class law problem.Admissible valid
    lawClosed stable (fun p q first second left right positive =>
      problem.admissible_mixture p q first second left right positive)
  apply (quotient.averaged_admissible_iff problem complete _).mpr
  exact lawClosed (quotient.lift_compress law).symm average

/-- Full entropy optimization reduces to weighted orbit entropy for any
action-stable rational moment problem on the declared finite domain.
The equality of universal upper bounds also transfers certificates. -/
theorem averaged_upperBound_iff (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells)
    (stable : ∀ g law, problem.Admissible law → problem.Admissible (law.map (quotient.action.act g)))
    (upper : ExactLog) :
    (∀ law, problem.Admissible law → ExactLog.LE (law.entropy quotient.source (quotient.sourceSupport law)) upper) ↔
    (∀ law, (quotient.averagedProblem problem).Admissible law → ExactLog.LE (quotient.entropyObjective law) upper) := by
  constructor
  · intro bound law valid
    exact (ExactLog.le_congr (quotient.entropy_lift law) (ExactLog.equiv_refl _)).mp
      (bound (quotient.lift law) ((quotient.averaged_admissible_iff problem complete law).mp valid))
  · intro bound law valid
    exact ExactLog.le_trans (quotient.entropy_le_compress_objective law)
      (bound (quotient.compress law) (quotient.compress_averaged_admissible problem complete stable law valid))

/-- A certificate for the averaged rows lifts with the same objective
gap, including when some of those rows lie on a boundary face. -/
theorem lift_averaged_gap (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells)
    (stable : ∀ g law, problem.Admissible law → problem.Admissible (law.map (quotient.action.act g)))
    (law : Distro B) (valid : (quotient.averagedProblem problem).Admissible law) (error : ExactLog)
    (bound : ∀ other, (quotient.averagedProblem problem).Admissible other →
      ExactLog.LE (quotient.entropyObjective other) (ExactLog.add (quotient.entropyObjective law) error)) :
    problem.Admissible (quotient.lift law) ∧
      ∀ other, problem.Admissible other → ExactLog.LE (other.entropy quotient.source (quotient.sourceSupport other))
        (ExactLog.add ((quotient.lift law).entropy quotient.source (quotient.sourceSupport _)) error) := by
  refine ⟨(quotient.averaged_admissible_iff problem complete law).mp valid, ?_⟩
  have original := (quotient.averaged_upperBound_iff problem complete stable _).mpr bound
  intro other compatible
  exact (ExactLog.le_congr (ExactLog.equiv_refl _)
    (ExactLog.add_congr (ExactLog.equiv_symm (quotient.entropy_lift law)) (ExactLog.equiv_refl _))).mp
    (original other compatible)

/-- Compression also carries an original certificate to the averaged
rows. Any within-orbit entropy gain only improves the original gap. -/
theorem compress_averaged_gap (quotient : OrbitQuotient G A B) (problem : PartialMomentProblem A)
    (complete : ∀ value, value ∈ problem.cells)
    (stable : ∀ g law, problem.Admissible law → problem.Admissible (law.map (quotient.action.act g)))
    (law : Distro A) (valid : problem.Admissible law) (error : ExactLog)
    (bound : ∀ other, problem.Admissible other → ExactLog.LE (other.entropy quotient.source (quotient.sourceSupport other))
      (ExactLog.add (law.entropy quotient.source (quotient.sourceSupport law)) error)) :
    (quotient.averagedProblem problem).Admissible (quotient.compress law) ∧
      ∀ other, (quotient.averagedProblem problem).Admissible other → ExactLog.LE (quotient.entropyObjective other)
        (ExactLog.add (quotient.entropyObjective (quotient.compress law)) error) := by
  refine ⟨quotient.compress_averaged_admissible problem complete stable law valid, ?_⟩
  have reduced := (quotient.averaged_upperBound_iff problem complete stable _).mp bound
  intro other compatible
  exact ExactLog.le_trans (reduced other compatible)
    ((ExactLog.add_le_add_right_iff _ _ _).mpr (quotient.entropy_le_compress_objective law))

end Thesis.Causality.FiniteSymmetry.OrbitQuotient
