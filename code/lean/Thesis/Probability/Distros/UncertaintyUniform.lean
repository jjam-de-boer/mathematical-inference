import Thesis.Probability.Distros.ProbabilityVectorCounts
import Thesis.Probability.ExactLogRoots

/-!
Derive uniform-choice algebra from the uncertainty grouping requirement.

A compound choice with equally likely outer and conditional alternatives
refines to a uniform product vector. Grouping and rational normalization
therefore prove product additivity for any admissible uncertainty measure.
Applying it to the certain one-alternative choice forces zero uncertainty;
iteration yields the natural-power law, including exponent zero. These
results do not assume the logarithm formula for an arbitrary measure and
supply its input to the later uniform uniqueness argument.
-/

namespace Thesis.Probability.UncertaintyMeasure
open ProbabilityVector

/-- Uniform product additivity follows from the grouping axiom. No
logarithmic formula for uniform uncertainty is used in this argument. -/
theorem uniform_mul (measure : UncertaintyMeasure) (m n : Nat) (hm : 0 < m) (hn : 0 < n) :
    ExactLog.Equiv (measure.value (uniform (m * n) (Nat.mul_pos hm hn)))
      (ExactLog.add (measure.value (uniform m hm)) (measure.value (uniform n hn))) := by
  let choice : Compound := ⟨List.replicate m (⟨1, m, hm⟩, uniform n hn), by
    simpa only [List.map_replicate] using (uniform m hm).normalized⟩
  have outer : choice.outer = uniform m hm := by
    apply ProbabilityVector.ext
    simp only [Compound.outer, choice, uniform, List.map_replicate]
  have refined : choice.refined = uniform (m * n) (Nat.mul_pos hm hn) := by
    apply ProbabilityVector.ext
    simp only [Compound.refined, choice, uniform, List.flatMap_replicate,
      List.map_replicate, List.flatten_replicate_replicate, QProb.mul, Nat.one_mul]
  have grouped := measure.grouping choice
  rw [outer, refined] at grouped
  have constant := ExactLog.scaleRatio_weight_congr (uniform m hm).normalized (measure.value (uniform n hn))
  rw [ExactLog.scaleRatio_one] at constant
  have weighted := ExactLog.equiv_trans
    (ExactLog.listSum_scaleRatio_weights (uniform m hm).masses (measure.value (uniform n hn))) constant
  have matching : ExactLog.Equiv (ExactLog.listSum (choice.branches.map
      (fun branch => ExactLog.scaleRatio branch.1 (measure.value branch.2)))) (measure.value (uniform n hn)) := by
    simpa only [choice, uniform, List.map_replicate] using weighted
  exact ExactLog.equiv_trans grouped (ExactLog.add_congr (ExactLog.equiv_refl _) matching)

/-- Certainty has zero uncertainty, derived rather than added as an axiom. -/
theorem uniform_one (measure : UncertaintyMeasure) :
    ExactLog.Equiv (measure.value (uniform 1 (by decide))) ExactLog.zero := by
  let x := measure.value (uniform 1 (by decide))
  have doubled : ExactLog.Equiv x (ExactLog.add x x) := measure.uniform_mul 1 1 (by decide) (by decide)
  have compared : ExactLog.Equiv (ExactLog.add x x) (ExactLog.add ExactLog.zero x) := by
    rw [ExactLog.zero_add]
    exact ExactLog.equiv_symm doubled
  have bounds := (ExactLog.equiv_iff_le _ _).mp compared
  exact (ExactLog.equiv_iff_le _ _).mpr
    ⟨(ExactLog.add_le_add_right_iff x ExactLog.zero x).mp bounds.1,
      (ExactLog.add_le_add_right_iff ExactLog.zero x x).mp bounds.2⟩

/-- The sure branch is paired with an impossible branch. The latter can
carry any normalized row, because its weight in the grouping rule is zero. -/
private def nullChoice (leading : Bool) (impossible certain : ProbabilityVector) : Compound where
  branches := if leading then [(QProb.zero, impossible), (QProb.one, certain)]
    else [(QProb.one, certain), (QProb.zero, impossible)]
  normalized := by
    cases leading
    · exact (by decide : QProb.Equiv (QProb.listSum [QProb.one, QProb.zero]) QProb.one)
    · exact (by decide : QProb.Equiv (QProb.listSum [QProb.zero, QProb.one]) QProb.one)

/-- The two-label law in which one label is certain and one is impossible. -/
def certainWithNull (leading : Bool) : ProbabilityVector :=
  (nullChoice leading (uniform 1 (by decide)) (uniform 1 (by decide))).outer

private theorem nullChoice_value (measure : UncertaintyMeasure) (leading : Bool)
    (impossible certain : ProbabilityVector) :
    ExactLog.Equiv (measure.value (nullChoice leading impossible certain).refined)
      (ExactLog.add (measure.value (certainWithNull leading)) (measure.value certain)) := by
  have outer : (nullChoice leading impossible certain).outer = certainWithNull leading := by
    cases leading <;> rfl
  rw [← outer]
  refine ExactLog.equiv_trans (measure.grouping (nullChoice leading impossible certain))
    (ExactLog.add_congr (ExactLog.equiv_refl _) ?_)
  have zero := ExactLog.scaleRatio_zero_weight (measure.value impossible)
  cases leading
  · simp only [nullChoice, Bool.false_eq_true, if_false, List.map_cons, List.map_nil,
      ExactLog.listSum, ExactLog.scaleRatio_one, ExactLog.add_zero]
    simpa only [ExactLog.add_zero] using ExactLog.add_congr (ExactLog.equiv_refl _) zero
  · simp only [nullChoice, if_true, List.map_cons, List.map_nil, ExactLog.listSum,
      ExactLog.scaleRatio_one, ExactLog.add_zero]
    simpa only [ExactLog.zero_add] using ExactLog.add_congr zero (ExactLog.equiv_refl _)

/-- Splitting the impossible branch or the certain branch yields the same
ordered three-label law. Cancelling their common cost forces the two-label
law to have zero uncertainty in either order. -/
theorem certainWithNull_zero (measure : UncertaintyMeasure) (leading : Bool) :
    ExactLog.Equiv (measure.value (certainWithNull leading)) ExactLog.zero := by
  let sure := uniform 1 (by decide)
  let withNull := certainWithNull leading
  let splitNull := nullChoice leading withNull sure
  let splitSure := nullChoice leading sure withNull
  have same : SameMasses splitNull.refined.masses splitSure.refined.masses := by cases leading <;> decide
  have grouped := ExactLog.equiv_trans (ExactLog.equiv_symm (measure.nullChoice_value leading withNull sure))
    (ExactLog.equiv_trans (measure.representation _ _ same) (measure.nullChoice_value leading sure withNull))
  have neutral := ExactLog.add_congr (ExactLog.equiv_refl (measure.value withNull)) measure.uniform_one
  rw [ExactLog.add_zero] at neutral
  have doubled := ExactLog.equiv_trans (ExactLog.equiv_symm neutral) grouped
  have compared : ExactLog.Equiv
      (ExactLog.add (measure.value withNull) (measure.value withNull))
      (ExactLog.add ExactLog.zero (measure.value withNull)) := by
    rw [ExactLog.zero_add]
    exact ExactLog.equiv_symm doubled
  have bounds := (ExactLog.equiv_iff_le _ _).mp compared
  exact (ExactLog.equiv_iff_le _ _).mpr
    ⟨(ExactLog.add_le_add_right_iff _ _ _).mp bounds.1,
      (ExactLog.add_le_add_right_iff _ _ _).mp bounds.2⟩

theorem null_certain (measure : UncertaintyMeasure) :
    ExactLog.Equiv (measure.value (uniform 1 (by decide)).addNull) ExactLog.zero :=
  measure.certainWithNull_zero true

/-- An outcome with no tickets adds no uncertainty. This follows from
grouping with zero-weight branches and the derived value of certainty. -/
theorem null (measure : UncertaintyMeasure) (vector : ProbabilityVector) :
    ExactLog.Equiv (measure.value vector.addNull) (measure.value vector) := by
  let choice := nullChoice true (uniform 1 (by decide)) vector
  have same : SameMasses vector.addNull.masses choice.refined.masses := by
    simp only [choice, nullChoice, if_true, Compound.refined, ProbabilityVector.addNull, uniform,
      List.replicate_succ, List.replicate_zero, List.flatMap_cons, List.flatMap_nil,
      List.map_cons, List.map_nil, List.append_nil, List.cons_append, List.nil_append]
    refine ⟨by decide, ?_⟩
    generalize vector.masses = masses
    induction masses with
    | nil => trivial
    | cons mass tail ih => exact ⟨QProb.equiv_symm (QProb.one_mul mass), ih⟩
  refine ExactLog.equiv_trans (measure.representation _ _ same)
    (ExactLog.equiv_trans (measure.nullChoice_value true _ _) ?_)
  simpa only [ExactLog.zero_add] using
    (ExactLog.add_congr measure.null_certain (ExactLog.equiv_refl (measure.value vector)))

private theorem scale_succ (x : ExactLog) (n : Nat) :
    ExactLog.Equiv (ExactLog.add (ExactLog.scaleNat n x) x) (ExactLog.scaleNat (n + 1) x) := by
  have roots := ExactLog.root_add_equiv (x.argument.pow n) x.argument x.degree x.degree_pos
  have power : PositiveRatio.mul (x.argument.pow n) x.argument = x.argument.pow (n + 1) := by
    rw [PositiveRatio.pow_add, PositiveRatio.pow_one]
  rw [power] at roots
  exact roots

/-- Repeated uniform choices give the natural power law needed by the
number-theoretic uniqueness argument. The exponent may be zero. -/
theorem uniform_pow (measure : UncertaintyMeasure) (n k : Nat) (positive : 0 < n) :
    ExactLog.Equiv (measure.value (uniform (n ^ k) (Nat.pow_pos positive)))
      (ExactLog.scaleNat k (measure.value (uniform n positive))) := by
  induction k with
  | zero => exact ExactLog.equiv_trans measure.uniform_one (ExactLog.equiv_symm (ExactLog.scaleNat_zero _))
  | succ k ih =>
      have product : ExactLog.Equiv (measure.value (uniform (n ^ (k + 1)) (Nat.pow_pos positive)))
          (ExactLog.add (measure.value (uniform (n ^ k) (Nat.pow_pos positive))) (measure.value (uniform n positive))) := by
        simpa only [Nat.pow_succ] using measure.uniform_mul (n ^ k) n (Nat.pow_pos positive) positive
      exact ExactLog.equiv_trans product
        (ExactLog.equiv_trans (ExactLog.add_congr ih (ExactLog.equiv_refl _)) (scale_succ _ k))

end Thesis.Probability.UncertaintyMeasure
