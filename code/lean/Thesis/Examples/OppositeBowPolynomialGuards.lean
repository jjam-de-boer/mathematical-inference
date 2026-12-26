import Thesis.Examples.OppositeBowPointIdentification
import Thesis.Probability.RationalPolynomialExpression
import Thesis.Probability.RationalPolynomialSign

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability RationalPolynomial

/-!
# Finite polynomial comparisons cannot classify every fixed law

Just above s = 1/16, there are arbitrarily close square and nonsquare
parameters. The outgoing BC rate approaches 5/7 from above on both
sequences. Substituting the affine observed event probabilities gives
univariate polynomials in the positive rate offset. Any finite list
has identical signs on sufficiently late members of the two sequences.

The test inputs can be arbitrary declared observed events, including
singletons. The final Boolean interpretation of the signs is unrestricted.
The exact rational square test itself can decide the family.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv

private def closeValue (m inc : Nat) (positive : 0 < m) : QProb :=
  ⟨m * m + inc, 16 * (m * m), Nat.mul_pos (by decide) (Nat.mul_pos positive positive)⟩

private theorem close_lower (m inc : Nat) (positive : 0 < m) :
    (closeValue m inc positive).den ≤ 32 * (closeValue m inc positive).num := by
  change 16 * (m * m) ≤ 32 * (m * m + inc)
  omega

private theorem close_upper (m inc : Nat) (positive : 0 < m) (bounded : inc ≤ m * m) :
    8 * (closeValue m inc positive).num ≤ (closeValue m inc positive).den := by
  change 8 * (m * m + inc) ≤ 16 * (m * m)
  omega

private def nearby (m inc : Nat) (positive : 0 < m) (bounded : inc ≤ m * m) : FamilyParameter :=
  FamilyParameter.ofSquareParameter (closeValue m inc positive) (close_lower ..) (close_upper m inc positive bounded)

private def offset (m inc : Nat) (positive : 0 < m) (bounded : inc ≤ m * m) : QProb :=
  ⟨16 * inc, 21 * (16 * (m * m) - 2 * (m * m + inc)), by
    have := Nat.mul_pos positive positive
    omega⟩

/-- At these nearby parameters the supplied BC rate is 5/7 plus a
strictly positive offset whenever inc is positive. -/
private theorem rate_offset (m inc : Nat) (positive : 0 < m) (bounded : inc ≤ m * m) :
    QProb.Equiv (nearby m inc positive bounded).andRates.outgoing
      (QProb.add ⟨5, 7, by decide⟩ (offset m inc positive bounded)) := by
  let difference := 16 * (m * m) - 2 * (m * m + inc)
  let complement := 16 * (m * m) - (m * m + inc)
  have size := Nat.mul_pos positive positive
  have numerator : 5 * (21 * difference) + (16 * inc) * 7 = 7 * (14 * complement) := by
    dsimp only [difference, complement]
    omega
  change (4 * complement) * (7 * (21 * difference)) =
    (5 * (21 * difference) + (16 * inc) * 7) * (3 * (2 * difference))
  rw [numerator]
  calc
    _ = (4 * 21) * (complement * (7 * difference)) := by ac_rfl
    _ = (14 * (3 * 2)) * (complement * (7 * difference)) := rfl
    _ = _ := by ac_rfl

private theorem offset_small (m inc bound : Nat) (positive : 0 < m) (bounded : inc ≤ m * m)
    (linear : inc ≤ 3 * m) (room : bound ≤ m) :
    bound * (offset m inc positive bounded).num < (offset m inc positive bounded).den := by
  have size := Nat.mul_pos positive positive
  change bound * (16 * inc) < 21 * (16 * (m * m) - 2 * (m * m + inc))
  have numerator : bound * inc ≤ 3 * (m * m) := by
    calc
      _ ≤ m * (3 * m) := Nat.mul_le_mul room linear
      _ = _ := by ac_rfl
  have same : bound * (16 * inc) = 16 * (bound * inc) := by ac_rfl
  rw [same]
  omega

private def squareRootFor (m : Nat) (positive : 0 < m) : QProb :=
  ⟨m + 1, 4 * m, Nat.mul_pos (by decide) positive⟩

private theorem squareTrue (m : Nat) (positive : 0 < m) :
    QProb.Equiv (QProb.mul (squareRootFor m positive) (squareRootFor m positive))
      (closeValue m (2 * m + 1) positive) := by
  have same : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  change ((m + 1) * (m + 1)) * (16 * (m * m)) =
    (m * m + (2 * m + 1)) * ((4 * m) * (4 * m))
  rw [same, show (16 : Nat) = 4 * 4 from rfl]
  ac_rfl

private theorem squareFalse (m : Nat) (positive : 0 < m) :
    (closeValue m 1 positive).squareRoot? = none := by
  let t := m * m
  have tpos : 0 < t := Nat.mul_pos positive positive
  have lower : (4 * t + 1) * (4 * t + 1) < (t + 1) * (16 * t) := by
    have first : (4 * t) * (4 * t) = 16 * (t * t) := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
    have second : t * (16 * t) = 16 * (t * t) := by ac_rfl
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, first, second]
    omega
  have upper : (t + 1) * (16 * t) < (4 * t + 2) * (4 * t + 2) := by
    have first : (4 * t) * (4 * t) = 16 * (t * t) := by rw [show (16 : Nat) = 4 * 4 from rfl]; ac_rfl
    have second : t * (16 * t) = 16 * (t * t) := by ac_rfl
    have third : (4 * t) * 2 = 8 * t := by rw [show (8 : Nat) = 4 * 2 from rfl]; ac_rfl
    have fourth : 2 * (4 * t) = 8 * t := by rw [Nat.mul_comm 2, third]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, first, second, third, fourth]
    omega
  cases checked : (closeValue m 1 positive).squareRoot? with
  | none => rfl
  | some root =>
    have square : root.num * root.num = (t + 1) * (16 * t) := by
      unfold QProb.squareRoot? at checked
      dsimp only at checked
      split at checked
      · next found =>
        cases checked
        exact found
      · cases checked
    have smaller : 4 * t + 1 < root.num := by
      apply Nat.lt_of_not_ge
      intro ge
      have impossible := Nat.mul_le_mul ge ge
      rw [square] at impossible
      exact Nat.not_lt_of_ge impossible lower
    have ge : 4 * t + 2 ≤ root.num := by omega
    have impossible := Nat.mul_le_mul ge ge
    rw [square] at impossible
    exact False.elim (Nat.not_lt_of_ge impossible upper)

private def substitute {count : Nat} (coordinates : Fin count → Expression 1) : Expression count → Expression 1
  | .constant c => .constant c
  | .coordinate i => coordinates i
  | .add a b => .add (substitute coordinates a) (substitute coordinates b)
  | .sub a b => .sub (substitute coordinates a) (substitute coordinates b)
  | .mul a b => .mul (substitute coordinates a) (substitute coordinates b)

private theorem substitute_exact {count : Nat} (coordinates : Fin count → Expression 1)
    (test : Expression count) (x : QProb) (value : Fin count → SignedRatio)
    (correct : ∀ i, (coordinates i).evaluate (fun _ => x.toSignedRatio) ≈ₛ value i) :
    (substitute coordinates test).evaluate (fun _ => x.toSignedRatio) ≈ₛ test.evaluate value := by
  induction test with
  | constant => exact SignedRatio.equiv_refl _
  | coordinate i => exact correct i
  | add _ _ left right => exact SignedRatio.add_congr left right
  | sub _ _ left right => exact SignedRatio.add_congr left (SignedRatio.neg_congr right)
  | mul _ _ left right => exact SignedRatio.mul_congr left right

private def rateExpression : Expression 1 := .add (.constant ⟨5, 7, by decide⟩) (.coordinate 0)

private def eventExpression (event : Event signature.Assignment) : Expression 1 :=
  .add (.mul (.sub (.constant SignedRatio.one) rateExpression)
    (.constant (FamilyParameter.branchProbability false event).toSignedRatio))
    (.mul rateExpression (.constant (FamilyParameter.branchProbability true event).toSignedRatio))

private theorem eventExpression_correct (m inc : Nat) (positive : 0 < m) (bounded : inc ≤ m * m)
    (event : Event signature.Assignment) :
    (eventExpression event).evaluate (fun _ => (offset m inc positive bounded).toSignedRatio) ≈ₛ
      ((nearby m inc positive bounded).law.probVal event).toSignedRatio := by
  let p := nearby m inc positive bounded
  let u := offset m inc positive bounded
  have rate : rateExpression.evaluate (fun _ => u.toSignedRatio) ≈ₛ p.andRates.outgoing.toSignedRatio := by
    change SignedRatio.add (⟨5, 7, by decide⟩ : QProb).toSignedRatio u.toSignedRatio ≈ₛ _
    rw [← QProb.toSignedRatio_add]
    exact QProb.toSignedRatio_congr (QProb.equiv_symm (rate_offset m inc positive bounded))
  refine SignedRatio.equiv_trans ?_ (SignedRatio.equiv_symm (p.law_affine event))
  exact SignedRatio.add_congr (SignedRatio.mul_congr
    (SignedRatio.add_congr (SignedRatio.equiv_refl _) (SignedRatio.neg_congr rate)) (SignedRatio.equiv_refl _))
    (SignedRatio.mul_congr rate (SignedRatio.equiv_refl _))

/-- The finite recorded sign vector on the probabilities of the supplied
observational events. Tests may use arbitrary signed rational polynomial
expressions in those event probabilities. -/
def observationSigns {count : Nat} (events : Fin count → Event signature.Assignment)
    (tests : List (Expression count)) (p : FamilyParameter) : List Ordering :=
  tests.map (fun test => sign (test.evaluate (fun i => (p.law.probVal (events i)).toSignedRatio)))

/-- The requested risk agrees across every pair of fits of this law. -/
def PointIdentified (p : FamilyParameter) : Prop :=
  ∀ first second : ProjectedHiddenDAGModel graph, Fits first p.law → Fits second p.law →
    QProb.Equiv (childRisk first) (childRisk second)

private def largestCutoff : List (Polynomial 1) → Nat
  | [] => 0
  | test :: rest => max (Univariate.signCutoff test) (largestCutoff rest)

private theorem le_largestCutoff {test : Polynomial 1} {tests : List (Polynomial 1)} (member : test ∈ tests) :
    Univariate.signCutoff test ≤ largestCutoff tests := by
  induction tests with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih later) (Nat.le_max_right ..)

/-- Every finite list of polynomial sign tests collides on an identified
law and an ambiguous law in the same fixed projection. The laws share
their support and each has a finite rational witness. -/
theorem polynomialTests_collision {count : Nat} (events : Fin count → Event signature.Assignment)
    (tests : List (Expression count)) :
    ∃ identified ambiguous : FamilyParameter,
      (∀ test ∈ tests,
        sign (test.evaluate (fun i => (identified.law.probVal (events i)).toSignedRatio)) =
          sign (test.evaluate (fun i => (ambiguous.law.probVal (events i)).toSignedRatio))) ∧
        PointIdentified identified ∧ ¬ PointIdentified ambiguous := by
  let compile (test : Expression count) := (substitute (fun i => eventExpression (events i)) test).compile
  let bound := largestCutoff (tests.map compile)
  let m := bound + 3
  have positive : 0 < m := by dsimp only [m]; omega
  have big : 3 ≤ m := by dsimp only [m]; omega
  have room : bound ≤ m := Nat.le_add_right ..
  have squareBound : 2 * m + 1 ≤ m * m := by
    have le := Nat.mul_le_mul_right m big
    omega
  have otherBound : 1 ≤ m * m := Nat.mul_pos positive positive
  let ambiguous := nearby m (2 * m + 1) positive squareBound
  let identified := nearby m 1 positive otherBound
  refine ⟨identified, ambiguous, ?_, ?_, ?_⟩
  · have reads (test : Expression count) (listed : test ∈ tests) (inc : Nat) (nonzero : 0 < inc)
        (bounded : inc ≤ m * m) (linear : inc ≤ 3 * m) :
        sign (test.evaluate (fun i => ((nearby m inc positive bounded).law.probVal (events i)).toSignedRatio)) =
          Univariate.rightSign (compile test) := by
      have computed : RationalPolynomial.evaluate (compile test) (fun _ => (offset m inc positive bounded).toSignedRatio) ≈ₛ
          test.evaluate (fun i => ((nearby m inc positive bounded).law.probVal (events i)).toSignedRatio) :=
        SignedRatio.equiv_trans (Expression.compile_sound _ _)
          (substitute_exact _ test _ _ (fun i => eventExpression_correct m inc positive bounded (events i)))
      have le : Univariate.signCutoff (compile test) ≤ bound := le_largestCutoff (List.mem_map_of_mem listed)
      have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ le)
        (offset_small m inc bound positive bounded linear room)
      exact (sign_congr (SignedRatio.equiv_symm computed)).trans (Univariate.sign_stabilizes _ _
        (Nat.mul_pos (by decide) nonzero) small)
    intro test listed
    exact (reads test listed 1 (by decide) otherBound (by omega)).trans
      (reads test listed (2 * m + 1) (by omega) squareBound (by omega)).symm
  · exact (FamilyParameter.point_identified_iff_original_parameter (closeValue m 1 positive)
      (close_lower ..) (close_upper m 1 positive otherBound)).mpr (squareFalse m positive)
  · intro agrees
    have absent := (FamilyParameter.point_identified_iff_original_parameter (closeValue m (2 * m + 1) positive)
      (close_lower ..) (close_upper m (2 * m + 1) positive squareBound)).mp agrees
    obtain ⟨root, found, _⟩ := QProb.squareRoot?_complete _ _ (squareTrue m positive)
    rw [absent] at found
    cases found

/-- The selected laws give the same entire finite sign vector. -/
theorem observationSigns_collision {count : Nat} (events : Fin count → Event signature.Assignment)
    (tests : List (Expression count)) :
    ∃ identified ambiguous : FamilyParameter,
      observationSigns events tests identified = observationSigns events tests ambiguous ∧
        PointIdentified identified ∧ ¬ PointIdentified ambiguous := by
  obtain ⟨identified, ambiguous, same, yes, no⟩ := polynomialTests_collision events tests
  exact ⟨identified, ambiguous, List.map_congr_left same, yes, no⟩

/-- An arbitrary decision on the finite sign vector fails somewhere on
this family. This includes further Boolean branching on those signs. -/
theorem no_polynomial_sign_classifier {count : Nat} (events : Fin count → Event signature.Assignment)
    (tests : List (Expression count)) (answer : List Ordering → Bool) :
    ¬ ∀ p : FamilyParameter, answer (observationSigns events tests p) = true ↔ PointIdentified p := by
  intro correct
  obtain ⟨identified, ambiguous, same, yes, no⟩ := observationSigns_collision events tests
  exact no ((correct ambiguous).mp (same ▸ (correct identified).mpr yes))

/-- The observational candidate uses only the probability that the
factual A and B differ. Its applicability is tested over actual fits. -/
def halfParityFormula (law : FiniteProbRecord signature.Assignment) : QProb :=
  QProb.mul ⟨1, 2, by decide⟩ (law.probVal jEvent)

def HalfParityApplicable (p : FamilyParameter) : Prop :=
  ∀ model : ProjectedHiddenDAGModel graph, Fits model p.law →
    QProb.Equiv (childRisk model) (halfParityFormula p.law)

theorem halfParity_applicable_iff (p : FamilyParameter) : HalfParityApplicable p ↔ PointIdentified p := by
  have formula : QProb.Equiv (halfParityFormula p.law) p.andRisk := by
    have parity := signed_injective p.law_moments.parity
    exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) parity) (by
      change (1 * p.joint.num) * (2 * p.joint.den) = p.joint.num * (2 * p.joint.den)
      rw [Nat.one_mul])
  constructor
  · intro applies left right leftFits rightFits
    exact QProb.equiv_trans (applies left leftFits) (QProb.equiv_symm (applies right rightFits))
  · intro identifies model fits
    exact QProb.equiv_trans (identifies model p.andWitness fits p.and_fits)
      (QProb.equiv_trans p.and_risk_eq (QProb.equiv_symm formula))

/-- Even for this one fixed observational formula, finite polynomial
sign tests cannot decide its complete applicability domain. -/
theorem no_halfParity_polynomial_guard {count : Nat} (events : Fin count → Event signature.Assignment)
    (tests : List (Expression count)) (answer : List Ordering → Bool) :
    ¬ ∀ p : FamilyParameter, answer (observationSigns events tests p) = true ↔ HalfParityApplicable p := by
  intro correct
  exact no_polynomial_sign_classifier events tests answer
    (fun p => (correct p).trans (halfParity_applicable_iff p))

/-- A rational sign test in numerator/denominator form. Auxiliary
nonzero requirements retain the domains of divisions performed before
collecting the final numerator and denominator. -/
structure GuardedRationalSignTest (count : Nat) where
  numerator : Expression count
  denominator : Expression count
  requiredNonzero : List (Expression count)

namespace GuardedRationalSignTest

variable {count : Nat}

private def polynomials (test : GuardedRationalSignTest count) : List (Expression count) :=
  test.numerator :: test.denominator :: test.requiredNonzero

private def interpret : List Ordering → Option Ordering
  | numerator :: denominator :: required =>
    if required.any (· == .eq) then none else
      match denominator with
      | .eq => none
      | .gt => some numerator
      | .lt => some numerator.swap
  | _ => none

/-- An undefined quotient has its own outcome. A negative denominator
reverses the numerator sign. -/
def evaluate (test : GuardedRationalSignTest count) (values : Fin count → SignedRatio) : Option Ordering :=
  interpret (test.polynomials.map (fun expression => sign (expression.evaluate values)))

theorem collision (events : Fin count → Event signature.Assignment)
    (tests : List (GuardedRationalSignTest count)) :
    ∃ identified ambiguous : FamilyParameter,
      (tests.map (fun test => test.evaluate (fun i => (identified.law.probVal (events i)).toSignedRatio))) =
        (tests.map (fun test => test.evaluate (fun i => (ambiguous.law.probVal (events i)).toSignedRatio))) ∧
        PointIdentified identified ∧ ¬ PointIdentified ambiguous := by
  obtain ⟨identified, ambiguous, same, yes, no⟩ :=
    polynomialTests_collision events (tests.flatMap polynomials)
  refine ⟨identified, ambiguous, ?_, yes, no⟩
  apply List.map_congr_left
  intro test listed
  apply congrArg interpret
  apply List.map_congr_left
  intro expression used
  exact same expression (List.mem_flatMap.mpr ⟨test, listed, used⟩)

/-- The applicability obstruction survives rational quotients and their
explicit zero-denominator checks. -/
theorem no_halfParity_guard (events : Fin count → Event signature.Assignment)
    (tests : List (GuardedRationalSignTest count)) (answer : List (Option Ordering) → Bool) :
    ¬ ∀ p : FamilyParameter,
      answer (tests.map (fun test => test.evaluate (fun i => (p.law.probVal (events i)).toSignedRatio))) = true ↔
        HalfParityApplicable p := by
  intro correct
  obtain ⟨identified, ambiguous, same, yes, no⟩ := collision events tests
  have accepted := (correct identified).mpr ((halfParity_applicable_iff identified).mpr yes)
  exact no ((halfParity_applicable_iff ambiguous).mp ((correct ambiguous).mp (same ▸ accepted)))

end GuardedRationalSignTest

end Thesis.Causality.Examples.OppositeBowPointIdentification
