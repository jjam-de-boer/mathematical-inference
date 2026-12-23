import Thesis.Probability.Distros.EmpiricalUrnLimit
import Thesis.Probability.Distros.CohortReportPrediction

/-!
For two fair colours, the evidence that the two counts are equal is
supported at every even size and unsupported at every odd size. This
is a genuine conditioning restriction, since the base ticket law is
positive on both colours.
-/

namespace Thesis.Examples.EmpiricalUrnSupport

open Probability Probability.Distros FiniteProbRecord

private def balanced : Event (List Nat)
  | [left, right] => decide (left = right)
  | _ => false

private def fromFair (n : Nat) : Distro (List Nat) := categoricalOccupancyDistro n [1,1] (by decide)

theorem odd_is_null (n : Nat) : ¬ (fromFair (2 * n + 1)).record.EventPositive balanced := by
  intro positive
  have asFinite := multinomial_categorical_correspondence (2 * n + 1) [1,1] (by decide)
  have hits := (QProb.equiv_num_pos_iff (asFinite balanced)).mp positive
  obtain ⟨atom, listed, _, seen⟩ := (eventMass_pos_iff_exists_atom _ _).mp hits
  have total := (multinomialAtoms_support (2 * n + 1) [1,1] atom listed).2
  rcases atom with ⟨counts, _⟩
  cases counts with
  | nil => cases seen
  | cons a rest =>
    cases rest with
    | nil => cases seen
    | cons b tail =>
      cases tail with
      | cons c tail => cases seen
      | nil =>
        have equal : a = b := of_decide_eq_true seen
        subst b
        simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at total
        omega

theorem positive_even_is_supported (n : Nat) (positive : 0 < n) :
    (fromFair (2 * n)).record.EventPositive balanced := by
  let counts := [n,n]
  have anySample : 0 < counts.sum := by
    simpa only [counts, List.sum_cons, List.sum_nil, Nat.add_zero] using (Nat.add_pos_left positive n)
  let support : SupportedType counts [1,1] := .cons (fun _ => Nat.zero_lt_one)
    (.cons (fun _ => Nat.zero_lt_one) .empty)
  have own := self_type_mass_lower counts anySample
  have ownPositive : 0 < ((multinomialDistro counts.sum counts anySample).pmf counts).num := by
    exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le
      (Nat.mul_pos Nat.zero_lt_one (multinomialDistro counts.sum counts anySample).record.den_pos) own)
  have ratio := support.type_probability_ratio anySample (by decide : 0 < ([1,1] : List Nat).sum)
  have hit := Nat.pos_of_mul_pos_right ((QProb.equiv_num_pos_iff ratio).mpr ownPositive)
  let law := multinomialDistro counts.sum [1,1] (by decide)
  have kept : law.record.EventPositive balanced := by
    have incl := eventMass_mono law.record.atoms (singletonEvent counts) balanced (fun cell same => by
      have pair : cell = counts := of_decide_eq_true same
      rw [pair]
      exact decide_eq_true rfl)
    exact Nat.lt_of_lt_of_le hit incl
  have size : counts.sum = 2 * n := by simp only [counts, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.two_mul]
  have actual := (QProb.equiv_num_pos_iff ((multinomial_categorical_correspondence counts.sum [1,1] (by decide)) balanced)).mpr kept
  rw [size] at actual
  exact actual

/-- Two ordered words realize this histogram. The unused colour remains
an explicit outcome in the finite Wallis bound. -/
theorem balanced_with_unused_colour :
    histogramMultiplicity [1, 1, 0] = 2 := by decide +kernel

private def twoFair : Distro (List Nat) := categoricalWordDistro [1, 1] (by decide) 2

private def balancedWord : Event (List Nat) := fun word => balanced (colourCounts 2 word)

private def conditionedPair : Distro (List Nat) :=
  twoFair.conditionOn balancedWord (by decide +kernel)

/-- Learning just the balanced histogram preserves the fair first marginal.
The pair is now dependent and both-heads has probability zero. -/
theorem balanced_pair :
    QProb.Equiv (conditionedPair.record.probVal (fun word => word.head? == some 0)) ⟨1, 2, by decide⟩ ∧
    QProb.Equiv (conditionedPair.pmf [0, 0]) QProb.zero ∧
    QProb.Equiv (twoFair.pmf [0, 0]) ⟨1, 4, by decide⟩ := by
  decide +kernel

private def balancedCohort (n : Nat) (positive : 0 < n) : CohortReport :=
  ⟨n, positive, [1, 1], by decide, balanced⟩

private def predictionError (n : Nat) (positive : 0 < n) (draws : Nat) (within : draws ≤ n) : Option QProb :=
  match (balancedCohort n positive).predict draws within with
  | .unsupported _ => none
  | .predicted _ _ certificate => some certificate.error

/-- The selected empirical law is an exact single-draw prediction, while
the exact whole-cohort approximation error is one half. -/
theorem balanced_prediction_errors :
    (predictionError 2 (by decide) 1 (by decide)).any
        (fun error => decide (QProb.Equiv error QProb.zero)) = true ∧
    (predictionError 2 (by decide) 2 (by decide)).any
        (fun error => decide (QProb.Equiv error ⟨1, 2, by decide⟩)) = true := by
  decide +kernel

/-- The same report is unsupported at size three, even though its
equal-mass requirement is feasible and is realized at size two. -/
theorem balanced_prediction_unsupported_at_three :
    (predictionError 3 (by decide) 1 (by decide)).isNone = true := by
  decide +kernel

end Thesis.Examples.EmpiricalUrnSupport
