import Thesis.Probability.Distros.IndependentMomentBounds
import Thesis.Probability.Distros.EntropyMomentConvex
import Thesis.Probability.FiniteProductSupportLaw

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct

/-!
# Mixtures and support in independent moment problems

A rational mixture is taken within a single factor while every other
factor stays fixed. The resulting product still satisfies the moment
constraints, and the mean of a joint readout is affine in the chosen
factor. Coordinatewise inclusion of positive support also preserves
positivity of arbitrary joint events.
-/

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

private theorem record_singleton_positive (laws : Factors Value) (unit : Assignment n Value) :
    letI := assignmentDecidableEq n Value problem.decEq
    (record n Value laws).EventPositive (FiniteProbRecord.singletonEvent unit) ↔
      ∀ index, letI := problem.decEq index
        (laws index).EventPositive (FiniteProbRecord.singletonEvent (unit index)) := by
  letI := assignmentDecidableEq n Value problem.decEq
  have product := record_rectangular_probVal n Value laws
    (fun index value => @decide (value = unit index) (problem.decEq index _ _))
  rw [rectangularEvent_assignment_singleton problem.decEq unit] at product
  exact (QProb.equiv_num_pos_iff product).trans (qProduct_num_pos_iff n _)

/-- Keeping every positive singleton of every factor keeps all positive
joint events, including evidence involving several coordinates. -/
theorem eventPositive_of_factor_support (left right : Factors Value)
    (retained : ∀ index value, letI := problem.decEq index
      (left index).EventPositive (FiniteProbRecord.singletonEvent value) →
        (right index).EventPositive (FiniteProbRecord.singletonEvent value))
    (evidence : Event (Assignment n Value)) (positive : (record n Value left).EventPositive evidence) :
    (record n Value right).EventPositive evidence := by
  letI := assignmentDecidableEq n Value problem.decEq
  obtain ⟨unit, supported, selected⟩ :=
    (FiniteProbRecord.eventPositive_iff_exists_supported _ evidence).mp positive
  have localPositive := (problem.record_singleton_positive left unit).mp (of_decide_eq_true supported)
  have joint := (problem.record_singleton_positive right unit).mpr
    (fun index => retained index (unit index) (localPositive index))
  exact (FiniteProbRecord.eventPositive_iff_exists_supported _ evidence).mpr
    ⟨unit, decide_eq_true joint, selected⟩

/-- A factor mixture preserves the original constraints on that factor. -/
theorem factor_mixture_fits (left right : Factors Value)
    (leftFits : problem.Fits left) (rightFits : problem.Fits right) (index : Fin n)
    (a b : Nat) (positive : 0 < a + b) :
    (problem.localProblem index).Admissible ⟨(left index).mixture (right index) a b positive⟩ :=
  letI := problem.decEq index
  (problem.localProblem index).admissible_mixture _ _ (leftFits index) (rightFits index) a b positive

/-- A positive component in a factor mixture retains its whole singleton
support. This applies even when either input record repeats labels. -/
theorem factor_mixture_positive_left (left right : Factors Value) (index : Fin n)
    (a b : Nat) (positive : 0 < a + b) (leftWeight : 0 < a) (value : Value index) :
    letI := problem.decEq index
    (left index).EventPositive (FiniteProbRecord.singletonEvent value) →
      ((left index).mixture (right index) a b positive).EventPositive (FiniteProbRecord.singletonEvent value) :=
  letI := problem.decEq index
  (⟨left index⟩ : Distro (Value index)).mixture_positive_left ⟨right index⟩ a b positive leftWeight value

theorem factor_mixture_positive_right (left right : Factors Value) (index : Fin n)
    (a b : Nat) (positive : 0 < a + b) (rightWeight : 0 < b) (value : Value index) :
    letI := problem.decEq index
    (right index).EventPositive (FiniteProbRecord.singletonEvent value) →
      ((left index).mixture (right index) a b positive).EventPositive (FiniteProbRecord.singletonEvent value) :=
  letI := problem.decEq index
  (⟨left index⟩ : Distro (Value index)).mixture_positive_right ⟨right index⟩ a b positive rightWeight value

/-- The probability record for a one-coordinate segment in the product
family. The other coordinates retain their original independence. -/
def mixCoordinate (left right : Factors Value) (index : Fin n)
    (a b : Nat) (positive : 0 < a + b) : Factors Value :=
  replaceFactor left index ((left index).mixture (right index) a b positive)

theorem mixCoordinate_fits (left right : Factors Value)
    (leftFits : problem.Fits left) (rightFits : problem.Fits right) (index : Fin n)
    (a b : Nat) (positive : 0 < a + b) :
    problem.Fits (mixCoordinate left right index a b positive) := by
  intro chosen
  by_cases same : chosen = index
  · subst chosen
    change (problem.localProblem index).Admissible ⟨mixCoordinate left right index a b positive index⟩
    rw [mixCoordinate, replaceFactor_chosen]
    exact problem.factor_mixture_fits left right leftFits rightFits index a b positive
  · change (problem.localProblem chosen).Admissible ⟨mixCoordinate left right index a b positive chosen⟩
    rw [mixCoordinate, replaceFactor_other _ _ _ _ same]
    exact leftFits chosen

include problem in
theorem mixCoordinate_eventPositive (left right : Factors Value) (index : Fin n)
    (a b : Nat) (positive : 0 < a + b) (leftWeight : 0 < a)
    (evidence : Event (Assignment n Value)) (supported : (record n Value left).EventPositive evidence) :
    (record n Value (mixCoordinate left right index a b positive)).EventPositive evidence := by
  apply problem.eventPositive_of_factor_support left _ _ evidence supported
  intro chosen
  by_cases same : chosen = index
  · subst chosen
    intro value oldPositive
    rw [mixCoordinate, replaceFactor_chosen]
    exact problem.factor_mixture_positive_left left right index a b positive leftWeight value oldPositive
  · intro value oldPositive
    rw [mixCoordinate, replaceFactor_other _ _ _ _ same]
    exact oldPositive

/-- For inputs that differ in just the chosen coordinate, the mean is an
affine combination of the two full product means. -/
theorem mean_mixCoordinate (left right : Factors Value)
    (leftFits : problem.Fits left) (rightFits : problem.Fits right) (index : Fin n)
    (same : ∀ chosen, chosen ≠ index → left chosen = right chosen)
    (a b : Nat) (positive : 0 < a + b) (readout : Assignment n Value → SignedRatio) :
    SignedRatio.Equiv (mean (mixCoordinate left right index a b positive) readout)
      (SignedRatio.add
        (SignedRatio.mul (⟨a, a + b, positive⟩ : QProb).toSignedRatio (mean left readout))
        (SignedRatio.mul (⟨b, a + b, positive⟩ : QProb).toSignedRatio (mean right readout))) := by
  letI := problem.decEq index
  let original : IndependentLaw Value := ⟨left, record n Value left, record_rectangular_probVal n Value left⟩
  let coefficient := original.coordinateReadout index readout
  have factorMean (law : FiniteProbRecord (Value index)) :
      SignedRatio.Equiv (mean (replaceFactor left index law) readout) (law.rationalMean coefficient) :=
    original.canonical_replace_mean problem.alphabet problem.complete problem.decEq index law readout
  have rightEq : replaceFactor left index (right index) = right := by
    funext chosen
    by_cases atIndex : chosen = index
    · subst chosen
      exact replaceFactor_chosen _ _ _
    · exact (replaceFactor_other _ _ _ _ atIndex).trans (same chosen atIndex)
  have first := factorMean (left index)
  have second := factorMean (right index)
  rw [replaceFactor_self] at first
  rw [rightEq] at second
  have affine := (⟨left index⟩ : Distro (Value index)).rationalExpectation_mixture_grid
    ⟨right index⟩ (problem.localProblem index).entropyGrid (leftFits index).1 (rightFits index).1 a b positive coefficient
  exact SignedRatio.equiv_trans (factorMean _) (SignedRatio.equiv_trans affine
    (SignedRatio.add_congr
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm first))
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm second))))

end Thesis.Probability.Distros.IndependentMomentProblem
