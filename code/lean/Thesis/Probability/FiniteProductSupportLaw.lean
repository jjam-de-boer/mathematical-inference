import Thesis.Probability.FiniteRecordSupport
import Thesis.Probability.FiniteProductExtensional

namespace Thesis.Probability.FiniteProbRecord

/-- Product support depends only on the two factor supports, even
for an event that couples the two coordinates. -/
theorem product_support_eq {A B : Type} [DecidableEq A] [DecidableEq B]
    {left left' : FiniteProbRecord A} {right right' : FiniteProbRecord B}
    (leftSame : left.support = left'.support) (rightSame : right.support = right'.support) : (left.product right).support = (left'.product right').support := by
  funext point
  apply Bool.eq_iff_iff.mpr
  simp only [support, decide_eq_true_eq]
  have split (first : FiniteProbRecord A) (second : FiniteProbRecord B) :
      (first.product second).EventPositive (singletonEvent point) ↔
        first.EventPositive (singletonEvent point.1) ∧ second.EventPositive (singletonEvent point.2) := by
    have rectangle : (fun pair : A × B => singletonEvent point.1 pair.1 && singletonEvent point.2 pair.2) =
        singletonEvent point := by
      funext pair
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true_iff, singletonEvent, decide_eq_true_eq, Prod.ext_iff]
    have compared := first.product_probVal second (singletonEvent point.1) (singletonEvent point.2)
    rw [rectangle] at compared
    refine (QProb.equiv_num_pos_iff compared).trans ?_
    exact ⟨fun positive => ⟨Nat.pos_of_mul_pos_right positive, Nat.pos_of_mul_pos_left positive⟩,
      fun positive => Nat.mul_pos positive.1 positive.2⟩
  rw [split, split]
  have atLeft : left.EventPositive (singletonEvent point.1) ↔ left'.EventPositive (singletonEvent point.1) :=
    eventPositive_iff_of_support_eq leftSame _
  have atRight : right.EventPositive (singletonEvent point.2) ↔ right'.EventPositive (singletonEvent point.2) :=
    eventPositive_iff_of_support_eq rightSame _
  exact and_congr atLeft atRight

end Thesis.Probability.FiniteProbRecord

namespace Thesis.Probability.FiniteProduct

/-!
# Independent products depend on factor supports at positivity level

Changing positive source weights generally changes event probabilities. It
does not change which joint assignments, or which arbitrary mixed events,
have positive probability, provided each coordinate retains exactly its old
positive support. This theorem is about actual independent product records;
it is not an assumed support or coupling interface.

The proof uses the existing rectangular law for singleton assignments. A
product of nonnegative fractions is positive exactly when every coordinate
numerator is positive. The finite-record event-support theorem then handles
arbitrary events. Empty source families and zero source cells are retained.
No positive assignment is selected to construct a computational object.
-/

theorem qProduct_num_pos_iff (count : Nat) (values : Fin count → QProb) :
    0 < (qProduct count values).num ↔ ∀ source, 0 < (values source).num := by
  induction count with
  | zero =>
      constructor
      · intro _ source; exact Fin.elim0 source
      · intro _; exact Nat.zero_lt_one
  | succ count ih =>
      change 0 < (values (Fin.last count)).num * (qProduct count (fun source => values source.castSucc)).num ↔ _
      constructor
      · intro positive source
        exact Fin.lastCases (Nat.pos_of_mul_pos_right positive)
          ((ih _).mp (Nat.pos_of_mul_pos_left positive)) source
      · intro positive
        exact Nat.mul_pos (positive (Fin.last count)) ((ih _).mpr (fun source => positive source.castSucc))

variable {count : Nat} {Value : Fin count → Type u} [decEq : ∀ source, DecidableEq (Value source)]

theorem record_singleton_positive_iff
    (factors : (source : Fin count) → FiniteProbRecord (Value source))
    (reference : (source : Fin count) → Value source) :
    letI := assignmentDecidableEq count Value decEq
    (record count _ factors).EventPositive (FiniteProbRecord.singletonEvent reference) ↔
      ∀ source, (factors source).EventPositive (FiniteProbRecord.singletonEvent (reference source)) := by
  letI := assignmentDecidableEq count Value decEq
  have compared := record_rectangular_probVal count Value factors
    (fun source => FiniteProbRecord.singletonEvent (reference source))
  have rectangles : rectangularEvent count Value
      (fun source => FiniteProbRecord.singletonEvent (reference source)) = FiniteProbRecord.singletonEvent reference := by
    funext sample
    apply Bool.eq_iff_iff.mpr
    rw [rectangularEvent_eq_true_iff]
    simp only [FiniteProbRecord.singletonEvent, decide_eq_true_eq]
    constructor
    · intro equalCoordinates; exact funext equalCoordinates
    · intro equal; exact congrFun equal
  rw [rectangles] at compared
  exact (QProb.equiv_num_pos_iff compared).trans (qProduct_num_pos_iff count _)

/-- Coordinate support equality implies equality of the *whole* independent
product support, including events that couple several coordinates. -/
theorem record_support_eq_of_factor_support_eq
    (left right : (source : Fin count) → FiniteProbRecord (Value source))
    (same : ∀ source, (left source).support = (right source).support) :
    letI := assignmentDecidableEq count Value decEq
    (record count _ left).support = (record count _ right).support := by
  letI := assignmentDecidableEq count Value decEq
  funext reference
  apply Bool.eq_iff_iff.mpr
  simp only [FiniteProbRecord.support, decide_eq_true_eq]
  rw [record_singleton_positive_iff, record_singleton_positive_iff]
  constructor
  · intro positive source
    have checked : (left source).support (reference source) = true := decide_eq_true (positive source)
    rw [same source] at checked
    exact of_decide_eq_true checked
  · intro positive source
    have checked : (right source).support (reference source) = true := decide_eq_true (positive source)
    rw [← same source] at checked
    exact of_decide_eq_true checked

theorem record_eventPositive_iff_of_factor_support_eq
    (left right : (source : Fin count) → FiniteProbRecord (Value source))
    (same : ∀ source, (left source).support = (right source).support)
    (event : Event ((source : Fin count) → Value source)) :
    (record count _ left).EventPositive event ↔ (record count _ right).EventPositive event := by
  letI := assignmentDecidableEq count Value decEq
  exact FiniteProbRecord.eventPositive_iff_of_support_eq (record_support_eq_of_factor_support_eq left right same) event

end Thesis.Probability.FiniteProduct
