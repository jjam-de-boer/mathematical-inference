import Thesis.Probability.AffineSupportReduction

namespace Thesis.Probability.AffineSupportReduction

open IntegerLinearAlgebra

/-!
# Move away from a worse feasible array to its support boundary

Work on a common positive denominator. If a feasible reference array has
a smaller integer objective and uses only coordinates already present in
the current array, the direction from the reference toward the current
array preserves the normalization and all fixed moments. The maximal
feasible step along this ray removes a positive coordinate, preserves all
old zeros, and improves the objective. The returned natural weights use
a new denominator obtained by a certified positive scaling factor.

The direction comes from the two arrays themselves. Thus the result
applies even when the number of rows is large or the equations are
redundant.
-/

/-- A boundary witness includes the coordinate removed, preservation of
old zeros, and the scaled moments needed to normalize the new array. -/
structure BoundaryStep {rows columns : Nat} (matrix : Matrix rows columns)
    (weights : Weights columns) (objective : Vector columns) where
  newWeights : Weights columns
  factor : Nat
  factor_positive : 0 < factor
  dropped : Fin columns
  dropped_positive : 0 < weights dropped
  dropped_zero : newWeights dropped = 0
  preserves_zero : ∀ index, weights index = 0 → newWeights index = 0
  mass_scaled : dot (fun _ => 1) (fun i => (newWeights i : Int)) =
    (factor : Int) * dot (fun _ => 1) (fun i => (weights i : Int))
  moments_scaled : ∀ row, dot (matrix row) (fun i => (newWeights i : Int)) =
    (factor : Int) * dot (matrix row) (fun i => (weights i : Int))
  objective_improves : (factor : Int) * dot objective (fun i => (weights i : Int)) <
    dot objective (fun i => (newWeights i : Int))

private theorem dot_ones_nonpositive (vector : Vector columns) (nonpositive : ∀ index, vector index ≤ 0) :
    dot (fun _ => 1) vector ≤ 0 := by
  induction columns with
  | zero => exact Int.le_refl 0
  | succ columns ih =>
    rw [dot_succ, Int.one_mul]
    exact Int.add_nonpos (ih _ (fun index => nonpositive index.castSucc)) (nonpositive (Fin.last columns))

private theorem zero_of_nonpositive_mass_zero (vector : Vector columns)
    (nonpositive : ∀ index, vector index ≤ 0) (mass : dot (fun _ => 1) vector = 0) :
    ∀ index, vector index = 0 := by
  induction columns with
  | zero => exact fun index => Fin.elim0 index
  | succ columns ih =>
    rw [dot_succ, Int.one_mul] at mass
    have before := dot_ones_nonpositive (fun index : Fin columns => vector index.castSucc)
      (fun index => nonpositive index.castSucc)
    have last := nonpositive (Fin.last columns)
    exact Fin.lastCases (by omega) (ih _ (fun index => nonpositive index.castSucc) (by omega))

/-- A direction with zero total and a nonzero objective has a positive
coordinate. The witness follows from a finite comparison scan. -/
theorem exists_positive_of_objective_negative (vector : Vector columns) (objective : Vector columns)
    (mass : dot (fun _ => 1) vector = 0) (negative : dot objective vector < 0) :
    ∃ index, 0 < vector index := by
  cases found : finAny columns (fun index => decide (0 < vector index)) with
  | true =>
    rcases (finAny_eq_true_iff _).mp found with ⟨index, positive⟩
    exact ⟨index, of_decide_eq_true positive⟩
  | false =>
    have nonpositive (index : Fin columns) : vector index ≤ 0 := by
      apply Int.le_of_not_gt
      intro positive
      have accepted := (finAny_eq_true_iff (fun i => decide (0 < vector i))).mpr ⟨index, decide_eq_true positive⟩
      rw [found] at accepted
      cases accepted
    have zeros := zero_of_nonpositive_mass_zero vector nonpositive mass
    have vanishes : dot objective vector = 0 := by
      symm
      calc
        0 = dot (fun _ => 0) objective := (dot_zero_left _).symm
        _ = dot objective vector := by rw [dot_comm, ← funext zeros]
    omega

/-- The maximal update works with old zero weights when the direction
vanishes there. It needs a negative derivative for the objective only. -/
def boundary {rows columns : Nat} {matrix : Matrix rows columns}
    (movement : Direction matrix) (weights : Weights columns) (objective : Vector columns)
    (supported : ∀ index, weights index = 0 → movement.vector index = 0)
    (negative : dot objective movement.vector < 0) :
    BoundaryStep matrix weights objective := by
  let pivot := chosen movement weights
  let factor := (movement.vector pivot.val).toNat
  have cast : (factor : Int) = movement.vector pivot.val :=
    ConstructiveInteger.toNat_cast _ (Int.le_of_lt pivot.property)
  have positive : 0 < weights pivot.val := by
    apply Nat.pos_of_ne_zero
    intro zero
    have cancelled := supported pivot.val zero
    have grows := pivot.property
    omega
  refine ⟨updated movement weights, factor, ConstructiveInteger.toNat_positive _ pivot.property,
    pivot.val, positive, updated_chosen_zero movement weights, ?_, ?_, ?_, ?_⟩
  · intro index zero
    unfold updated rawWeight
    rw [zero, supported index zero, Int.natCast_zero, Int.mul_zero, Int.mul_zero]
    rfl
  · rw [cast]
    exact updated_mass movement weights
  · intro row
    rw [cast]
    exact updated_moments movement weights row
  · rw [cast, updated_dot_eq]
    let previous := dot objective (fun i => (weights i : Int))
    change movement.vector pivot.val * previous < movement.vector pivot.val * previous -
      (weights pivot.val : Int) * dot objective movement.vector
    have decreases := Int.mul_neg_of_pos_of_neg (show 0 < (weights pivot.val : Int) by omega) negative
    omega

/-- Two arrays with the same unnormalized moments and total supply the
direction by subtraction. The positive coordinate can be computed by a
finite scan or passed directly when a caller already has it. -/
def boundaryAway {rows columns : Nat} (matrix : Matrix rows columns) (weights reference : Weights columns)
    (objective : Vector columns) (anchor : Fin columns) (anchor_positive : weights anchor < reference anchor)
    (mass : dot (fun _ => 1) (fun i => (reference i : Int)) = dot (fun _ => 1) (fun i => (weights i : Int)))
    (moments : ∀ row, dot (matrix row) (fun i => (reference i : Int)) = dot (matrix row) (fun i => (weights i : Int)))
    (supported : ∀ index, weights index = 0 → reference index = 0)
    (worse : dot objective (fun i => (reference i : Int)) < dot objective (fun i => (weights i : Int))) :
    BoundaryStep matrix weights objective := by
  let vector : Vector columns := fun i => (reference i : Int) - (weights i : Int)
  let movement : Direction matrix := ⟨vector, anchor, (by change 0 < (reference anchor : Int) - (weights anchor : Int); omega),
    (by unfold vector; rw [dot_sub_right, mass, Int.sub_self]),
    (by intro row; unfold vector; rw [dot_sub_right, moments row, Int.sub_self])⟩
  apply boundary movement weights objective
  · intro index zero
    change (reference index : Int) - (weights index : Int) = 0
    rw [zero, supported index zero]
    rfl
  · change dot objective vector < 0
    unfold vector
    rw [dot_sub_right]
    omega

end Thesis.Probability.AffineSupportReduction
