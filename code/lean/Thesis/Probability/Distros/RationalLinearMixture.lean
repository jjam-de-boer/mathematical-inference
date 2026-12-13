import Thesis.Probability.Distros.RationalLinearPaths

/-!
# Exact mixtures of rational assignments

Finite mixtures use one set of nonnegative weights for every coordinate.
Evaluating a linear row commutes with the mixture, including when some
weights are zero. With unit total weight this proves that any closed
polyhedron containing the positively weighted points also contains
their mixture.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

abbrev WeightedPoint (n : Nat) := SignedRatio × (Fin n → SignedRatio)

def indexedTerms (points : Fin k → Fin n → SignedRatio) (weights : Fin k → SignedRatio) :
    List (WeightedPoint n) :=
  (List.finRange k).map (fun i => (weights i, points i))

def blend (terms : List (WeightedPoint n)) : Fin n → SignedRatio :=
  fun i => listSum (terms.map (fun entry => mul entry.1 (entry.2 i)))

theorem dot_blend (row : Fin n → Int) (terms : List (WeightedPoint n)) :
    Equiv (dot n row (blend terms))
      (listSum (terms.map (fun entry => mul entry.1 (dot n row entry.2)))) := by
  induction terms with
  | nil => exact dot_zero_values n row
  | cons entry rest ih =>
    change Equiv (dot n row (fun i => add (mul entry.1 (entry.2 i)) (blend rest i)))
      (add (mul entry.1 (dot n row entry.2)) (listSum (rest.map (fun e => mul e.1 (dot n row e.2)))))
    exact equiv_trans (dot_add_values n row _ _) (add_congr (dot_mul_values n row entry.2 entry.1) ih)

private theorem listSum_order (terms : List α) (first second : α → SignedRatio)
    (compared : ∀ entry ∈ terms, LE (first entry) (second entry)) :
    LE (listSum (terms.map first)) (listSum (terms.map second)) := by
  induction terms with
  | nil => exact le_refl zero
  | cons entry rest ih =>
    exact add_le_add (compared entry (List.mem_cons_self ..))
      (ih (fun other listed => compared other (List.mem_cons_of_mem _ listed)))

theorem Inequality.holds_blend (row : Inequality n) (terms : List (WeightedPoint n))
    (weights : ∀ entry ∈ terms, Nonnegative entry.1)
    (total : Equiv (listSum (terms.map Prod.fst)) one)
    (holds : ∀ entry ∈ terms, ¬ Equiv entry.1 zero → row.Holds entry.2) :
    row.Holds (blend terms) := by
  have compare (entry : WeightedPoint n) (listed : entry ∈ terms) :
      LE (mul entry.1 (dot n row.coefficients entry.2)) (mul entry.1 row.bound) := by
    by_cases zeroWeight : Equiv entry.1 zero
    · have productZero (value : SignedRatio) : Equiv (mul entry.1 value) zero :=
        equiv_trans (mul_congr zeroWeight (equiv_refl _)) (zero_mul value)
      exact (le_congr (productZero _) (productZero _)).mpr (le_refl zero)
    · exact mul_le_mul_nonnegative (weights entry listed) (holds entry listed zeroWeight)
  have normal :
      Equiv (listSum (terms.map (fun entry => mul entry.1 row.bound))) row.bound := by
    have same := listSum_mul (terms.map Prod.fst) row.bound
    rw [List.map_map] at same
    exact equiv_trans (equiv_symm same) (equiv_trans (mul_congr total (equiv_refl _)) (one_mul _))
  exact (le_congr (dot_blend row.coefficients terms) (equiv_symm normal)).mpr
    (listSum_order terms _ _ compare)

end Thesis.Probability.Distros.RationalLinear
