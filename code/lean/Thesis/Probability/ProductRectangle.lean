import Thesis.Probability.PositiveRatio

/-!
Arbitrary positive rational ratios appear together in a normalized
product test. Raw row weights are proportional to `[d,d,n]` in the
reference and `[n,d,d]` in the report. The column construction is the
same. The common raw total can be divided out without changing any
likelihood ratio or the order of the separable objective scores.
-/

namespace Thesis.Probability.ProductUpdateVariation

def referenceWeight (ratio : PositiveRatio) (i : Fin 3) : Nat :=
  if i = 2 then ratio.num else ratio.den

def reportedWeight (ratio : PositiveRatio) (i : Fin 3) : Nat :=
  if i = 0 then ratio.num else ratio.den

theorem reference_positive (ratio : PositiveRatio) (i : Fin 3) : 0 < referenceWeight ratio i := by
  unfold referenceWeight
  split
  · exact ratio.num_pos
  · exact ratio.den_pos

theorem reported_positive (ratio : PositiveRatio) (i : Fin 3) : 0 < reportedWeight ratio i := by
  unfold reportedWeight
  split
  · exact ratio.num_pos
  · exact ratio.den_pos

theorem weights_have_same_total (ratio : PositiveRatio) :
    referenceWeight ratio 0 + referenceWeight ratio 1 + referenceWeight ratio 2 =
      reportedWeight ratio 0 + reportedWeight ratio 1 + reportedWeight ratio 2 := by
  simp [referenceWeight, reportedWeight]
  omega

def reference (a b : PositiveRatio) (i j : Fin 3) : Nat :=
  referenceWeight a i * referenceWeight b j

def product (a b : PositiveRatio) (i j : Fin 3) : Nat :=
  reportedWeight a i * reportedWeight b j

theorem reference_cell_positive (a b : PositiveRatio) (i j : Fin 3) : 0 < reference a b i j :=
  Nat.mul_pos (reference_positive a i) (reference_positive b j)

theorem product_cell_positive (a b : PositiveRatio) (i j : Fin 3) : 0 < product a b i j :=
  Nat.mul_pos (reported_positive a i) (reported_positive b j)

def productRatio (a b : PositiveRatio) (i j : Fin 3) : PositiveRatio :=
  ⟨product a b i j, reference a b i j, product_cell_positive a b i j, reference_cell_positive a b i j⟩

theorem four_ratios (a b : PositiveRatio) :
    PositiveRatio.Equiv (productRatio a b 0 0) (a.mul b) ∧
      PositiveRatio.Equiv (productRatio a b 0 1) a ∧
      PositiveRatio.Equiv (productRatio a b 1 0) b ∧
      PositiveRatio.Equiv (productRatio a b 1 1) PositiveRatio.one := by
  simp [productRatio, PositiveRatio.Equiv, PositiveRatio.mul, PositiveRatio.one, PositiveRatio.toQProb,
    QProb.Equiv, reference, product, referenceWeight, reportedWeight,
    Nat.mul_left_comm, Nat.mul_comm]

/-- Add t at two opposite corners and subtract t at the other two. -/
def direction (i j : Fin 3) : Int :=
  if i = 2 ∨ j = 2 then 0 else if i = j then 1 else -1

theorem direction_row (i : Fin 3) : direction i 0 + direction i 1 + direction i 2 = 0 := by
  have indexed : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases indexed i with rfl | rfl | rfl <;> decide +kernel

theorem direction_symm (i j : Fin 3) : direction i j = direction j i := by
  simp only [direction, or_comm, eq_comm]

theorem direction_column (j : Fin 3) : direction 0 j + direction 1 j + direction 2 j = 0 := by
  rw [direction_symm 0 j, direction_symm 1 j, direction_symm 2 j]
  exact direction_row j

end Thesis.Probability.ProductUpdateVariation
