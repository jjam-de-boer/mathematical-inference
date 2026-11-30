import Thesis.Probability.CountedList
import Thesis.Probability.Distros.RationalIntervalCheck

/-!
Integer-coefficient inequalities over explicit signed rational assignments.

The finite dot product exposes its last variable, so a row separates into
a pivot coefficient and a residual bound on that variable. Projection keeps
zero-pivot rows and combines every positive-pivot row with every negative-pivot
row. Positive integer multipliers cancel the eliminated coefficient without
introducing rational coefficients. Dimension, satisfaction and membership
interfaces expose the exact projected system for later soundness and lifting
proofs; construction alone is not used as a feasibility oracle.
-/

namespace Thesis.Probability.Distros.RationalLinear

/-- Integer coefficient rows act on explicit signed rational assignments.
The recursion exposes the final variable for fraction-free elimination. -/
def dot : (variables : Nat) → (Fin variables → Int) → (Fin variables → SignedRatio) → SignedRatio
  | 0, _, _ => SignedRatio.zero
  | variables + 1, coefficients, values =>
      SignedRatio.add (SignedRatio.scaleInt (coefficients (Fin.last variables)) (values (Fin.last variables)))
        (dot variables (fun i => coefficients i.castSucc) (fun i => values i.castSucc))

def extend (values : Fin variables → SignedRatio) (last : SignedRatio) : Fin (variables + 1) → SignedRatio :=
  fun i => if earlier : i.val < variables then values ⟨i.val, earlier⟩ else last

theorem extend_castSucc (values : Fin variables → SignedRatio) (last : SignedRatio) (i : Fin variables) :
    extend values last i.castSucc = values i := by
  simp only [extend, Fin.val_castSucc, dif_pos i.isLt]

theorem extend_last (values : Fin variables → SignedRatio) (last : SignedRatio) :
    extend values last (Fin.last variables) = last := by
  simp only [extend, Fin.val_last, dif_neg (Nat.lt_irrefl variables)]

theorem dot_extend (coefficients : Fin (variables + 1) → Int) (values : Fin variables → SignedRatio) (last : SignedRatio) :
    dot (variables + 1) coefficients (extend values last) =
      SignedRatio.add (SignedRatio.scaleInt (coefficients (Fin.last variables)) last)
        (dot variables (fun i => coefficients i.castSucc) values) := by
  simp only [dot, extend_last, extend_castSucc]

theorem dot_zero (variables : Nat) (values : Fin variables → SignedRatio) :
    SignedRatio.Equiv (dot variables (fun _ => 0) values) SignedRatio.zero := by
  induction variables with
  | zero => exact SignedRatio.equiv_refl _
  | succ variables ih =>
      exact SignedRatio.equiv_trans
        (SignedRatio.add_congr (SignedRatio.zero_scaleInt _) (ih (fun i => values i.castSucc))) (SignedRatio.add_zero _)

theorem dot_congr (variables : Nat) (coefficients : Fin variables → Int) (values other : Fin variables → SignedRatio)
    (same : ∀ i, SignedRatio.Equiv (values i) (other i)) :
    SignedRatio.Equiv (dot variables coefficients values) (dot variables coefficients other) := by
  induction variables with
  | zero => exact SignedRatio.equiv_refl _
  | succ variables ih =>
      exact SignedRatio.add_congr
        (SignedRatio.scaleInt_congr _ (same (Fin.last variables)))
        (ih (fun i => coefficients i.castSucc) (fun i => values i.castSucc) (fun i => other i.castSucc) (fun i => same i.castSucc))

theorem dot_add_coefficients (variables : Nat) (first second : Fin variables → Int) (values : Fin variables → SignedRatio) :
    SignedRatio.Equiv (dot variables (fun i => first i + second i) values)
      (SignedRatio.add (dot variables first values) (dot variables second values)) := by
  induction variables with
  | zero => exact SignedRatio.equiv_symm (SignedRatio.add_zero _)
  | succ variables ih =>
      exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.scaleInt_add_factor _ _ _)
        (ih (fun i => first i.castSucc) (fun i => second i.castSucc) (fun i => values i.castSucc)))
        (SignedRatio.add_interchange _ _ _ _)

theorem dot_scale_coefficients (variables : Nat) (factor : Int) (coefficients : Fin variables → Int) (values : Fin variables → SignedRatio) :
    SignedRatio.Equiv (dot variables (fun i => factor * coefficients i) values)
      (SignedRatio.scaleInt factor (dot variables coefficients values)) := by
  induction variables with
  | zero => exact SignedRatio.equiv_symm (SignedRatio.scaleInt_zero _)
  | succ variables ih =>
      exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_symm (SignedRatio.scaleInt_scaleInt _ _ _))
        (ih (fun i => coefficients i.castSucc) (fun i => values i.castSucc)))
        (SignedRatio.equiv_symm (SignedRatio.scaleInt_add _ _ _))

/-- One closed linear inequality: an integer coefficient vector and a
signed rational upper bound. Assignment values themselves may be arbitrary rationals. -/
structure Inequality (variables : Nat) where
  coefficients : Fin variables → Int
  bound : SignedRatio

def Inequality.Holds (row : Inequality variables) (values : Fin variables → SignedRatio) : Prop :=
  SignedRatio.LE (dot variables row.coefficients values) row.bound

instance (row : Inequality variables) (values : Fin variables → SignedRatio) : Decidable (row.Holds values) :=
  inferInstanceAs (Decidable (SignedRatio.LE (dot variables row.coefficients values) row.bound))

def Satisfies (rows : List (Inequality variables)) (values : Fin variables → SignedRatio) : Prop :=
  ∀ row ∈ rows, row.Holds values

instance (rows : List (Inequality variables)) (values : Fin variables → SignedRatio) : Decidable (Satisfies rows values) :=
  inferInstanceAs (Decidable (∀ row ∈ rows, row.Holds values))

def Inequality.pivot (row : Inequality (variables + 1)) : Int := row.coefficients (Fin.last variables)

def Inequality.trim (row : Inequality (variables + 1)) : Inequality variables :=
  ⟨fun i => row.coefficients i.castSucc, row.bound⟩

def Inequality.residual (row : Inequality (variables + 1)) (values : Fin variables → SignedRatio) : SignedRatio :=
  SignedRatio.sub row.bound (dot variables row.trim.coefficients values)

theorem Inequality.holds_extend_iff (row : Inequality (variables + 1)) (values : Fin variables → SignedRatio) (last : SignedRatio) :
    row.Holds (extend values last) ↔ SignedRatio.LE (SignedRatio.scaleInt row.pivot last) (row.residual values) := by
  unfold Holds
  rw [dot_extend, SignedRatio.add_le_iff_le_sub]
  rfl

/-- A projected pair combines an upper row and a lower row using positive
integer multipliers. No rational division or normalization enters elimination. -/
def combine (upper lower : Inequality (variables + 1)) : Inequality variables :=
  ⟨fun i => -lower.pivot * upper.coefficients i.castSucc + upper.pivot * lower.coefficients i.castSucc,
    SignedRatio.add (SignedRatio.scaleInt (-lower.pivot) upper.bound) (SignedRatio.scaleInt upper.pivot lower.bound)⟩

/-- Keep constraints independent of the last variable and enumerate
all lower/upper compatibility pairs. One-sided bounds need no pair. -/
def project (rows : List (Inequality (variables + 1))) : List (Inequality variables) :=
  ((rows.filter (fun row => decide (row.pivot = 0))).map Inequality.trim) ++
    (rows.filter (fun row => decide (0 < row.pivot))).flatMap (fun upper =>
      (rows.filter (fun row => decide (row.pivot < 0))).map (fun lower => combine upper lower))

open BitStream in
/-- Filter by the current pivot and emit each compatible pair. The two
filters and append operations are part of the same counted traversal.
A call to the supplied pivot and pair evaluators is charged when made.
This lets a bounded-dimensional client refine the scalar operations in
those evaluators without duplicating the projection proof. -/
def projectCounted (rows : List (Inequality (variables + 1)))
    (pivot : Inequality (variables + 1) → Counted Int)
    (pair : Inequality (variables + 1) → Inequality (variables + 1) → Counted (Inequality variables)) :
    Counted (List (Inequality variables)) :=
  let zero := Counted.filterMap (fun row =>
    let p := pivot row
    ⟨if p.value = 0 then some row.trim else none, p.visits + 3⟩) rows
  let uppers := Counted.filterMap (fun row =>
    let p := pivot row
    ⟨if 0 < p.value then some row else none, p.visits + 3⟩) rows
  let lowers := Counted.filterMap (fun row =>
    let p := pivot row
    ⟨if p.value < 0 then some row else none, p.visits + 3⟩) rows
  let pairs := Counted.flatMap (fun upper => Counted.map (pair upper) lowers.value) uppers.value
  let output := Counted.append zero.value pairs.value
  ⟨output.value, zero.visits + uppers.visits + lowers.visits + pairs.visits + output.visits + 4⟩

open BitStream in
theorem projectCounted_value (rows : List (Inequality (variables + 1)))
    (pivot : Inequality (variables + 1) → Counted Int)
    (pair : Inequality (variables + 1) → Inequality (variables + 1) → Counted (Inequality variables))
    (pivots : ∀ row, (pivot row).value = row.pivot)
    (pairs : ∀ upper lower, (pair upper lower).value = combine upper lower) :
    (projectCounted rows pivot pair).value = project rows := by
  simp only [projectCounted, project, Counted.append_value, Counted.flatMap_value, Counted.map_value,
    Counted.filterMap_value, pivots, pairs]
  have zero : rows.filterMap (fun row => if row.pivot = 0 then some row.trim else none) =
      (rows.filter (fun row => decide (row.pivot = 0))).map Inequality.trim := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      by_cases selected : row.pivot = 0 <;> simp [selected, ih]
  have up : rows.filterMap (fun row => if 0 < row.pivot then some row else none) =
      rows.filter (fun row => decide (0 < row.pivot)) := by
    clear zero
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      by_cases selected : 0 < row.pivot <;> simp [selected, ih]
  have down : rows.filterMap (fun row => if row.pivot < 0 then some row else none) =
      rows.filter (fun row => decide (row.pivot < 0)) := by
    clear zero up
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      by_cases selected : row.pivot < 0 <;> simp [selected, ih]
  rw [zero, up, down]

theorem project_zero_mem (rows : List (Inequality (variables + 1))) (row : Inequality (variables + 1))
    (member : row ∈ rows) (zero : row.pivot = 0) : row.trim ∈ project rows :=
  List.mem_append_left _ (List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨member, decide_eq_true zero⟩, rfl⟩)

theorem project_pair_mem (rows : List (Inequality (variables + 1))) (upper lower : Inequality (variables + 1))
    (upperMember : upper ∈ rows) (lowerMember : lower ∈ rows) (positive : 0 < upper.pivot) (negative : lower.pivot < 0) :
    combine upper lower ∈ project rows :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨upper, List.mem_filter.mpr ⟨upperMember, decide_eq_true positive⟩,
    List.mem_map.mpr ⟨lower, List.mem_filter.mpr ⟨lowerMember, decide_eq_true negative⟩, rfl⟩⟩)

end Thesis.Probability.Distros.RationalLinear
