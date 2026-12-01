import Thesis.Probability.Distros.FiniteGridMoments
import Thesis.Probability.FiniteVectorWitness

/-!
# Exact elimination at an equality pivot

Opposing rows with opposite bounds fix the eliminated coordinate to
one value. Pair every upper row with the fixed lower row and every lower
row with the fixed upper row. These pairs and unchanged zero-pivot rows
form a literal subsystem of the full projection. A satisfying assignment
extends at the fixed coordinate, which restores all omitted pairs.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

/-- Store the integer coefficients once. Eliminating a coordinate can
otherwise leave several layers of functions that repeatedly evaluate
the same native response, even for a four-cell grid. -/
def Inequality.storeCoefficients (row : Inequality n) : Inequality n :=
  let entries := vectorOfFn row.coefficients
  ⟨fun index => entries[index.val], row.bound⟩

theorem Inequality.storeCoefficients_eq (row : Inequality n) : row.storeCoefficients = row := by
  cases row with
  | mk coefficients bound =>
    change (Inequality.mk (fun index : Fin n => (vectorOfFn coefficients)[index.val]) bound) =
      Inequality.mk coefficients bound
    congr
    funext index
    exact getElem_vectorOfFn coefficients index.isLt

def storeRows (rows : List (Inequality n)) : List (Inequality n) := rows.map Inequality.storeCoefficients

theorem storeRows_eq (rows : List (Inequality n)) : storeRows rows = rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    change row.storeCoefficients :: storeRows rest = row :: rest
    rw [row.storeCoefficients_eq, ih]

/-- Pruning sees stored coordinates, while the result still certifies
membership in and implication of the literal input rows. -/
def pruneStored (rows : List (Inequality n)) : PrunedRows rows :=
  storeRows_eq rows ▸ prune (storeRows rows)

private def Opposite (upper lower : Inequality (n + 1)) : Prop :=
  (∀ i, lower.coefficients i = -upper.coefficients i) ∧ Equiv lower.bound (neg upper.bound)

private instance (upper lower : Inequality (n + 1)) : Decidable (Opposite upper lower) := by
  unfold Opposite
  infer_instance

private structure Pivot (rows : List (Inequality (n + 1))) where
  upper : Inequality (n + 1)
  lower : Inequality (n + 1)
  upperListed : upper ∈ rows
  lowerListed : lower ∈ rows
  positive : 0 < upper.pivot
  opposite : Opposite upper lower

private def findLower (rows : List (Inequality (n + 1))) (upper : {row // row ∈ rows})
    (positive : 0 < upper.val.pivot) : Option (Pivot rows) := by
  cases found : rows.attach.find? (fun lower => decide (Opposite upper.val lower.val)) with
  | none => exact none
  | some lower =>
    exact some ⟨upper.val, lower.val, upper.property, lower.property, positive,
      of_decide_eq_true (List.find?_some (p := fun lower : {r // r ∈ rows} =>
        decide (Opposite upper.val lower.val)) found)⟩

private def findPivot (rows : List (Inequality (n + 1))) : Option (Pivot rows) :=
  rows.attach.findSome? (fun upper =>
    if positive : 0 < upper.val.pivot then findLower rows upper positive else none)

private theorem Pivot.negPivot {rows : List (Inequality (n + 1))} (p : Pivot rows) :
    -p.lower.pivot = p.upper.pivot := by
  have equal := p.opposite.1 (Fin.last n)
  change p.lower.pivot = -p.upper.pivot at equal
  omega

private theorem Pivot.negative {rows : List (Inequality (n + 1))} (p : Pivot rows) : p.lower.pivot < 0 := by
  have equal := p.negPivot
  have positive := p.positive
  omega

private theorem Pivot.endpoints {rows : List (Inequality (n + 1))} (p : Pivot rows) (values : Fin n → SignedRatio) :
    Equiv (p.lower.lowerValue values) (p.upper.upperValue values) := by
  have coefficients : p.lower.trim.coefficients = fun i => -p.upper.trim.coefficients i :=
    funext (fun i => p.opposite.1 i.castSucc)
  have oppositeDot : Equiv (dot n p.lower.trim.coefficients values)
      (neg (dot n p.upper.trim.coefficients values)) := by
    rw [coefficients]
    exact dot_neg_coefficients n _ _
  have residual : Equiv (p.lower.residual values) (neg (p.upper.residual values)) := by
    unfold Inequality.residual sub
    refine equiv_trans (add_congr p.opposite.2 (neg_congr oppositeDot)) ?_
    exact equiv_symm (neg_add _ _)
  unfold Inequality.lowerValue Inequality.upperValue
  simp only [dif_pos p.negative, dif_pos p.positive, p.negPivot]
  exact divideNat_congr (equiv_trans (neg_congr residual) (neg_neg _)) _ _

private def fixedProjection (rows : List (Inequality (n + 1))) (p : Pivot rows) : List (Inequality n) :=
  ((rows.filter (fun row => decide (row.pivot = 0))).map Inequality.trim ++
    (rows.filter (fun row => decide (row.pivot < 0))).map (combine p.upper ·)) ++
    (rows.filter (fun row => decide (0 < row.pivot))).map (fun upper => combine upper p.lower)

private theorem fixedProjection_subset (rows : List (Inequality (n + 1))) (p : Pivot rows) :
    ∀ row ∈ fixedProjection rows p, row ∈ project rows := by
  intro row listed
  rcases List.mem_append.mp listed with zeroOrLower | upperSide
  · rcases List.mem_append.mp zeroOrLower with zeroSide | lowerSide
    · exact List.mem_append_left _ zeroSide
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p.upper,
        List.mem_filter.mpr ⟨p.upperListed, decide_eq_true p.positive⟩, lowerSide⟩)
  · obtain ⟨upper, member, rfl⟩ := List.mem_map.mp upperSide
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨upper, member,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨p.lowerListed, decide_eq_true p.negative⟩)⟩)

private theorem fixedProjection_restores (rows : List (Inequality (n + 1))) (p : Pivot rows)
    (values : Fin n → SignedRatio) (fits : Satisfies (fixedProjection rows p) values) :
    Satisfies (project rows) values := by
  let last := p.upper.upperValue values
  apply project_sound rows values last
  intro row member
  by_cases positive : 0 < row.pivot
  · have constrain : LE (p.lower.lowerValue values) (row.upperValue values) :=
      (combine_holds_iff row p.lower values positive p.negative).mp
        (fits _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨member, decide_eq_true positive⟩))))
    exact (row.holds_upper_iff values last positive).mpr
      ((le_congr (p.endpoints values) (equiv_refl _)).mp constrain)
  · by_cases negative : row.pivot < 0
    · have kept : combine p.upper row ∈ fixedProjection rows p :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨member, decide_eq_true negative⟩)))
      exact (row.holds_lower_iff values last negative).mpr
        ((combine_holds_iff p.upper row values p.positive negative).mp (fits _ kept))
    · have zero : row.pivot = 0 := by omega
      have kept : row.trim ∈ fixedProjection rows p :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨member, decide_eq_true zero⟩)))
      exact (row.holds_zero_iff values last zero).mpr (fits _ kept)

/-- Use only the pairs with the fixed upper or lower endpoint when
an equality pivot is available. The general Fourier–Motzkin projection
remains the complete branch for all other inputs. -/
def restrictProjection (rows : List (Inequality (n + 1))) : PrunedRows (project rows) :=
  match findPivot rows with
  | none => ⟨project rows, fun _ h => h, fun _ h => h⟩
  | some p => ⟨fixedProjection rows p, fixedProjection_subset rows p, fixedProjection_restores rows p⟩

theorem restrictProjection_zero_mem (rows : List (Inequality (n + 1))) (row : Inequality (n + 1))
    (listed : row ∈ rows) (fixed : row.pivot = 0) : row.trim ∈ (restrictProjection rows).rows := by
  unfold restrictProjection
  cases findPivot rows with
  | none => exact project_zero_mem rows row listed fixed
  | some _ =>
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, decide_eq_true fixed⟩)))

end Thesis.Probability.Distros.RationalLinear
