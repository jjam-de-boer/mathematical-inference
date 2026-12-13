import Thesis.Probability.Distros.RationalLinearRadon
import Thesis.Probability.Distros.RationalLinearSolve

/-!
# Constructive finite Helly certificates for rational row groups

Each group is a closed polyhedron. Delete a group whenever the remaining
groups are already inconsistent. If every deletion has a witness, the
group count is at most the number of affine coordinates plus one.
Otherwise the deletion witnesses have two Radon mixtures with equal
values. For any one group, one of the two mixtures omits its deletion
witness, so the common mixture satisfies that group.

The bound counts groups. The deletion search may perform many exact
feasibility checks and carries no polynomial running-time claim.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

private def deleteGroup (groups : List A) (selected : Fin groups.length) : List A :=
  ((List.finRange groups.length).filter (· != selected)).map groups.get

private theorem mem_omit {groups : List A} {selected index : Fin groups.length}
    (different : index ≠ selected) : groups.get index ∈ deleteGroup groups selected :=
  List.mem_map.mpr ⟨index, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [different]⟩, rfl⟩

private theorem omit_subset {groups : List A} {selected : Fin groups.length}
    {group : A} (listed : group ∈ deleteGroup groups selected) : group ∈ groups := by
  obtain ⟨index, _, rfl⟩ := List.mem_map.mp listed
  exact List.getElem_mem index.isLt

private theorem omit_shorter (groups : List A) (selected : Fin groups.length) :
    (deleteGroup groups selected).length < groups.length := by
  have less := AffineSupportReduction.filter_length_lt_of_rejected (List.finRange groups.length)
    (· != selected) selected (List.mem_finRange _) (by simp)
  simpa only [deleteGroup, List.length_map, List.length_finRange] using less

private inductive Deletion (rows : A → List (Inequality n)) (groups : List A)
    (remaining : List (Fin groups.length)) where
  | redundant (index : Fin groups.length)
      (refutes : Infeasibility n ((deleteGroup groups index).flatMap rows))
  | necessary (witness : ∀ index ∈ remaining,
      {point : Fin n → SignedRatio // Satisfies ((deleteGroup groups index).flatMap rows) point})

private def checkDeletions (rows : A → List (Inequality n)) (groups : List A) :
    (remaining : List (Fin groups.length)) → Deletion rows groups remaining
  | [] => .necessary (fun _ listed => False.elim (List.not_mem_nil listed))
  | index :: later =>
    match solvePruned n ((deleteGroup groups index).flatMap rows) with
    | .infeasible excluded => .redundant index excluded
    | .feasible point fits =>
      match checkDeletions rows groups later with
      | .redundant other excluded => .redundant other excluded
      | .necessary witnesses =>
        .necessary (fun other listed => by
          by_cases same : other = index
          · subst other
            exact ⟨point, fits⟩
          · exact witnesses other ((List.mem_cons.mp listed).resolve_left same))

private theorem necessary_bound (rows : A → List (Inequality n)) (groups : List A)
    (inconsistent : Infeasibility n (groups.flatMap rows))
    (witnesses : ∀ index ∈ List.finRange groups.length,
      {point : Fin n → SignedRatio // Satisfies ((deleteGroup groups index).flatMap rows) point}) :
    groups.length ≤ n + 1 := by
  apply Nat.le_of_not_gt
  intro large
  let points (index : Fin groups.length) := (witnesses index (List.mem_finRange _)).val
  let radon := radonMixtures points large
  let common := blend (indexedTerms points radon.left)
  have fitsAt (index : Fin groups.length) (row : Inequality n) (inGroup : row ∈ rows (groups.get index))
      (weights : Fin groups.length → SignedRatio)
      (nonnegative : ∀ j, Nonnegative (weights j))
      (total : Equiv (listSum ((List.finRange groups.length).map weights)) one)
      (omits : Equiv (weights index) zero) : row.Holds (blend (indexedTerms points weights)) := by
    apply row.holds_blend
    · intro entry listed
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp listed
      exact nonnegative j
    · simpa only [indexedTerms, List.map_map, Function.comp_def] using total
    · intro entry listed positive
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp listed
      have different : index ≠ j := fun same => positive (same ▸ omits)
      exact (witnesses j (List.mem_finRange _)).property row (List.mem_flatMap.mpr
        ⟨groups.get index, mem_omit different, inGroup⟩)
  apply inconsistent.not_exists
  refine ⟨common, fun row listed => ?_⟩
  obtain ⟨group, member, inGroup⟩ := List.mem_flatMap.mp listed
  obtain ⟨i, bounded, rfl⟩ := List.getElem_of_mem member
  let index : Fin groups.length := ⟨i, bounded⟩
  rcases radon.disjoint index with leftZero | rightZero
  · exact fitsAt index row inGroup radon.left radon.left_nonnegative radon.left_total leftZero
  · have right := fitsAt index row inGroup radon.right radon.right_nonnegative radon.right_total rightZero
    exact (le_congr (dot_congr n row.coefficients _ _ radon.agrees) (equiv_refl _)).mpr right

structure SmallRowObstruction (rows : A → List (Inequality n)) (groups : List A) where
  selected : List A
  subset : ∀ group ∈ selected, group ∈ groups
  bound : selected.length ≤ n + 1
  refutes : Infeasibility n (selected.flatMap rows)

/-- Extract a checked certificate over at most `n + 1` input groups.
Replay uses the ordinary exact rational infeasibility trace. -/
def smallRowObstruction (rows : A → List (Inequality n)) (groups : List A)
    (inconsistent : Infeasibility n (groups.flatMap rows)) : SmallRowObstruction rows groups :=
  match checkDeletions rows groups (List.finRange groups.length) with
  | .necessary witnesses =>
    ⟨groups, fun _ listed => listed, necessary_bound rows groups inconsistent witnesses, inconsistent⟩
  | .redundant index refutes =>
    let remaining := smallRowObstruction rows (deleteGroup groups index) refutes
    ⟨remaining.selected, fun group listed => omit_subset (remaining.subset group listed),
      remaining.bound, remaining.refutes⟩
termination_by groups.length
decreasing_by exact omit_shorter groups index

end Thesis.Probability.Distros.RationalLinear
