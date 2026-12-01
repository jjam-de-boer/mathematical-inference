import Thesis.Probability.Distros.RationalLinearPrefixProjection
import Thesis.Probability.Distros.RationalLinearStrict
import Thesis.Probability.Distros.TwoCopyLinearRows

/-!
# Exact images and containment of rational polyhedra

The retained block holds the target coordinates of an integer linear
map. For each target coordinate, two rows equate that coordinate with
its evaluation on the source block. Projection eliminates only the
source block and constructive lifting recovers a full preimage.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

private def imageSystem (source : List (Inequality n)) (map : Fin m → Fin n → Int) :
    List (Inequality (m + n)) :=
  -- Try the graph equations before the other equalities when choosing
  -- pivots. A single-source target can then substitute its source directly.
  storeRows ((List.finRange m).flatMap (fun i => blockEqualityRows (fun j => if j = i then 1 else 0) (map i)) ++
    source.map (Inequality.rightBlock m))

private theorem imageSystem_iff (source : List (Inequality n)) (map : Fin m → Fin n → Int)
    (whole : Fin (m + n) → SignedRatio) :
    Satisfies (imageSystem source map) whole ↔
      Satisfies source (fun j => whole (j.natAdd m)) ∧
      ∀ i, Equiv (whole (i.castAdd n)) (dot n (map i) (fun j => whole (j.natAdd m))) := by
  rw [imageSystem, storeRows_eq]
  have equality (i : Fin m) :=
    (blockEqualityRows_iff (fun j => if j = i then 1 else 0) (map i) whole).trans
      (Iff.intro
        (fun same => equiv_trans (equiv_symm (dot_unit m i (fun j => whole (j.castAdd n)))) same)
        (fun same => equiv_trans (dot_unit m i (fun j => whole (j.castAdd n))) same))
  constructor
  · intro rows
    exact ⟨fun row listed => (row.rightBlock_iff m whole).mp
      (rows _ (List.mem_append_right _ (List.mem_map_of_mem listed))),
      fun i => (equality i).mp (fun row listed => rows row (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, listed⟩)))⟩
  · rintro ⟨fits, agrees⟩ row listed
    rcases List.mem_append.mp listed with inGraph | inSource
    · obtain ⟨i, _, member⟩ := List.mem_flatMap.mp inGraph
      exact (equality i).mpr (agrees i) row member
    · obtain ⟨original, member, rfl⟩ := List.mem_map.mp inSource
      exact (original.rightBlock_iff m whole).mpr (fits original member)

def imageRows (source : List (Inequality n)) (map : Fin m → Fin n → Int) : List (Inequality m) :=
  projectPrefix m n (imageSystem source map)

theorem imageRows_sound (source : List (Inequality n)) (map : Fin m → Fin n → Int)
    (target : Fin m → SignedRatio) (values : Fin n → SignedRatio)
    (fits : Satisfies source values) (image : ∀ i, Equiv (target i) (dot n (map i) values)) :
    Satisfies (imageRows source map) target := by
  let whole : Fin (m + n) → SignedRatio := Fin.addCases target values
  have left : (fun i : Fin m => whole (i.castAdd n)) = target := by
    funext i
    simp only [whole, Fin.addCases_left]
  have right : (fun i : Fin n => whole (i.natAdd m)) = values := by
    funext i
    simp only [whole, Fin.addCases_right]
  have holds := (imageSystem_iff source map whole).mpr (by
    rw [right]
    exact ⟨fits, fun i => (congrFun left i).symm ▸ image i⟩)
  rw [← left]
  exact projectPrefix_sound m n (imageSystem source map) whole holds

/-- Lift any target point in the exact image to a source point. Coordinate
matching uses rational equivalence, so the two displayed fractions may
use different denominators. -/
def liftImage (source : List (Inequality n)) (map : Fin m → Fin n → Int)
    (target : Fin m → SignedRatio) (inImage : Satisfies (imageRows source map) target) :
    {values : Fin n → SignedRatio // Satisfies source values ∧ ∀ i, Equiv (target i) (dot n (map i) values)} := by
  let whole := liftPrefix m n (imageSystem source map) target inImage
  let parts := (imageSystem_iff source map whole.val).mp whole.property.1
  refine ⟨fun i => whole.val (i.natAdd m), parts.1, fun i => ?_⟩
  exact whole.property.2 i ▸ parts.2 i

theorem imageRows_iff (source : List (Inequality n)) (map : Fin m → Fin n → Int)
    (target : Fin m → SignedRatio) :
    Satisfies (imageRows source map) target ↔
      ∃ values, Satisfies source values ∧ ∀ i, Equiv (target i) (dot n (map i) values) :=
  ⟨fun valid => let lifted := liftImage source map target valid; ⟨lifted.val, lifted.property⟩,
    fun ⟨values, fits, exactImage⟩ => imageRows_sound source map target values fits exactImage⟩

inductive ContainmentCheck (inner outer : List (Inequality n)) where
  | included (proof : ∀ point, Satisfies inner point → Satisfies outer point)
  | excluded (point : Fin n → SignedRatio) (fits : Satisfies inner point)
      (obstruction : Inequality n) (listed : obstruction ∈ outer) (violates : ¬ obstruction.Holds point)

private def reflected (row : Inequality n) : Inequality n :=
  ⟨fun i => -row.coefficients i, neg row.bound⟩

private theorem strict_reflected_iff (row : Inequality n) (point : Fin n → SignedRatio) :
    (reflected row).Strict point ↔ ¬ row.Holds point := by
  refine ((reflected row).strict_iff point).trans ?_
  exact not_congr ((le_congr (equiv_refl _) (dot_neg_coefficients n row.coefficients point)).trans
    (neg_le_neg_iff _ _))

private inductive RowImplication (inner : List (Inequality n)) (row : Inequality n) where
  | follows (proof : ∀ values, Satisfies inner values → row.Holds values)
  | fails (values : Fin n → SignedRatio) (fits : Satisfies inner values) (violates : ¬ row.Holds values)

private def checkImplication (inner : List (Inequality n)) (row : Inequality n) : RowImplication inner row :=
  if immediate : ∃ known ∈ inner, Dominates known row then
    .follows (fun values fits => by
      obtain ⟨known, listed, tighter⟩ := immediate
      exact holds_of_dominates tighter (fits known listed))
  else
    match checkStrict inner [reflected row] with
    | .feasible values fits strict =>
      .fails values fits ((strict_reflected_iff row values).mp (strict _ (List.mem_cons_self ..)))
    | .excluded noViolation => .follows (fun values fits => by
      by_cases holds : row.Holds values
      · exact holds
      · exact False.elim (noViolation ⟨values, fits, fun candidate member =>
          List.mem_singleton.mp member ▸ (strict_reflected_iff row values).mpr holds⟩))

/-- Test containment row by row. A failed bound is a strict violation of
an outer row. Strict feasibility returns an actual rational point of the
inner polyhedron, even when the violation can be arbitrarily small. -/
private def checkStoredContainment (inner : List (Inequality n)) :
    (outer : List (Inequality n)) → ContainmentCheck inner outer
  | [] => .included (fun _ _ _ member => False.elim (List.not_mem_nil member))
  | row :: rest =>
    match checkImplication inner row with
    | .fails values fits violates => .excluded values fits row (List.mem_cons_self ..) violates
    | .follows holds =>
      match checkStoredContainment inner rest with
      | .excluded values fits obstruction member fails =>
        .excluded values fits obstruction (List.mem_cons_of_mem _ member) fails
      | .included remaining => .included (by
          intro values fits required listed
          exact (List.mem_cons.mp listed).elim (fun equal => equal ▸ holds values fits)
            (remaining values fits required))

def checkContainment (inner outer : List (Inequality n)) : ContainmentCheck inner outer :=
  storeRows_eq inner ▸ checkStoredContainment (storeRows inner) outer

end Thesis.Probability.Distros.RationalLinear
