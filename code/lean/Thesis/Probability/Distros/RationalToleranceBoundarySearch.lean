import Thesis.Probability.Distros.RationalToleranceBoundary
import Thesis.Probability.Distros.RationalLinearStrict
import Thesis.Probability.Distros.RationalRowSpan

/-!
# Executable tolerance-boundary criterion

Find which baseline rows are universal equalities. Their normals define
the direction space. The remaining rows must be strict at a relative-
interior point. Intersect that open baseline with each closed safety
boundary, then check its row span using only the universal equalities
and the readings. A separating direction lifts to an actual ambiguous
pair by the tolerance-boundary theorem.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

private def opposite (row : Inequality n) : Inequality n :=
  ⟨fun i => -row.coefficients i, neg row.bound⟩

private theorem opposite_holds (row : Inequality n) (values : Assignment n) :
    (opposite row).Holds values ↔ LE row.bound (dot n row.coefficients values) :=
  (le_congr (dot_neg_coefficients n row.coefficients values) (equiv_refl _)).trans (neg_le_neg_iff _ _)

private theorem strict_excludes_tight (row : Inequality n) (values : Assignment n)
    (strict : row.Strict values) (tight : row.Tight values) : False :=
  (row.strict_iff _).mp strict ((le_congr (equiv_refl _) (equiv_symm tight)).mp (le_refl _))

private def SameRow (left right : Inequality n) : Prop :=
  (∀ i, left.coefficients i = right.coefficients i) ∧ Equiv left.bound right.bound

private instance (left right : Inequality n) : Decidable (SameRow left right) := by
  unfold SameRow
  infer_instance

private theorem SameRow.holds {left right : Inequality n} (same : SameRow left right)
    (values : Assignment n) : left.Holds values ↔ right.Holds values := by
  have coefficients := funext same.1
  change LE (dot n left.coefficients values) left.bound ↔ LE (dot n right.coefficients values) right.bound
  rw [coefficients]
  exact le_congr (equiv_refl _) same.2

/-- A feasible sample can discharge any row that is already strict there.
Literal opposing rows are certified tight without invoking projection. -/
private def decideTight (baseline : List (Inequality n)) (row : Inequality n) (listed : row ∈ baseline)
    (sample : Assignment n) (fits : Satisfies baseline sample) : Decidable (AlwaysTight baseline row) :=
  if strict : row.Strict sample then isFalse fun tight => strict_excludes_tight row sample strict (tight sample fits)
  else if paired : ∃ other ∈ baseline, SameRow other (opposite row) then
    isTrue (by
      obtain ⟨other, member, same⟩ := paired
      intro values valid
      exact equiv_of_le_of_le (valid row listed) ((opposite_holds row values).mp
        ((same.holds values).mp (valid other member))))
  else
    match checkStrict baseline [row] with
    | .feasible values valid positive =>
      isFalse (fun tight => strict_excludes_tight row values (positive row (List.mem_cons_self ..)) (tight _ valid))
    | .excluded refutes => isTrue (by
        intro values valid
        apply row.tight_of_holds_not_strict values (valid row listed)
        intro strict
        exact refutes ⟨values, valid, fun candidate member => List.mem_singleton.mp member ▸ strict⟩)

private structure BaselineRows (baseline candidates : List (Inequality n)) where
  fixed : List (Inequality n)
  openRows : List (Inequality n)
  covers : ∀ row ∈ candidates, row ∈ fixed ∨ row ∈ openRows
  fixed_iff : ∀ row, row ∈ fixed ↔ row ∈ candidates ∧ AlwaysTight baseline row
  open_iff : ∀ row, row ∈ openRows ↔ row ∈ candidates ∧ ¬ AlwaysTight baseline row

private def describe (baseline : List (Inequality n)) (sample : Assignment n) (fits : Satisfies baseline sample) :
    (candidates : List (Inequality n)) → (∀ row ∈ candidates, row ∈ baseline) → BaselineRows baseline candidates
  | [], _ => ⟨[], [], fun _ h => False.elim (List.not_mem_nil h),
      fun row => ⟨fun h => False.elim (List.not_mem_nil h), And.left⟩,
      fun row => ⟨fun h => False.elim (List.not_mem_nil h), And.left⟩⟩
  | row :: rest, included => by
    let tail := describe baseline sample fits rest (fun other member => included other (List.mem_cons_of_mem _ member))
    match decideTight baseline row (included row (List.mem_cons_self ..)) sample fits with
    | isTrue tight =>
      refine ⟨row :: tail.fixed, tail.openRows, ?_, ?_, ?_⟩
      · intro other member
        rcases List.mem_cons.mp member with equal | later
        · exact Or.inl (List.mem_cons.mpr (Or.inl equal))
        · exact (tail.covers other later).imp (List.mem_cons_of_mem _) id
      · intro other
        rw [List.mem_cons, tail.fixed_iff, List.mem_cons]
        constructor
        · rintro (rfl | ⟨later, constant⟩)
          · exact ⟨Or.inl rfl, tight⟩
          · exact ⟨Or.inr later, constant⟩
        · rintro ⟨rfl | later, constant⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨later, constant⟩
      · intro other
        rw [tail.open_iff, List.mem_cons]
        exact ⟨fun ⟨later, loose⟩ => ⟨Or.inr later, loose⟩, fun ⟨listed, loose⟩ =>
          ⟨listed.resolve_left (fun same => loose (same.symm ▸ tight)), loose⟩⟩
    | isFalse loose =>
      refine ⟨tail.fixed, row :: tail.openRows, ?_, ?_, ?_⟩
      · intro other member
        rcases List.mem_cons.mp member with equal | later
        · exact Or.inr (List.mem_cons.mpr (Or.inl equal))
        · exact (tail.covers other later).imp id (List.mem_cons_of_mem _)
      · intro other
        rw [tail.fixed_iff, List.mem_cons]
        exact ⟨fun ⟨later, tight⟩ => ⟨Or.inr later, tight⟩, fun ⟨listed, tight⟩ =>
          ⟨listed.resolve_left (fun same => loose (same ▸ tight)), tight⟩⟩
      · intro other
        rw [List.mem_cons, tail.open_iff, List.mem_cons]
        constructor
        · rintro (rfl | ⟨later, varying⟩)
          · exact ⟨Or.inl rfl, loose⟩
          · exact ⟨Or.inr later, varying⟩
        · rintro ⟨rfl | later, varying⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨later, varying⟩

private theorem BaselineRows.interior_iff {baseline : List (Inequality n)} (desc : BaselineRows baseline baseline)
    (values : Assignment n) :
    RelativeInterior baseline values ↔ Satisfies baseline values ∧ ∀ row ∈ desc.openRows, row.Strict values := by
  constructor
  · intro inside
    refine ⟨inside.1, fun row listed => ?_⟩
    obtain ⟨member, varies⟩ := (desc.open_iff row).mp listed
    exact (inside.2 row member).resolve_right varies
  · intro strict
    exact ⟨strict.1, fun row listed => (desc.covers row listed).elim
      (fun fixed => Or.inr ((desc.fixed_iff row).mp fixed).2) (fun loose => Or.inl (strict.2 row loose))⟩

private inductive InteriorSafe (baseline safety : List (Inequality n)) where
  | found (values : Assignment n) (inside : RelativeInterior baseline values) (safe : Satisfies safety values)
  | absent (excluded : ¬ ∃ values, RelativeInterior baseline values ∧ Satisfies safety values)

private def findInteriorSafe {baseline : List (Inequality n)} (desc : BaselineRows baseline baseline)
    (safety : List (Inequality n)) (seed : Assignment n) (fits : Satisfies baseline seed)
    (safe : Satisfies safety seed) : InteriorSafe baseline safety :=
  if pos : ∀ row ∈ desc.openRows, row.Strict seed then
    .found seed ((desc.interior_iff _).mpr ⟨fits, pos⟩) safe
  else
    match checkStrict (baseline ++ safety) desc.openRows with
    | .feasible values closed positive =>
      .found values ((desc.interior_iff _).mpr
        ⟨fun row h => closed row (List.mem_append_left _ h), positive⟩)
        (fun row h => closed row (List.mem_append_right _ h))
    | .excluded refutes =>
      .absent (fun ⟨values, inside, holds⟩ =>
        refutes ⟨values, fun row h => (List.mem_append.mp h).elim (inside.1 row) (holds row),
          ((desc.interior_iff values).mp inside).2⟩)

private inductive Activity (baseline safety : List (Inequality n)) (row : Inequality n) where
  | active (point : Assignment n) (inside : RelativeInterior baseline point)
      (safe : Satisfies safety point) (tight : row.Tight point)
  | inactive (excluded : ¬ ActiveBoundary baseline safety row)

private def checkActivity {baseline safety : List (Inequality n)} (desc : BaselineRows baseline baseline)
    (row : Inequality n) (listed : row ∈ safety) (seed : Assignment n)
    (inside : RelativeInterior baseline seed) (safe : Satisfies safety seed) : Activity baseline safety row :=
  if tight : row.Tight seed then .active seed inside safe tight
  else
    match checkStrict ((baseline ++ safety) ++ [opposite row]) desc.openRows with
    | .feasible point fits strict =>
      let interior := (desc.interior_iff point).mpr
        ⟨fun other h => fits other (List.mem_append_left _ (List.mem_append_left _ h)), strict⟩
      let holds := fun other h => fits other (List.mem_append_left _ (List.mem_append_right _ h))
      .active point interior holds (equiv_of_le_of_le (holds row listed)
        ((opposite_holds row point).mp (fits _ (List.mem_append_right _ (List.mem_cons_self ..)))))
    | .excluded refutes =>
      .inactive (fun ⟨point, valid, holds, equality⟩ => refutes
        ⟨point, fun other h => by
          rcases List.mem_append.mp h with combined | last
          · exact (List.mem_append.mp combined).elim (valid.1 other) (holds other)
          · have equal := List.mem_singleton.mp last
            subst other
            exact (opposite_holds row point).mpr
              ((le_congr (equiv_refl _) (equiv_symm equality)).mp (le_refl _)),
          ((desc.interior_iff point).mp valid).2⟩)

private def KeepsRows (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int))
    (rows : List (Inequality n)) : Prop :=
  ∀ row ∈ rows, ActiveBoundary baseline safety row → ∀ direction,
    AffineDirection baseline direction → Invisible measurements direction →
      Equiv (dot n row.coefficients direction) zero

private inductive RowCheck (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int))
    (rows : List (Inequality n)) where
  | keeps (preserves : KeepsRows baseline safety measurements rows)
  | ambiguous (witness : RowAmbiguity baseline safety measurements)

/-- A row that already lies in the span is harmless whether or not it
is active. Invoke strict boundary feasibility only for separating rows. -/
private def checkOne {baseline safety : List (Inequality n)} (desc : BaselineRows baseline baseline)
    (measurements : List (Fin n → Int)) (seed : Assignment n)
    (inside : RelativeInterior baseline seed) (safe : Satisfies safety seed)
    (row : Inequality n) (listed : row ∈ safety) : RowCheck baseline safety measurements [row] := by
  let generators := desc.fixed.map Inequality.coefficients ++ measurements
  match checkSpan generators row.coefficients with
  | .inSpan span =>
    refine .keeps (fun other member _ direction along invisible => ?_)
    have equal := List.mem_singleton.mp member
    subst other
    refine equiv_trans (span.sameDot (right := fun _ => zero) (fun read inRows => ?_)) (dot_zero_values n _)
    rcases List.mem_append.mp inRows with fixed | measured
    · obtain ⟨test, known, rfl⟩ := List.mem_map.mp fixed
      have constant := (desc.fixed_iff test).mp known
      exact equiv_trans (along test constant.1 constant.2) (equiv_symm (dot_zero_values n _))
    · exact equiv_trans (invisible read measured) (equiv_symm (dot_zero_values n _))
  | .separates direction flat rising =>
    match checkActivity desc row listed seed inside safe with
    | .inactive excluded =>
      refine .keeps (fun other member active => ?_)
      have equal := List.mem_singleton.mp member
      subst other
      exact False.elim (excluded active)
    | .active point interior holds tight =>
      have along : AffineDirection baseline direction := fun other member constant =>
        flat other.coefficients (List.mem_append_left _ (List.mem_map_of_mem
          ((desc.fixed_iff other).mpr ⟨member, constant⟩)))
      have invisible : Invisible measurements direction := fun read member =>
        flat read (List.mem_append_right _ member)
      exact .ambiguous (ambiguity_of_rising baseline safety measurements row listed point direction
        interior holds tight along invisible rising)

private def checkRows {baseline safety : List (Inequality n)} (desc : BaselineRows baseline baseline)
    (measurements : List (Fin n → Int)) (seed : Assignment n)
    (inside : RelativeInterior baseline seed) (safe : Satisfies safety seed) :
    (remaining : List (Inequality n)) → (∀ row ∈ remaining, row ∈ safety) →
      RowCheck baseline safety measurements remaining
  | [], _ => .keeps (fun _ listed => False.elim (List.not_mem_nil listed))
  | row :: rest, included =>
    match checkOne desc measurements seed inside safe row (included row (List.mem_cons_self ..)) with
    | .ambiguous witness => .ambiguous witness
    | .keeps head =>
      match checkRows desc measurements seed inside safe rest (fun other h => included other (List.mem_cons_of_mem _ h)) with
      | .ambiguous witness => .ambiguous witness
      | .keeps tail => .keeps (fun other member => (List.mem_cons.mp member).elim
          (fun equal => head other (List.mem_singleton.mpr equal)) (tail other))

inductive BoundaryCheck (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int)) where
  | decides (proof : SettlesRows baseline safety measurements)
  | ambiguous (witness : RowAmbiguity baseline safety measurements)
  | noInterior (refutes : ¬ ∃ values, RelativeInterior baseline values ∧ Satisfies safety values)

/-- Use an already-known safe baseline point to begin the relative-interior
check. A boundary-only safe region is reported separately so a caller
can invoke the complete two-population search. -/
def checkBoundaries (baseline safety : List (Inequality n)) (measurements : List (Fin n → Int))
    (seed : Assignment n) (fits : Satisfies baseline seed) (safe : Satisfies safety seed) :
    BoundaryCheck baseline safety measurements :=
  let desc := describe baseline seed fits baseline (fun _ h => h)
  match findInteriorSafe desc safety seed fits safe with
  | .absent excluded => .noInterior excluded
  | .found origin interior holds =>
    match checkRows desc measurements origin interior holds safety (fun _ h => h) with
    | .ambiguous witness => .ambiguous witness
    | .keeps keeps => .decides (settlesRows_of_preservesActive baseline safety measurements origin interior holds keeps)

end Thesis.Probability.Distros.RationalLinear
