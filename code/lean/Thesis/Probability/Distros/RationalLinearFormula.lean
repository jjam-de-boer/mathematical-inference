import Thesis.Probability.Distros.RationalLinearImage

/-!
# Finite unions of rational polyhedra with open faces

An atom carries its own strictness. Boolean operations preserve the
boundary exactly, and feasibility returns a rational point or a proof
that every branch is empty. This is the finite Boolean layer used to
reason about attainable experiment results symbolically.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

structure LinearAtom (n : Nat) where
  row : Inequality n
  strict : Bool

abbrev LinearRegion (n : Nat) := List (LinearAtom n)
abbrev LinearFormula (n : Nat) := List (LinearRegion n)

namespace LinearAtom

def Holds (atom : LinearAtom n) (point : Fin n → SignedRatio) : Prop :=
  if atom.strict then atom.row.Strict point else atom.row.Holds point

instance (atom : LinearAtom n) (point : Fin n → SignedRatio) : Decidable (atom.Holds point) := by
  unfold Holds
  split <;> infer_instance

def complement (atom : LinearAtom n) : LinearAtom n :=
  ⟨⟨fun i => -atom.row.coefficients i, neg atom.row.bound⟩, !atom.strict⟩

theorem complement_iff (atom : LinearAtom n) (point : Fin n → SignedRatio) :
    atom.complement.Holds point ↔ ¬ atom.Holds point := by
  have reflected : LE (neg atom.row.bound) (dot n (fun i => -atom.row.coefficients i) point) ↔
      atom.row.Holds point :=
    (le_congr (equiv_refl _) (dot_neg_coefficients n _ point)).trans (neg_le_neg_iff _ _)
  have reverse : LE (dot n (fun i => -atom.row.coefficients i) point) (neg atom.row.bound) ↔
      LE atom.row.bound (dot n atom.row.coefficients point) :=
    (le_congr (dot_neg_coefficients n _ point) (equiv_refl _)).trans (neg_le_neg_iff _ _)
  cases strict : atom.strict
  · simp only [complement, Holds, strict, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    exact (Inequality.strict_iff _ _).trans (not_congr reflected)
  · simp only [complement, Holds, strict, Bool.not_true, Bool.false_eq_true, if_false, if_true]
    refine reverse.trans ⟨fun allowed failed => (atom.row.strict_iff point).mp failed allowed, ?_⟩
    intro excluded
    by_cases allowed : LE atom.row.bound (dot n atom.row.coefficients point)
    · exact allowed
    · exact False.elim (excluded ((atom.row.strict_iff point).mpr allowed))

end LinearAtom

namespace LinearRegion

def Holds (region : LinearRegion n) (point : Fin n → SignedRatio) : Prop :=
  ∀ atom ∈ region, atom.Holds point

instance (region : LinearRegion n) (point : Fin n → SignedRatio) : Decidable (region.Holds point) :=
  inferInstanceAs (Decidable (∀ atom ∈ region, atom.Holds point))

theorem append_iff (left right : LinearRegion n) (point : Fin n → SignedRatio) :
    Holds (left ++ right) point ↔ left.Holds point ∧ right.Holds point :=
  ⟨fun all => ⟨fun atom mem => all atom (List.mem_append_left _ mem),
      fun atom mem => all atom (List.mem_append_right _ mem)⟩,
    fun ⟨l, r⟩ atom mem => (List.mem_append.mp mem).elim (l atom) (r atom)⟩

theorem fails_iff (region : LinearRegion n) (point : Fin n → SignedRatio) :
    (¬ region.Holds point) ↔ ∃ atom ∈ region, ¬ atom.Holds point := by
  refine ⟨?_, fun ⟨atom, listed, fails⟩ all => fails (all atom listed)⟩
  induction region with
  | nil => exact fun fails => False.elim (fails (fun _ mem => False.elim (List.not_mem_nil mem)))
  | cons head rest ih =>
    intro fails
    by_cases good : head.Holds point
    · obtain ⟨atom, listed, bad⟩ := ih (fun all => fails (fun atom mem =>
        (List.mem_cons.mp mem).elim (fun eq => eq.symm ▸ good) (all atom)))
      exact ⟨atom, List.mem_cons_of_mem _ listed, bad⟩
    · exact ⟨head, List.mem_cons_self .., good⟩

def closedRows (region : LinearRegion n) : List (Inequality n) :=
  (region.filter (fun atom => !atom.strict)).map LinearAtom.row

def strictRows (region : LinearRegion n) : List (Inequality n) :=
  (region.filter LinearAtom.strict).map LinearAtom.row

theorem rows_iff (region : LinearRegion n) (point : Fin n → SignedRatio) :
    region.Holds point ↔ Satisfies region.closedRows point ∧
      ∀ row ∈ region.strictRows, row.Strict point := by
  constructor
  · intro holds
    constructor
    · intro row listed
      obtain ⟨atom, filtered, rfl⟩ := List.mem_map.mp listed
      have part := List.mem_filter.mp filtered
      have weak : atom.strict = false := by cases h : atom.strict <;> simp_all
      simpa only [LinearAtom.Holds, weak, Bool.false_eq_true, if_false] using holds atom part.1
    · intro row listed
      obtain ⟨atom, filtered, rfl⟩ := List.mem_map.mp listed
      have part := List.mem_filter.mp filtered
      simpa only [LinearAtom.Holds, part.2, if_true] using holds atom part.1
  · rintro ⟨closed, strict⟩ atom listed
    cases strong : atom.strict
    · have h := closed atom.row (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, by simp only [strong, Bool.not_false]⟩))
      simpa only [LinearAtom.Holds, strong, Bool.false_eq_true, if_false] using h
    · have h := strict atom.row (List.mem_map_of_mem (List.mem_filter.mpr ⟨listed, strong⟩))
      simpa only [LinearAtom.Holds, strong, if_true] using h

end LinearRegion

namespace LinearFormula

def Holds (formula : LinearFormula n) (point : Fin n → SignedRatio) : Prop :=
  ∃ region ∈ formula, region.Holds point

instance (formula : LinearFormula n) (point : Fin n → SignedRatio) : Decidable (formula.Holds point) :=
  inferInstanceAs (Decidable (∃ region ∈ formula, region.Holds point))

theorem union_iff (left right : LinearFormula n) (point : Fin n → SignedRatio) :
    Holds (left ++ right) point ↔ left.Holds point ∨ right.Holds point := by
  constructor
  · rintro ⟨clause, listed, valid⟩
    exact (List.mem_append.mp listed).elim (fun h => Or.inl ⟨clause, h, valid⟩)
      (fun h => Or.inr ⟨clause, h, valid⟩)
  · rintro (⟨clause, listed, valid⟩ | ⟨clause, listed, valid⟩)
    · exact ⟨clause, List.mem_append_left _ listed, valid⟩
    · exact ⟨clause, List.mem_append_right _ listed, valid⟩

def ofClosed (rows : List (Inequality n)) : LinearFormula n :=
  [rows.map (fun row => ⟨row, false⟩)]

theorem ofClosed_iff (rows : List (Inequality n)) (point : Fin n → SignedRatio) :
    (ofClosed rows).Holds point ↔ Satisfies rows point := by
  constructor
  · rintro ⟨clause, listed, fits⟩ row mem
    cases List.mem_singleton.mp listed
    exact fits ⟨row, false⟩ (List.mem_map_of_mem mem)
  · intro fits
    refine ⟨_, List.mem_cons_self .., fun atom listed => ?_⟩
    change atom ∈ rows.map (fun row => (⟨row, false⟩ : LinearAtom n)) at listed
    obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp listed
    exact fits row inRows

def intersection (left right : LinearFormula n) : LinearFormula n :=
  left.flatMap (fun first => right.map (first ++ ·))

theorem intersection_iff (left right : LinearFormula n) (point : Fin n → SignedRatio) :
    (left.intersection right).Holds point ↔ left.Holds point ∧ right.Holds point := by
  constructor
  · rintro ⟨region, listed, holds⟩
    obtain ⟨first, memLeft, memRight⟩ := List.mem_flatMap.mp listed
    obtain ⟨second, memSecond, rfl⟩ := List.mem_map.mp memRight
    have both := (LinearRegion.append_iff _ _ _).mp holds
    exact ⟨⟨first, memLeft, both.1⟩, ⟨second, memSecond, both.2⟩⟩
  · rintro ⟨⟨first, memLeft, hFirst⟩, ⟨second, memRight, hSecond⟩⟩
    exact ⟨first ++ second, List.mem_flatMap.mpr ⟨first, memLeft, List.mem_map_of_mem memRight⟩,
      (LinearRegion.append_iff _ _ _).mpr ⟨hFirst, hSecond⟩⟩

private def outsideRegion (region : LinearRegion n) : LinearFormula n :=
  region.map (fun atom => [atom.complement])

private theorem outsideRegion_iff (region : LinearRegion n) (point : Fin n → SignedRatio) :
    (outsideRegion region).Holds point ↔ ¬ region.Holds point := by
  refine Iff.trans ?_ (LinearRegion.fails_iff region point).symm
  constructor
  · rintro ⟨clause, listed, satisfies⟩
    obtain ⟨atom, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨atom, member, (atom.complement_iff point).mp (satisfies _ (List.mem_cons_self ..))⟩
  · rintro ⟨atom, listed, fails⟩
    exact ⟨[atom.complement], List.mem_map_of_mem listed, fun other member =>
      (List.mem_singleton.mp member).symm ▸ (atom.complement_iff point).mpr fails⟩

def complement : LinearFormula n → LinearFormula n
  | [] => [[]]
  | head :: rest => (outsideRegion head).intersection (complement rest)

theorem complement_iff (formula : LinearFormula n) (point : Fin n → SignedRatio) :
    formula.complement.Holds point ↔ ¬ formula.Holds point := by
  induction formula with
  | nil =>
    exact ⟨fun _ ⟨_, listed, _⟩ => List.not_mem_nil listed, fun _ =>
      ⟨[], List.mem_cons_self .., fun _ listed => False.elim (List.not_mem_nil listed)⟩⟩
  | cons head rest ih =>
    rw [complement, intersection_iff, outsideRegion_iff, ih]
    constructor
    · rintro ⟨outside, noTail⟩ ⟨region, member, valid⟩
      rcases List.mem_cons.mp member with rfl | listed
      · exact outside valid
      · exact noTail ⟨region, listed, valid⟩
    · intro failed
      exact ⟨fun valid => failed ⟨head, List.mem_cons_self .., valid⟩,
        fun ⟨region, listed, valid⟩ => failed ⟨region, List.mem_cons_of_mem _ listed, valid⟩⟩

inductive Check (formula : LinearFormula n) where
  | feasible (point : Fin n → SignedRatio) (fits : formula.Holds point)
  | excluded (refutes : ∀ point, ¬ formula.Holds point)

/-- Closed clauses need no auxiliary positivity coordinate. -/
private def checkRows (closed : List (Inequality n)) : (strict : List (Inequality n)) → StrictCheck closed strict
  | [] =>
    match solvePruned n closed with
    | .feasible values fits => .feasible values fits (fun _ listed => False.elim (List.not_mem_nil listed))
    | .infeasible refutes => .excluded (fun ⟨values, fits, _⟩ => refutes.not_exists ⟨values, fits⟩)
  | head :: rest => checkStrict closed (head :: rest)

def check : (formula : LinearFormula n) → Check formula
  | [] => .excluded (fun _ ⟨_, listed, _⟩ => List.not_mem_nil listed)
  | head :: rest =>
    match checkRows head.closedRows head.strictRows with
    | .feasible point closed strict => .feasible point
        ⟨head, List.mem_cons_self .., (head.rows_iff point).mpr ⟨closed, strict⟩⟩
    | .excluded fails =>
      match check rest with
      | .feasible point holds => .feasible point (by
          obtain ⟨region, listed, valid⟩ := holds
          exact ⟨region, List.mem_cons_of_mem _ listed, valid⟩)
      | .excluded noTail => .excluded (fun point ⟨region, listed, valid⟩ => by
          rcases List.mem_cons.mp listed with rfl | later
          · exact fails ⟨point, (LinearRegion.rows_iff _ point).mp valid⟩
          · exact noTail point ⟨region, later, valid⟩)

/-- Remove infeasible conjunctions before further projection or
Boolean combination. A surviving clause retains its original rows. -/
def prune (formula : LinearFormula n) : LinearFormula n :=
  formula.filter fun region =>
    match checkRows region.closedRows region.strictRows with
    | .feasible .. => true
    | .excluded _ => false

theorem prune_iff (formula : LinearFormula n) (point : Fin n → SignedRatio) :
    formula.prune.Holds point ↔ formula.Holds point := by
  constructor
  · rintro ⟨region, listed, fits⟩
    exact ⟨region, (List.mem_filter.mp listed).1, fits⟩
  · rintro ⟨region, listed, fits⟩
    refine ⟨region, List.mem_filter.mpr ⟨listed, ?_⟩, fits⟩
    change (match checkRows region.closedRows region.strictRows with
      | .feasible .. => true
      | .excluded _ => false) = true
    cases checkRows region.closedRows region.strictRows with
    | feasible witness weak strict => rfl
    | excluded none => exact False.elim (none ⟨point, (region.rows_iff point).mp fits⟩)

private def compact (region : LinearRegion n) : LinearRegion n :=
  ((pruneStored region.closedRows).rows.map fun row => (⟨row, false⟩ : LinearAtom n)) ++
    (region.strictRows.map fun row => (⟨row, true⟩ : LinearAtom n))

private theorem compact_iff (region : LinearRegion n) (point : Fin n → SignedRatio) :
    (compact region).Holds point ↔ region.Holds point := by
  let reduced := pruneStored region.closedRows
  constructor
  · intro holds
    refine (region.rows_iff point).mpr ⟨reduced.restores point (fun row mem => ?_), fun row mem => ?_⟩
    · exact holds ⟨row, false⟩ (List.mem_append_left _ (List.mem_map_of_mem mem))
    · exact holds ⟨row, true⟩ (List.mem_append_right _ (List.mem_map_of_mem mem))
  · intro holds atom listed
    obtain ⟨closed, strict⟩ := (region.rows_iff point).mp holds
    rcases List.mem_append.mp listed with weak | openRow
    · obtain ⟨row, mem, rfl⟩ := List.mem_map.mp weak
      exact closed row (reduced.subset row mem)
    · obtain ⟨row, mem, rfl⟩ := List.mem_map.mp openRow
      exact strict row mem

/-- Complement a union, checking each new conjunction as it is formed.
This stops contradictory branches from multiplying at later steps. -/
def prunedComplement : LinearFormula n → LinearFormula n
  | [] => [[]]
  | region :: other => ((outsideRegion (compact region)).intersection (prunedComplement other)).prune

theorem prunedComplement_iff (formula : LinearFormula n) (point : Fin n → SignedRatio) :
    formula.prunedComplement.Holds point ↔ ¬ formula.Holds point := by
  refine Iff.trans ?_ (complement_iff formula point)
  induction formula with
  | nil => exact Iff.rfl
  | cons region rest ih =>
    rw [prunedComplement, complement, prune_iff, intersection_iff, intersection_iff, ih,
      outsideRegion_iff, outsideRegion_iff, compact_iff]

private theorem singleAtom_iff (atom : LinearAtom n) (point : Fin n → SignedRatio) :
    Holds [[atom]] point ↔ atom.Holds point := by
  constructor
  · rintro ⟨clause, mem, valid⟩
    cases List.mem_singleton.mp mem
    exact valid atom (List.mem_singleton_self _)
  · intro valid
    exact ⟨[atom], List.mem_singleton_self _, fun _ mem => (List.mem_singleton.mp mem).symm ▸ valid⟩

private theorem empty_excludes {formula : LinearFormula n} (empty : formula.isEmpty = true)
    (point : Fin n → SignedRatio) : ¬ formula.Holds point := by
  rw [List.isEmpty_iff.mp empty]
  exact fun ⟨_, mem, _⟩ => List.not_mem_nil mem

/-- Split by the first atom that fails. Feasibility lets us skip a split
when the domain implies one side. The resulting alternatives are disjoint
within each input region, which avoids multiplying overlapping failures. -/
private def outsideOn (domain : LinearFormula n) : LinearRegion n → LinearFormula n
  | [] => []
  | atom :: rest =>
    let fails := (domain.intersection [[atom.complement]]).prune
    if fails.isEmpty then outsideOn domain rest
    else
      let passes := (domain.intersection [[atom]]).prune
      if passes.isEmpty then domain else fails ++ outsideOn passes rest

private theorem outsideOn_iff (domain : LinearFormula n) (region : LinearRegion n)
    (point : Fin n → SignedRatio) :
    (outsideOn domain region).Holds point ↔ domain.Holds point ∧ ¬ region.Holds point := by
  induction region generalizing domain with
  | nil =>
    exact ⟨fun ⟨_, mem, _⟩ => False.elim (List.not_mem_nil mem),
      fun ⟨_, no⟩ => False.elim (no (fun _ mem => False.elim (List.not_mem_nil mem)))⟩
  | cons atom rest ih =>
    have all : LinearRegion.Holds (atom :: rest) point ↔ atom.Holds point ∧ LinearRegion.Holds rest point := by
      change LinearRegion.Holds ([atom] ++ rest) point ↔ _
      rw [LinearRegion.append_iff]
      exact and_congr ⟨fun fits => fits _ (List.mem_singleton_self _), fun fits _ mem =>
        (List.mem_singleton.mp mem).symm ▸ fits⟩ Iff.rfl
    have failed :
        ((domain.intersection [[atom.complement]]).prune).Holds point ↔
          domain.Holds point ∧ ¬ atom.Holds point := by
      rw [prune_iff, intersection_iff, singleAtom_iff, LinearAtom.complement_iff]
    have passed :
        ((domain.intersection [[atom]]).prune).Holds point ↔ domain.Holds point ∧ atom.Holds point := by
      rw [prune_iff, intersection_iff, singleAtom_iff]
    simp only [outsideOn]
    rw [all]
    split
    · rename_i empty
      rw [ih]
      refine and_congr_right (fun within => ?_)
      have atomFits : atom.Holds point := by
        by_cases fits : atom.Holds point
        · exact fits
        · exact False.elim (empty_excludes empty point (failed.mpr ⟨within, fits⟩))
      exact ⟨fun no both => no both.2, fun no tail => no ⟨atomFits, tail⟩⟩
    · split
      · rename_i empty
        exact ⟨fun within => ⟨within, fun both => empty_excludes empty point (passed.mpr ⟨within, both.1⟩)⟩,
          And.left⟩
      · rw [union_iff, failed, ih, passed]
        constructor
        · rintro (⟨within, noAtom⟩ | ⟨⟨within, _⟩, noTail⟩)
          · exact ⟨within, fun both => noAtom both.1⟩
          · exact ⟨within, fun both => noTail both.2⟩
        · rintro ⟨within, no⟩
          by_cases fits : atom.Holds point
          · exact Or.inr ⟨⟨within, fits⟩, fun tail => no ⟨fits, tail⟩⟩
          · exact Or.inl ⟨within, fits⟩

/-- Take a complement only within the given domain. Reject infeasible
pieces before negating the next alternative in the excluded formula. -/
def difference (domain : LinearFormula n) : LinearFormula n → LinearFormula n
  | [] => domain
  | region :: rest =>
    if domain.isEmpty then []
    else difference (outsideOn domain (compact region)) rest

theorem difference_iff (domain excluded : LinearFormula n) (point : Fin n → SignedRatio) :
    (domain.difference excluded).Holds point ↔ domain.Holds point ∧ ¬ excluded.Holds point := by
  induction excluded generalizing domain with
  | nil => exact ⟨fun h => ⟨h, fun ⟨_, mem, _⟩ => List.not_mem_nil mem⟩, And.left⟩
  | cons region rest ih =>
    simp only [difference]
    split
    · rename_i empty
      have noDomain : ¬ domain.Holds point := by
        rw [List.isEmpty_iff.mp empty]
        exact fun ⟨_, mem, _⟩ => List.not_mem_nil mem
      exact ⟨fun ⟨_, mem, _⟩ => False.elim (List.not_mem_nil mem), fun h => False.elim (noDomain h.1)⟩
    · rw [ih, outsideOn_iff, compact_iff]
      constructor
      · rintro ⟨⟨within, outside⟩, noTail⟩
        refine ⟨within, fun ⟨clause, mem, holds⟩ => ?_⟩
        rcases List.mem_cons.mp mem with rfl | earlier
        · exact outside holds
        · exact noTail ⟨clause, earlier, holds⟩
      · rintro ⟨within, none⟩
        exact ⟨⟨within, fun valid => none ⟨region, List.mem_cons_self .., valid⟩⟩,
          fun ⟨clause, listed, valid⟩ => none ⟨clause, List.mem_cons_of_mem _ listed, valid⟩⟩

end LinearFormula

end Thesis.Probability.Distros.RationalLinear
