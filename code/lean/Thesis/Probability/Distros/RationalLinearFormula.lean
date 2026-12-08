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

private def regionFeasible (region : LinearRegion n) :
    Decidable (∃ point, region.Holds point) :=
  let closed := region.closedRows
  let strict := region.strictRows
  let decision : Decidable (∃ point, Satisfies closed point ∧ ∀ row ∈ strict, row.Strict point) :=
    match strict with
    | [] =>
      match checkRows closed [] with
      | .feasible point fits positive => isTrue ⟨point, fits, positive⟩
      | .excluded refutes => isFalse refutes
    | first :: rest => decideStrictFeasible closed (first :: rest)
  match decision with
  | isTrue found => isTrue (by
      obtain ⟨point, fits⟩ := found
      exact ⟨point, (region.rows_iff point).mpr fits⟩)
  | isFalse refutes => isFalse (fun ⟨point, fits⟩ => refutes ⟨point, (region.rows_iff point).mp fits⟩)

/-- Remove infeasible conjunctions before projection or Boolean combination.
Keep the original rows. The strict feasibility check delays witness
reconstruction, which a branch filter never needs at runtime. -/
def prune (formula : LinearFormula n) : LinearFormula n :=
  formula.filter (fun region => @decide _ (regionFeasible region))

theorem prune_iff (formula : LinearFormula n) (point : Fin n → SignedRatio) :
    formula.prune.Holds point ↔ formula.Holds point := by
  constructor
  · rintro ⟨region, listed, fits⟩
    exact ⟨region, (List.mem_filter.mp listed).1, fits⟩
  · rintro ⟨region, listed, fits⟩
    letI := regionFeasible region
    exact ⟨region, List.mem_filter.mpr ⟨listed, decide_eq_true ⟨point, fits⟩⟩, fits⟩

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

/-- A bound in the same direction and with the same strictness entails
a weaker bound. This cheap check avoids rerunning elimination when a
projected region repeats a constraint imposed by an earlier split. -/
private def EntailsAtom (source target : LinearAtom n) : Prop :=
  source.strict = target.strict ∧ Dominates source.row target.row

private instance (source target : LinearAtom n) : Decidable (EntailsAtom source target) := by
  unfold EntailsAtom Dominates
  infer_instance

private theorem entailsAtom_holds {source target : LinearAtom n} (entails : EntailsAtom source target)
    {point : Fin n → SignedRatio} (holds : source.Holds point) : target.Holds point := by
  unfold LinearAtom.Holds at holds ⊢
  rw [entails.1] at holds
  split
  · rename_i strict
    rw [if_pos strict, Inequality.strict_iff] at holds
    apply (Inequality.strict_iff _ _).mpr
    intro reversed
    apply holds
    rw [funext entails.2.1]
    exact le_trans entails.2.2 reversed
  · rename_i weak
    rw [if_neg weak] at holds
    exact holds_of_dominates entails.2 holds

private def restrictRegion (region : LinearRegion n) (atom : LinearAtom n) : LinearFormula n :=
  if ∃ source ∈ region, EntailsAtom source atom then [region]
  else if ∃ source ∈ region, EntailsAtom source atom.complement then []
  else prune [compact (region ++ [atom])]

private theorem restrictRegion_iff (region : LinearRegion n) (atom : LinearAtom n) (point : Fin n → SignedRatio) :
    (restrictRegion region atom).Holds point ↔ region.Holds point ∧ atom.Holds point := by
  have singleton (r : LinearRegion n) : Holds [r] point ↔ r.Holds point :=
    ⟨fun ⟨source, mem, valid⟩ => (List.mem_singleton.mp mem) ▸ valid,
      fun valid => ⟨r, List.mem_singleton_self _, valid⟩⟩
  unfold restrictRegion
  split
  · rename_i implied
    rw [singleton]
    obtain ⟨source, member, entails⟩ := implied
    exact ⟨fun fits => ⟨fits, entailsAtom_holds entails (fits source member)⟩, And.left⟩
  · split
    · rename_i ruledOut
      obtain ⟨source, member, entails⟩ := ruledOut
      exact ⟨fun ⟨_, mem, _⟩ => False.elim (List.not_mem_nil mem), fun ⟨fits, chosen⟩ =>
        False.elim ((atom.complement_iff _).mp (entailsAtom_holds entails (fits source member)) chosen)⟩
    · rw [prune_iff, singleton, compact_iff, LinearRegion.append_iff]
      exact and_congr Iff.rfl ((singleton [atom]).symm.trans (singleAtom_iff atom point))

private def restrictAtom (domain : LinearFormula n) (atom : LinearAtom n) : LinearFormula n :=
  domain.flatMap (fun region => restrictRegion region atom)

private theorem restrictAtom_iff (domain : LinearFormula n) (atom : LinearAtom n) (point : Fin n → SignedRatio) :
    (restrictAtom domain atom).Holds point ↔ domain.Holds point ∧ atom.Holds point := by
  constructor
  · rintro ⟨result, listed, valid⟩
    obtain ⟨region, source, produced⟩ := List.mem_flatMap.mp listed
    obtain ⟨fits, holds⟩ := (restrictRegion_iff region atom point).mp ⟨result, produced, valid⟩
    exact ⟨⟨region, source, fits⟩, holds⟩
  · rintro ⟨⟨region, listed, fits⟩, holds⟩
    obtain ⟨result, produced, valid⟩ := (restrictRegion_iff region atom point).mpr ⟨fits, holds⟩
    exact ⟨result, List.mem_flatMap.mpr ⟨region, listed, produced⟩, valid⟩

/-- Split by the first atom that fails. Feasibility lets us skip a split
when the domain implies one side. The resulting alternatives are disjoint
within each input region, which avoids multiplying overlapping failures. -/
private def outsideOn (domain : LinearFormula n) : LinearRegion n → LinearFormula n
  | [] => []
  | atom :: rest =>
    let fails := restrictAtom domain atom.complement
    if fails.isEmpty then outsideOn domain rest
    else
      let passes := restrictAtom domain atom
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
        (restrictAtom domain atom.complement).Holds point ↔
          domain.Holds point ∧ ¬ atom.Holds point := by
      rw [restrictAtom_iff, LinearAtom.complement_iff]
    have passed :
        (restrictAtom domain atom).Holds point ↔ domain.Holds point ∧ atom.Holds point :=
      restrictAtom_iff domain atom point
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

/-- Materialize shared rows before partitioning. The resulting branches
reuse stored coefficient vectors instead of replaying the source readouts
or the projected coefficient expressions during every feasibility check. -/
private def storeFormula (formula : LinearFormula n) : LinearFormula n :=
  formula.map (List.map (fun atom => { atom with row := atom.row.storeCoefficients }))

private theorem storeFormula_eq (formula : LinearFormula n) : storeFormula formula = formula := by
  have atom (a : LinearAtom n) : { a with row := a.row.storeCoefficients } = a := by
    rw [a.row.storeCoefficients_eq]
  have region (r : LinearRegion n) :
      r.map (fun a => { a with row := a.row.storeCoefficients }) = r := by
    induction r with
    | nil => rfl
    | cons a rest ih => rw [List.map_cons, atom, ih]
  induction formula with
  | nil => rfl
  | cons r rest ih =>
    change (r.map (fun a => { a with row := a.row.storeCoefficients })) :: storeFormula rest = r :: rest
    rw [region, ih]

private def differenceBy (remove : LinearFormula n → LinearRegion n → LinearFormula n)
    (domain : LinearFormula n) : LinearFormula n → LinearFormula n
  | [] => domain
  | region :: rest =>
    if domain.isEmpty then []
    else differenceBy remove (remove domain (compact region)) rest

private theorem differenceBy_iff (remove : LinearFormula n → LinearRegion n → LinearFormula n)
    (domain excluded : LinearFormula n) (point : Fin n → SignedRatio)
    (correct : ∀ domain region, (remove domain region).Holds point ↔ domain.Holds point ∧ ¬ region.Holds point) :
    (differenceBy remove domain excluded).Holds point ↔ domain.Holds point ∧ ¬ excluded.Holds point := by
  induction excluded generalizing domain with
  | nil => exact ⟨fun h => ⟨h, fun ⟨_, mem, _⟩ => List.not_mem_nil mem⟩, And.left⟩
  | cons region rest ih =>
    simp only [differenceBy]
    split
    · rename_i empty
      have noDomain : ¬ domain.Holds point := by
        rw [List.isEmpty_iff.mp empty]
        exact fun ⟨_, mem, _⟩ => List.not_mem_nil mem
      exact ⟨fun ⟨_, mem, _⟩ => False.elim (List.not_mem_nil mem), fun h => False.elim (noDomain h.1)⟩
    · rw [ih, correct, compact_iff]
      constructor
      · rintro ⟨⟨within, outside⟩, noTail⟩
        refine ⟨within, fun ⟨clause, mem, holds⟩ => ?_⟩
        rcases List.mem_cons.mp mem with rfl | earlier
        · exact outside holds
        · exact noTail ⟨clause, earlier, holds⟩
      · rintro ⟨within, none⟩
        exact ⟨⟨within, fun valid => none ⟨region, List.mem_cons_self .., valid⟩⟩,
          fun ⟨clause, listed, valid⟩ => none ⟨clause, List.mem_cons_of_mem _ listed, valid⟩⟩

/-- Take a complement only within the given domain. Reject infeasible
pieces before negating the next alternative in the excluded formula. -/
def difference (domain excluded : LinearFormula n) : LinearFormula n :=
  differenceBy (fun inside region => (inside.intersection (outsideRegion region)).prune)
    (storeFormula domain) (storeFormula excluded)

theorem difference_iff (domain excluded : LinearFormula n) (point : Fin n → SignedRatio) :
    (domain.difference excluded).Holds point ↔ domain.Holds point ∧ ¬ excluded.Holds point := by
  rw [difference, storeFormula_eq, storeFormula_eq]
  exact differenceBy_iff _ domain excluded point (fun inside region =>
    (prune_iff _ _).trans ((intersection_iff inside (outsideRegion region) point).trans
      (and_congr Iff.rfl (outsideRegion_iff region point))))

/-- In the low-dimensional projected domain, disjoint splits control the
number of overlapping alternatives that would have to be projected again. -/
def disjointDifference (domain excluded : LinearFormula n) : LinearFormula n :=
  differenceBy outsideOn (storeFormula domain) (storeFormula excluded)

theorem disjointDifference_iff (domain excluded : LinearFormula n) (point : Fin n → SignedRatio) :
    (domain.disjointDifference excluded).Holds point ↔ domain.Holds point ∧ ¬ excluded.Holds point := by
  rw [disjointDifference, storeFormula_eq, storeFormula_eq]
  exact differenceBy_iff _ domain excluded point (fun inside region => outsideOn_iff inside region point)

end LinearFormula

end Thesis.Probability.Distros.RationalLinear
