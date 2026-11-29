import Thesis.Probability.BitStreamCodec

namespace Thesis.Probability.BitStream

/-!
# Counting operations on intermediate lists

Readers count the traversal of the raw suffix. Validation and construction
can also traverse lists already built by a reader. These loops return their
answer and the structural charge together. A short-circuiting scan includes
only the predicate calls it actually makes.
-/

structure Counted (α : Type) where
  value : α
  visits : Nat

namespace Counted

def length : List α → Counted Nat
  | [] => ⟨0, 1⟩
  | _ :: rest =>
    let next := length rest
    ⟨next.value + 1, next.visits + 1⟩

theorem length_value (items : List α) : (length items).value = items.length := by
  induction items with
  | nil => rfl
  | cons _ tail ih => simp only [length, ih, List.length_cons]

theorem length_visits (items : List α) : (length items).visits = items.length + 1 := by
  induction items with
  | nil => rfl
  | cons _ tail ih => simp only [length, ih, List.length_cons]

def get : (items : List α) → Fin items.length → Counted α
  | [], index => Fin.elim0 index
  | head :: _, ⟨0, _⟩ => ⟨head, 1⟩
  | _ :: rest, ⟨index + 1, isLt⟩ =>
    let next := get rest ⟨index, Nat.lt_of_succ_lt_succ isLt⟩
    ⟨next.value, next.visits + 1⟩

theorem get_value (items : List α) (index : Fin items.length) :
    (get items index).value = items[index.val]'index.isLt := by
  induction items with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
    obtain ⟨index, bound⟩ := index
    cases index with
    | zero => rfl
    | succ index => exact ih ⟨index, Nat.lt_of_succ_lt_succ bound⟩

theorem get_visits (items : List α) (index : Fin items.length) : (get items index).visits = index.val + 1 := by
  induction items with
  | nil => exact Fin.elim0 index
  | cons head tail ih =>
    obtain ⟨index, bound⟩ := index
    cases index with
    | zero => rfl
    | succ index => exact congrArg Nat.succ (ih ⟨index, Nat.lt_of_succ_lt_succ bound⟩)

def all (check : α → Counted Bool) : List α → Counted Bool
  | [] => ⟨true, 1⟩
  | head :: rest =>
    let here := check head
    if here.value then
      let next := all check rest
      ⟨next.value, here.visits + next.visits + 2⟩
    else ⟨false, here.visits + 2⟩

theorem all_value (check : α → Counted Bool) (items : List α) :
    (all check items).value = items.all (fun item => (check item).value) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    cases flag : (check head).value <;> simp [all, flag, ih]

theorem all_visits (check : α → Counted Bool) (items : List α) (cap : Nat)
    (bound : ∀ item ∈ items, (check item).visits ≤ cap) :
    (all check items).visits ≤ 1 + items.length * (cap + 2) := by
  induction items with
  | nil => simp [all]
  | cons head tail ih =>
    have costHead := bound head List.mem_cons_self
    have costTail := ih (fun item present => bound item (List.mem_cons_of_mem _ present))
    cases flag : (check head).value
    · simp only [all, flag, Bool.false_eq_true, if_false, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [all, flag, if_true, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- On persistent lists, appending reuses the entire right suffix. It
constructs one fresh cell for each cell of its left argument. -/
def append : List α → List α → Counted (List α)
  | [], right => ⟨right, 1⟩
  | head :: tail, right =>
    let next := append tail right
    ⟨head :: next.value, next.visits + 2⟩

theorem append_value (left right : List α) : (append left right).value = left ++ right := by
  induction left with
  | nil => rfl
  | cons head tail ih => simp only [append, ih, List.cons_append]

theorem append_visits (left right : List α) : (append left right).visits = 2 * left.length + 1 := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    simp only [append, ih, List.length_cons]
    omega

def map (process : α → Counted β) : List α → Counted (List β)
  | [] => ⟨[], 1⟩
  | head :: tail =>
    let processed := process head
    let next := map process tail
    ⟨processed.value :: next.value, processed.visits + next.visits + 2⟩

theorem map_value (process : α → Counted β) (items : List α) :
    (map process items).value = items.map (fun a => (process a).value) := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [map, ih, List.map_cons]

theorem map_visits (process : α → Counted β) (items : List α) (cap : Nat)
    (bound : ∀ item ∈ items, (process item).visits ≤ cap) :
    (map process items).visits ≤ 1 + items.length * (cap + 2) := by
  induction items with
  | nil => simp [map]
  | cons head tail ih =>
    have first := bound head List.mem_cons_self
    have next := ih (fun item present => bound item (List.mem_cons_of_mem _ present))
    simp only [map, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def flatMap (process : α → Counted (List β)) : List α → Counted (List β)
  | [] => ⟨[], 1⟩
  | head :: tail =>
    let processed := process head
    let next := flatMap process tail
    let joined := append processed.value next.value
    ⟨joined.value, processed.visits + next.visits + joined.visits + 2⟩

theorem flatMap_value (process : α → Counted (List β)) (items : List α) :
    (flatMap process items).value = items.flatMap (fun a => (process a).value) := by
  induction items with
  | nil => rfl
  | cons head tail ih => simp only [flatMap, ih, append_value, List.flatMap_cons]

theorem flatMap_visits (process : α → Counted (List β)) (items : List α) (cap : Nat)
    (bound : ∀ item ∈ items, (process item).visits + 2 * (process item).value.length + 3 ≤ cap) :
    (flatMap process items).visits ≤ 1 + items.length * cap := by
  induction items with
  | nil => simp [flatMap]
  | cons head tail ih =>
    have first := bound head List.mem_cons_self
    have next := ih (fun item present => bound item (List.mem_cons_of_mem _ present))
    simp only [flatMap, append_visits, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def filterMap (process : α → Counted (Option β)) : List α → Counted (List β)
  | [] => ⟨[], 1⟩
  | head :: tail =>
    let processed := process head
    let next := filterMap process tail
    ⟨match processed.value with | none => next.value | some b => b :: next.value,
      processed.visits + next.visits + 3⟩

theorem filterMap_value (process : α → Counted (Option β)) (items : List α) :
    (filterMap process items).value = items.filterMap (fun a => (process a).value) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    cases chosen : (process head).value <;>
      simp only [filterMap, chosen, ih, List.filterMap_cons]

theorem filterMap_visits (process : α → Counted (Option β)) (items : List α) (cap : Nat)
    (bound : ∀ item ∈ items, (process item).visits ≤ cap) :
    (filterMap process items).visits ≤ 1 + items.length * (cap + 3) := by
  induction items with
  | nil => simp [filterMap]
  | cons head tail ih =>
    have first := bound head List.mem_cons_self
    have next := ih (fun item present => bound item (List.mem_cons_of_mem _ present))
    simp only [filterMap, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega


private def enumerate (size : Nat) : (remaining start : Nat) → start + remaining ≤ size → Counted (List (Fin size))
  | 0, _, _ => ⟨[], 1⟩
  | remaining + 1, start, fits =>
    let next := enumerate size remaining (start + 1) (by omega)
    ⟨⟨start, by omega⟩ :: next.value, next.visits + 4⟩

private theorem enumerate_value (size remaining start : Nat) (fits : start + remaining ≤ size) :
    (enumerate size remaining start fits).value =
      (List.finRange remaining).map (fun index => (⟨start + index.val, by have := index.isLt; omega⟩ : Fin size)) := by
  induction remaining generalizing start with
  | zero => rfl
  | succ remaining ih =>
    simp only [enumerate, ih, List.finRange_succ, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    apply Fin.ext
    change start + 1 + i.val = start + (i.val + 1)
    omega

private theorem enumerate_visits (size remaining start : Nat) (fits : start + remaining ≤ size) :
    (enumerate size remaining start fits).visits = 4 * remaining + 1 := by
  induction remaining generalizing start with
  | zero => rfl
  | succ remaining ih => simp only [enumerate, ih, Nat.mul_succ]

/-- Start at zero and advance once for each allocated name. Bounds are
proof fields, so no per-element range certifier runs during enumeration. -/
def finRange (size : Nat) : Counted (List (Fin size)) := enumerate size size 0 (by simp)

@[simp] theorem finRange_value (size : Nat) : (finRange size).value = List.finRange size := by
  rw [finRange, enumerate_value]
  have unchanged : (fun i : Fin size => (⟨0 + i.val, by have := i.isLt; omega⟩ : Fin size)) = id := by
    funext i
    exact Fin.ext (Nat.zero_add i.val)
  rw [unchanged, List.map_id]

theorem finRange_visits (size : Nat) : (finRange size).visits = 4 * size + 1 :=
  enumerate_visits _ _ _ _

end Counted

end Thesis.Probability.BitStream
