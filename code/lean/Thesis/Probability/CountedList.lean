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

end Counted

end Thesis.Probability.BitStream
