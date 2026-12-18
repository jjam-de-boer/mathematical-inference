import Thesis.Probability.Distros.PrefixPriorCode

/-!
# Fixed-width catalogues and dyadic representation

A complete table of depth `d` has one slot for each of the `2^d` bit
strings. A missing slot rejects. A present slot may encode the same
model as another slot. A finite dyadic law can therefore be encoded
by repeating each label according to its ticket count.
-/

namespace Thesis.Probability.Distros.PrefixPriorCode.Tree

variable {A : Type u}

/-- Use a fixed-width table of optional meanings. The first and second
halves are addressed by reading false and true, respectively. -/
def fixedWidth : (width : Nat) → List (Option A) → Tree A
  | 0, table => match table.head? with
    | some (some value) => .leaf value
    | _ => .reject
  | width + 1, table =>
      .fork (fixedWidth width (table.take (2 ^ width))) (fixedWidth width (table.drop (2 ^ width)))

private theorem split_sizes (width : Nat) (table : List (Option A)) (fits : table.length = 2 ^ (width + 1)) :
    (table.take (2 ^ width)).length = 2 ^ width ∧ (table.drop (2 ^ width)).length = 2 ^ width := by
  have total : table.length = 2 ^ width + 2 ^ width :=
    fits.trans (by rw [Nat.pow_succ, Nat.mul_two])
  have enough : 2 ^ width ≤ table.length := total.symm ▸ Nat.le_add_right _ _
  refine ⟨List.length_take_of_le enough, ?_⟩
  rw [List.length_drop, total]
  exact Nat.add_sub_cancel_left _ _

/-- Reading all the accepted paths visits precisely the present table
entries, in order and with multiplicity. -/
theorem fixedWidth_payloads (width : Nat) (table : List (Option A)) (fits : table.length = 2 ^ width) :
    (fixedWidth width table).words.map Prod.snd = table.filterMap id := by
  induction width generalizing table with
  | zero =>
      cases table with
      | nil => simp at fits
      | cons first tail =>
          have size : tail.length + 1 = 1 := fits
          have empty : tail = [] := List.length_eq_zero_iff.mp (Nat.succ.inj size)
          subst tail
          cases first <;> rfl
  | succ width ih =>
      have sizes := split_sizes width table fits
      simp only [fixedWidth, words, List.map_append, List.map_map, Function.comp_def]
      change (fixedWidth width (table.take (2 ^ width))).words.map Prod.snd ++
        (fixedWidth width (table.drop (2 ^ width))).words.map Prod.snd = table.filterMap id
      rw [ih _ sizes.1, ih _ sizes.2, ← List.filterMap_append, List.take_append_drop]

/-- A fixed-width language for any finite catalogue. Padding rejects;
it cannot denote a spurious entry. -/
def forCatalogue (catalogue : List A) : Tree A :=
  let width := catalogue.length.log2 + 1
  fixedWidth width (catalogue.map some ++ List.replicate (2 ^ width - catalogue.length) none)

theorem forCatalogue_payloads (catalogue : List A) :
    (forCatalogue catalogue).words.map Prod.snd = catalogue := by
  unfold forCatalogue
  rw [fixedWidth_payloads]
  · simp [List.filterMap_append, List.filterMap_map]
  · simp only [List.length_append, List.length_map, List.length_replicate]
    have fits : catalogue.length < 2 ^ (catalogue.length.log2 + 1) := Nat.lt_log2_self
    omega

theorem mem_catalogue_iff_decoded (catalogue : List A) (value : A) :
    value ∈ catalogue ↔ ∃ word, (forCatalogue catalogue).decode word = some value := by
  constructor
  · intro member
    rw [← forCatalogue_payloads catalogue] at member
    obtain ⟨⟨word, decoded⟩, listed, same⟩ := List.mem_map.mp member
    change decoded = value at same
    subst decoded
    exact ⟨word, ((forCatalogue catalogue).decode_iff word value).mpr listed⟩
  · rintro ⟨word, decoded⟩
    rw [← forCatalogue_payloads catalogue]
    exact List.mem_map.mpr ⟨(word, value), ((forCatalogue catalogue).decode_iff word value).mp decoded, rfl⟩

private def count (table : List (Option A)) (event : Event A) : Nat :=
  ((table.filterMap id).map fun cell => if event cell then 1 else 0).sum

private theorem count_append (event : Event A) (left right : List (Option A)) :
    count (left ++ right) event = count left event + count right event := by
  simp only [count, List.filterMap_append, List.map_append, List.sum_append]

private theorem fixedWidth_massAt (start width : Nat) (table : List (Option A))
    (fits : table.length = 2 ^ width) (event : Event A) :
    QProb.Equiv (massAt start event (fixedWidth width table))
      ⟨count table event, 2 ^ (start + width), Nat.pow_pos (by decide)⟩ := by
  induction width generalizing table start with
  | zero =>
      cases table with
      | nil => simp at fits
      | cons first tail =>
          have size : tail.length + 1 = 1 := fits
          have empty : tail = [] := List.length_eq_zero_iff.mp (Nat.succ.inj size)
          subst tail
          cases first with
          | none => simp [fixedWidth, count, massAt, QProb.Equiv, QProb.zero]
          | some value =>
              cases selected : event value <;>
                simp [fixedWidth, count, massAt, bitMass, selected, QProb.Equiv, QProb.zero]
  | succ width ih =>
      have sizes := split_sizes width table fits
      let front := table.take (2 ^ width)
      let back := table.drop (2 ^ width)
      have counts : count front event + count back event = count table event := by
        rw [← count_append, List.take_append_drop]
      have depth : start + 1 + width = start + (width + 1) := by omega
      refine QProb.equiv_trans (QProb.add_congr (ih (start+1) front sizes.1) (ih (start+1) back sizes.2)) ?_
      rw [depth]
      simp only [QProb.add, QProb.Equiv]
      rw [← Nat.add_mul, counts]
      ac_rfl

private def recordSlots (atoms : List (A × Nat)) : List (Option A) :=
  atoms.flatMap fun (value, multiplicity) => List.replicate multiplicity (some value)

private theorem recordSlots_length (atoms : List (A × Nat)) :
    (recordSlots atoms).length = FiniteProbRecord.totalMass atoms := by
  induction atoms with
  | nil => rfl
  | cons first tail ih =>
      change (List.replicate first.2 (some first.1) ++ recordSlots tail).length = first.2 + FiniteProbRecord.totalMass tail
      rw [List.length_append, List.length_replicate, ih]

private theorem recordSlots_count (atoms : List (A × Nat)) (event : Event A) :
    count (recordSlots atoms) event = FiniteProbRecord.eventMass atoms event := by
  induction atoms with
  | nil => rfl
  | cons first tail ih =>
      change count (List.replicate first.2 (some first.1) ++ recordSlots tail) event = _
      rw [count_append, ih]
      cases selected : event first.1 <;> simp [count, FiniteProbRecord.eventMass, selected]

/-- Every law on a fair-bit-sized ticket urn has a complete prefix
description with precisely its original probability for every event. -/
theorem dyadic_realizable (law : Distro A) (width : Nat) (denominator : law.record.den = 2 ^ width) :
    ∃ code : Tree A, ∀ event, QProb.Equiv (code.mass event) (law.record.probVal event) := by
  let table := recordSlots law.record.atoms
  have fits : table.length = 2 ^ width := (recordSlots_length _).trans (law.record.total_mass.trans denominator)
  refine ⟨fixedWidth width table, fun event => QProb.equiv_trans (fixedWidth_massAt 0 width table fits event) ?_⟩
  change count table event * law.record.den = FiniteProbRecord.eventMass law.record.atoms event * 2 ^ (0 + width)
  rw [recordSlots_count, Nat.zero_add, denominator]

end Thesis.Probability.Distros.PrefixPriorCode.Tree
