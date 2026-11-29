import Init.Data.Nat.Bitwise.Lemmas

namespace Thesis.Probability.FiniteBinaryEncoding

/-!
# Binary names and finite lists for the reduction cost model

Names in an explicit alphabet use a common width. A list carries one
tag bit before each item and a final end tag. The size formula includes
these bits, which permits sparse coefficients and exponents of different
lengths without treating a delimiter or index as a free operation.
-/

def nameWidth (count : Nat) : Nat := count.log2 + 1

def name (value : Fin count) : List Bool :=
  (List.finRange (nameWidth count)).map fun index => value.val.testBit index.val

theorem name_length (value : Fin count) : (name value).length = nameWidth count := by
  simp [name]

theorem name_injective : Function.Injective (name (count := count)) := by
  intro first second same
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases included : i < nameWidth count
  · have pos := congrArg (fun bits : List Bool => bits[i]?) same
    simpa [name, List.getElem?_eq_getElem, included] using pos
  · have wide : count.log2 + 1 ≤ i := Nat.le_of_not_gt included
    have below : count < 2 ^ i := Nat.lt_of_lt_of_le (Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) wide)
    rw [Nat.testBit_lt_two_pow (Nat.lt_trans first.isLt below), Nat.testBit_lt_two_pow (Nat.lt_trans second.isLt below)]

def sequence (item : α → List Bool) : List α → List Bool
  | [] => [false]
  | next :: rest => true :: item next ++ sequence item rest

theorem sequence_length (item : α → List Bool) (items : List α) :
    (sequence item items).length = 1 + (items.map fun entry => 1 + (item entry).length).sum := by
  induction items with
  | nil => rfl
  | cons first rest ih => simp only [sequence, List.length_cons, List.length_append, List.map_cons, List.sum_cons, ih]; omega

end Thesis.Probability.FiniteBinaryEncoding
