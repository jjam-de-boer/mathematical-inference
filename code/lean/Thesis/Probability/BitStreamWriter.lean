import Thesis.Probability.CountedList
import Thesis.Probability.FiniteBinaryEncoding

namespace Thesis.Probability.BitStream
open FiniteBinaryEncoding

/-!
# Compositional cost accounting for output construction

The result is the actual list of output bits. Concatenation charges every
copied cell, including intermediate field assembly. A list tag is emitted
in the same recursive step that encodes its item. Fixed-width binary
fields repeatedly inspect the low bit and halve the remaining value.
Thus neither writing a name nor writing a unary declaration relies on
an uncharged conversion to a bit list.
-/

/-- A field with a linear charge takes at most this many visits per output
cell, with one extra cell's allowance for an empty field. -/
def Counted.Linear (encoded : Counted Bits) (rate : Nat) : Prop :=
  encoded.visits ≤ rate * (encoded.value.length + 1)

theorem Counted.Linear.raise {encoded : Counted Bits} {rate upper : Nat}
    (checked : encoded.Linear rate) (more : rate ≤ upper) : encoded.Linear upper :=
  Nat.le_trans checked (Nat.mul_le_mul_right _ more)

namespace Writer

abbrev Write := Counted Bits

def single (bit : Bool) : Write := ⟨[bit], 1⟩

def cons (bit : Bool) (rest : Write) : Write :=
  ⟨bit :: rest.value, rest.visits + 1⟩

def join (left right : Write) : Write :=
  let joined := Counted.append left.value right.value
  ⟨joined.value, left.visits + right.visits + joined.visits + 1⟩

theorem join_value (left right : Write) :
    (join left right).value = left.value ++ right.value :=
  Counted.append_value ..

theorem join_visits (left right : Write) :
    (join left right).visits = left.visits + right.visits + 2 * left.value.length + 2 := by
  change left.visits + right.visits + (Counted.append left.value right.value).visits + 1 = _
  rw [Counted.append_visits]
  omega

def replicate : Nat → Bool → Write
  | 0, _ => ⟨[], 1⟩
  | n + 1, bit => cons bit (replicate n bit)

theorem replicate_value (n : Nat) (bit : Bool) : (replicate n bit).value = List.replicate n bit := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [replicate, cons, ih, List.replicate_succ]

theorem replicate_visits (n : Nat) (bit : Bool) : (replicate n bit).visits = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [replicate, cons, ih]

def fixedNatural : Nat → Nat → Write
  | 0, _ => ⟨[], 1⟩
  | width + 1, value =>
    let tail := fixedNatural width (value / 2)
    ⟨value.testBit 0 :: tail.value, tail.visits + 5⟩

theorem fixedNatural_length (width value : Nat) : (fixedNatural width value).value.length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp only [fixedNatural, List.length_cons, ih]

theorem fixedNatural_visits (width value : Nat) : (fixedNatural width value).visits = 5 * width + 1 := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    simp only [fixedNatural, ih, Nat.mul_succ]

theorem fixedNatural_bit (width value i : Nat) (inRange : i < width) :
    (fixedNatural width value).value[i]'(by rw [fixedNatural_length]; exact inRange) = value.testBit i := by
  induction width generalizing value i with
  | zero => exact (Nat.not_lt_zero i inRange).elim
  | succ width ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (fixedNatural width (value / 2)).value[i]'_ = value.testBit (i + 1)
      exact (ih (value / 2) i (Nat.lt_of_succ_lt_succ inRange)).trans (Nat.testBit_add_one _ _).symm

def nameField (value : Fin n) : Write :=
  let encoded := fixedNatural (nameWidth n) value.val
  ⟨encoded.value, encoded.visits + 3⟩

theorem nameField_value (value : Fin n) : (nameField value).value = name value := by
  apply List.ext_getElem
  · change (fixedNatural (nameWidth n) value.val).value.length = _
    rw [fixedNatural_length, name_length]
  · intro i left right
    have valid : i < nameWidth n := name_length value ▸ right
    change (fixedNatural (nameWidth n) value.val).value[i] = _
    exact (fixedNatural_bit (nameWidth n) value.val i valid).trans (by
      simp only [name, List.getElem_map, List.getElem_finRange, Fin.val_cast])

theorem nameField_visits (value : Fin n) : (nameField value).visits = 5 * nameWidth n + 4 := by
  change (fixedNatural (nameWidth n) value.val).visits + 3 = _
  rw [fixedNatural_visits]

def sequence (item : α → Write) : List α → Write
  | [] => single false
  | head :: tail => cons true (join (item head) (sequence item tail))

theorem sequence_value (item : α → Write) (items : List α) :
    (sequence item items).value = FiniteBinaryEncoding.sequence (fun datum => (item datum).value) items := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [sequence, cons, join_value, ih, FiniteBinaryEncoding.sequence, List.cons_append]

theorem sequence_visits (item : α → Write) (items : List α) (cap : Nat)
    (budget : ∀ datum ∈ items, (item datum).visits + 2 * (item datum).value.length + 3 ≤ cap) :
    (sequence item items).visits ≤ 1 + items.length * cap := by
  induction items with
  | nil => simp [sequence, single]
  | cons head tail ih =>
    have first := budget head List.mem_cons_self
    have next := ih (fun datum appears => budget datum (List.mem_cons_of_mem _ appears))
    simp only [sequence, cons, join_visits, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- A useful per-field form when nested record lengths differ. It keeps
every traversal and appended copy charged by the final serialized length. -/
theorem sequence_linear (item : α → Write) (items : List α) (rate : Nat)
    (budget : ∀ datum ∈ items, (item datum).visits ≤ rate * ((item datum).value.length + 1)) :
    (sequence item items).visits ≤ (rate + 4) * (sequence item items).value.length := by
  induction items with
  | nil =>
    change 1 ≤ (rate + 4) * 1
    rw [Nat.mul_one]
    omega
  | cons head tail ih =>
    have first := budget head List.mem_cons_self
    have next := ih (fun datum appears => budget datum (List.mem_cons_of_mem _ appears))
    change (join (item head) (sequence item tail)).visits + 1 ≤
      (rate + 4) * ((true :: (join (item head) (sequence item tail)).value).length)
    simp only [join_visits, join_value, List.length_cons, List.length_append, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at first next
    omega


theorem single_linear (bit : Bool) : (single bit).Linear 1 := by
  change 1 ≤ 2
  decide

theorem cons_linear (bit : Bool) {encoded : Write} {rate : Nat}
    (checked : encoded.Linear rate) (positive : 1 ≤ rate) : (cons bit encoded).Linear rate := by
  unfold Counted.Linear at checked ⊢
  simp only [cons, List.length_cons, Nat.mul_add, Nat.mul_one] at checked ⊢
  omega

theorem join_linear {left right : Write} {rate : Nat}
    (first : left.Linear rate) (second : right.Linear rate) : (join left right).Linear (2 * rate + 4) := by
  unfold Counted.Linear at first second ⊢
  rw [join_visits, join_value, List.length_append]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at first second ⊢
  omega

theorem replicate_linear (n : Nat) (bit : Bool) : (replicate n bit).Linear 1 := by
  unfold Counted.Linear
  rw [replicate_value, List.length_replicate, replicate_visits, Nat.one_mul]
  exact Nat.le_refl _

theorem nameField_linear (value : Fin n) : (nameField value).Linear 5 := by
  unfold Counted.Linear
  rw [nameField_value, name_length, nameField_visits, Nat.mul_add, Nat.mul_one]
  omega

theorem sequence_linear_of_fields (item : α → Write) (items : List α) (rate : Nat)
    (budget : ∀ datum ∈ items, (item datum).Linear rate) :
    (sequence item items).Linear (rate + 4) := by
  unfold Counted.Linear
  exact Nat.le_trans (sequence_linear item items rate budget) (Nat.mul_le_mul_left _ (Nat.le_succ _))

def binaryDigits (digits : Bits) : Write := sequence single digits

theorem binaryDigits_value (digits : Bits) :
    (binaryDigits digits).value = FiniteBinaryEncoding.sequence List.singleton digits :=
  sequence_value ..

theorem binaryDigits_linear (digits : Bits) : (binaryDigits digits).Linear 5 :=
  sequence_linear_of_fields _ _ 1 (fun bit _ => single_linear bit)

end Writer

end Thesis.Probability.BitStream
