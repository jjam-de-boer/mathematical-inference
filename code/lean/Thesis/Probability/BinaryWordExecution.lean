import Thesis.Probability.BitStreamWriter
import Thesis.Probability.SparseIntegerPolynomial

namespace Thesis.Probability.BitStream

/-!
# Bit operations on unsigned words

A word is a little-endian Boolean list, with high zero digits allowed.
The arithmetic routines below return their results together with the
number of bits visited or written by their loops. The width in these
bounds is the actual operand length, independent of the represented
natural number. In particular division by two takes a suffix and
multiplication uses one shifted addition per bit.
-/

namespace BinaryWord

private def addBit (carry a b : Bool) : Bool × Bool :=
  (xor (xor a b) carry, (a && b) || (carry && (a || b)))

private theorem addBit_correct (carry a b : Bool) :
    (addBit carry a b).1.toNat + 2 * (addBit carry a b).2.toNat = carry.toNat + a.toNat + b.toNat := by
  cases carry <;> cases a <;> cases b <;> decide

/-- Advance the carry and visit the remaining pair of suffixes. If one
operand runs out, the corresponding later bits are zero. -/
def add (carry : Bool) : (left right : Bits) → Counted Bits
  | [], [] => ⟨[carry], 1⟩
  | a :: left, [] =>
    let digit := addBit carry a false
    let rest := add digit.2 left []
    ⟨digit.1 :: rest.value, rest.visits + 8⟩
  | [], b :: right =>
    let digit := addBit carry false b
    let rest := add digit.2 [] right
    ⟨digit.1 :: rest.value, rest.visits + 8⟩
  | a :: left, b :: right =>
    let digit := addBit carry a b
    let rest := add digit.2 left right
    ⟨digit.1 :: rest.value, rest.visits + 8⟩
termination_by left right => left.length + right.length

theorem add_value (carry : Bool) (left right : Bits) :
    BinaryNatural.decode (add carry left right).value =
      carry.toNat + BinaryNatural.decode left + BinaryNatural.decode right := by
  match left, right with
  | [], [] => simp only [add, BinaryNatural.decode, Nat.mul_zero, Nat.add_zero]
  | a :: left, [] =>
    rw [add]
    have digit := addBit_correct carry a false
    have tail := add_value (addBit carry a false).2 left []
    simp only [BinaryNatural.decode, Bool.toNat_false, Nat.add_zero] at digit tail ⊢
    omega
  | [], b :: right =>
    rw [add]
    have digit := addBit_correct carry false b
    have tail := add_value (addBit carry false b).2 [] right
    simp only [BinaryNatural.decode, Bool.toNat_false, Nat.add_zero] at digit tail ⊢
    omega
  | a :: left, b :: right =>
    rw [add]
    have digit := addBit_correct carry a b
    have tail := add_value (addBit carry a b).2 left right
    simp only [BinaryNatural.decode] at tail ⊢
    omega
termination_by left.length + right.length

theorem add_length (carry : Bool) (left right : Bits) :
    (add carry left right).value.length = max left.length right.length + 1 := by
  match left, right with
  | [], [] => rw [add]; rfl
  | a :: left, [] =>
    rw [add]
    have tail := add_length (addBit carry a false).2 left []
    simp only [List.length_cons, List.length_nil, Nat.max_zero] at tail ⊢
    omega
  | [], b :: right =>
    rw [add]
    have tail := add_length (addBit carry false b).2 [] right
    simp only [List.length_cons, List.length_nil, Nat.zero_max] at tail ⊢
    omega
  | a :: left, b :: right =>
    rw [add]
    have tail := add_length (addBit carry a b).2 left right
    simp only [List.length_cons]
    have width : max (left.length + 1) (right.length + 1) = max left.length right.length + 1 := by omega
    rw [width]
    omega
termination_by left.length + right.length

theorem add_visits (carry : Bool) (left right : Bits) :
    (add carry left right).visits ≤ 8 * (left.length + right.length) + 1 := by
  match left, right with
  | [], [] => rw [add]; exact Nat.le_refl _
  | a :: left, [] =>
    rw [add]
    have tail := add_visits (addBit carry a false).2 left []
    simp only [List.length_cons, List.length_nil] at tail ⊢
    omega
  | [], b :: right =>
    rw [add]
    have tail := add_visits (addBit carry false b).2 [] right
    simp only [List.length_cons, List.length_nil] at tail ⊢
    omega
  | a :: left, b :: right =>
    rw [add]
    have tail := add_visits (addBit carry a b).2 left right
    simp only [List.length_cons]
    omega
termination_by left.length + right.length

def half (value : Bits) : Counted Bits :=
  match value with
  | [] => ⟨[], 1⟩
  | _ :: high => ⟨high, 1⟩

theorem half_value (value : Bits) : BinaryNatural.decode (half value).value = (BinaryNatural.decode value) / 2 := by
  cases value with
  | nil => rfl
  | cons bit rest =>
    change (BinaryNatural.decode rest) = (bit.toNat + 2 * (BinaryNatural.decode rest)) / 2
    cases bit <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.zero_add] <;> omega

def multiply (left right : Bits) : Counted Bits :=
  match left with
  | [] => ⟨[], 1⟩
  | bit :: rest =>
    let tail := multiply rest right
    let shifted := false :: tail.value
    if bit then
      let joined := add false right shifted
      ⟨joined.value, tail.visits + joined.visits + 4⟩
    else ⟨shifted, tail.visits + 3⟩

theorem multiply_value (left right : Bits) :
    BinaryNatural.decode (multiply left right).value = (BinaryNatural.decode left) * (BinaryNatural.decode right) := by
  induction left with
  | nil => simp [multiply, BinaryNatural.decode]
  | cons bit rest ih =>
    cases bit
    · simp only [multiply, Bool.false_eq_true, if_false, BinaryNatural.decode, Bool.toNat_false,
        Nat.zero_add, Nat.mul_assoc, ih]
    · simp only [multiply, if_true, add_value, BinaryNatural.decode, Bool.toNat_true, Bool.toNat_false,
        Nat.zero_add, ih, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

theorem multiply_length (left right : Bits) :
    (multiply left right).value.length ≤ 2 * left.length + right.length := by
  induction left with
  | nil => simp [multiply]
  | cons bit rest ih =>
    cases bit
    · simp only [multiply, Bool.false_eq_true, if_false, List.length_cons]
      omega
    · simp only [multiply, if_true, add_length, List.length_cons]
      omega

theorem multiply_visits (left right : Bits) :
    (multiply left right).visits ≤ 1 + left.length * (16 * (left.length + right.length + 1) + 5) := by
  induction left with
  | nil => simp [multiply]
  | cons bit rest ih =>
    have growth := Nat.mul_le_mul_left rest.length
      (show 16 * (rest.length + right.length + 1) + 5 ≤ 16 * (rest.length + 1 + right.length + 1) + 5 by omega)
    have shifted := multiply_length rest right
    cases bit
    · simp only [multiply, Bool.false_eq_true, if_false, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · have cost := add_visits false right (false :: (multiply rest right).value)
      simp only [List.length_cons] at cost
      simp only [multiply, if_true, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

end BinaryWord

end Thesis.Probability.BitStream
