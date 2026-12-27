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


private def addAccum (carry : Bool) : (left right rev : Bits) → Nat → Counted Bits
  | [], [], rev, work => ⟨(carry::rev).reverse,work+2*rev.length+3⟩
  | a::left, [], rev, work =>
    let digit := addBit carry a false
    addAccum digit.2 left [] (digit.1::rev) (work+8)
  | [], b::right, rev, work =>
    let digit := addBit carry false b
    addAccum digit.2 [] right (digit.1::rev) (work+8)
  | a::left, b::right, rev, work =>
    let digit := addBit carry a b
    addAccum digit.2 left right (digit.1::rev) (work+8)
termination_by left right _ _ => left.length+right.length

private theorem addAccum_result (carry : Bool) (left right rev : Bits) (work : Nat) :
    let actual := addAccum carry left right rev work
    let simple := add carry left right
    actual.value = rev.reverse ++ simple.value ∧
      actual.visits = work+simple.visits+2*(rev.length+simple.value.length) := by
  match left, right with
  | [], [] =>
    rw [addAccum,add]
    exact ⟨by simp,by simp; omega⟩
  | a::left, [] =>
    rw [addAccum,add]
    obtain ⟨result,cost⟩ := addAccum_result (addBit carry a false).2 left []
      ((addBit carry a false).1::rev) (work+8)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at result cost
    exact ⟨result,by simp only [cost,List.length_cons]; omega⟩
  | [], b::right =>
    rw [addAccum,add]
    obtain ⟨result,cost⟩ := addAccum_result (addBit carry false b).2 [] right
      ((addBit carry false b).1::rev) (work+8)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at result cost
    exact ⟨result,by simp only [cost,List.length_cons]; omega⟩
  | a::left, b::right =>
    rw [addAccum,add]
    obtain ⟨result,cost⟩ := addAccum_result (addBit carry a b).2 left right
      ((addBit carry a b).1::rev) (work+8)
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons] at result cost
    exact ⟨result,by simp only [cost,List.length_cons]; omega⟩
termination_by left.length+right.length

/-- Ripple-carry addition with the prefix stored in reverse. The final
length and reversal each count one visit per output bit. This form
keeps wide arithmetic from consuming one stack frame per output bit. -/
def addStack (carry : Bool) (left right : Bits) : Counted Bits :=
  addAccum carry left right [] 0

theorem addStack_eq (carry : Bool) (left right : Bits) :
    (addStack carry left right).value = (add carry left right).value := by
  simpa only [addStack,List.reverse_nil,List.nil_append] using (addAccum_result carry left right [] 0).1

private theorem add_length_clock (carry : Bool) (left right : Bits) :
    (add carry left right).visits+1 ≥ 2*(add carry left right).value.length := by
  match left, right with
  | [], [] => rw [add]; change 1+1 ≥ 2*1; decide
  | a::left, [] =>
    rw [add]
    have prior := add_length_clock (addBit carry a false).2 left []
    simp only [List.length_cons]
    omega
  | [], b::right =>
    rw [add]
    have prior := add_length_clock (addBit carry false b).2 [] right
    simp only [List.length_cons]
    omega
  | a::left, b::right =>
    rw [add]
    have prior := add_length_clock (addBit carry a b).2 left right
    simp only [List.length_cons]
    omega
termination_by left.length+right.length

theorem addStack_relative_clock (carry : Bool) (left right : Bits) :
    (addStack carry left right).visits ≤ 2*(add carry left right).visits+1 := by
  have reached := (addAccum_result carry left right [] 0).2
  simp only [List.length_nil,Nat.zero_add] at reached
  have covered := add_length_clock carry left right
  change (addAccum carry left right [] 0).visits ≤ _
  omega

private def multiplyAdvance (right : Bits) (bit : Bool) (out : Counted Bits) : Counted Bits :=
  let shifted := false::out.value
  if bit then
    let joined := addStack false right shifted
    ⟨joined.value,out.visits+joined.visits+4⟩
  else ⟨shifted,out.visits+3⟩

private def multiplyAccum (right : Bits) : Bits → Counted Bits → Counted Bits
  | [], out => out
  | bit::tail, out => multiplyAccum right tail (multiplyAdvance right bit out)

private theorem multiplyAccum_append (right high low : Bits) (out : Counted Bits) :
    multiplyAccum right (high++low) out = multiplyAccum right low (multiplyAccum right high out) := by
  induction high generalizing out with
  | nil => rfl
  | cons bit high ih => exact ih (multiplyAdvance right bit out)

private theorem multiplyAccum_result (left right : Bits) :
    let actual := multiplyAccum right left.reverse ⟨[],1⟩
    let simple := multiply left right
    actual.value = simple.value ∧ actual.visits ≤ 2*simple.visits := by
  induction left with
  | nil => exact ⟨rfl,by change 1 ≤ 2*1; decide⟩
  | cons bit rest ih =>
    let actual := multiplyAccum right rest.reverse ⟨[],1⟩
    let simple := multiply rest right
    have result : actual.value = simple.value := ih.1
    have clock : actual.visits ≤ 2*simple.visits := ih.2
    rw [List.reverse_cons,multiplyAccum_append]
    change (multiplyAdvance right bit actual).value = (multiply (bit::rest) right).value ∧
      (multiplyAdvance right bit actual).visits ≤ 2*(multiply (bit::rest) right).visits
    cases bit
    · simp only [multiplyAdvance,multiply,Bool.false_eq_true,if_false]
      exact ⟨congrArg (false :: ·) result,by change actual.visits+3 ≤ 2*(simple.visits+3); omega⟩
    · let shifted := false :: simple.value
      have work := addStack_relative_clock false right shifted
      simp only [multiplyAdvance,multiply,if_true]
      rw [result]
      exact ⟨addStack_eq false right shifted,by
        change actual.visits+(addStack false right shifted).visits+4 ≤ 2*(simple.visits+(add false right shifted).visits+4)
        omega⟩

/-- A high-to-low sweep implements the same shifted additions as
`multiply`. Both this sweep and the carry pass can run at constant
stack depth. The explicit reversal charge is linear in the left word. -/
def multiplyStack (left right : Bits) : Counted Bits :=
  let scanned := multiplyAccum right left.reverse ⟨[],1⟩
  ⟨scanned.value,scanned.visits+2*left.length+1⟩

theorem multiplyStack_eq (left right : Bits) :
    (multiplyStack left right).value = (multiply left right).value :=
  (multiplyAccum_result left right).1

theorem multiplyStack_visits (left right : Bits) :
    (multiplyStack left right).visits ≤ 3+left.length*(32*(left.length+right.length+1)+12) := by
  have clock := (multiplyAccum_result left right).2
  have base := multiply_visits left right
  change (multiplyAccum right left.reverse ⟨[],1⟩).visits+2*left.length+1 ≤ _
  let N := left.length+right.length+1
  have identity : 2*(left.length*(16*N+5))+2*left.length = left.length*(32*N+12) := by
    calc
      _ = left.length*(2*(16*N+5))+left.length*2 := by ac_rfl
      _ = left.length*(2*(16*N+5)+2) := (Nat.mul_add _ _ _).symm
      _ = _ := congrArg (left.length * ·) (by omega)
  change (multiply left right).visits ≤ 1+left.length*(16*N+5) at base
  change _ ≤ 3+left.length*(32*N+12)

  omega

theorem addStack_value (carry : Bool) (left right : Bits) :
    BinaryNatural.decode (addStack carry left right).value =
      carry.toNat + BinaryNatural.decode left + BinaryNatural.decode right := by
  rw [addStack_eq,add_value]

theorem addStack_length (carry : Bool) (left right : Bits) :
    (addStack carry left right).value.length = max left.length right.length + 1 := by
  rw [addStack_eq,add_length]

theorem addStack_visits (carry : Bool) (left right : Bits) :
    (addStack carry left right).visits ≤ 16*(left.length+right.length)+3 := by
  have work := addStack_relative_clock carry left right
  have base := add_visits carry left right
  omega

theorem multiplyStack_value (left right : Bits) :
    BinaryNatural.decode (multiplyStack left right).value = BinaryNatural.decode left * BinaryNatural.decode right := by
  rw [multiplyStack_eq,multiply_value]

theorem multiplyStack_length (left right : Bits) :
    (multiplyStack left right).value.length ≤ 2*left.length+right.length := by
  rw [multiplyStack_eq]
  exact multiply_length left right

private def digitOrder (high : Ordering) (a b : Bool) : Ordering :=
  match high with
  | .lt => .lt
  | .gt => .gt
  | .eq => if a = b then .eq else if a then .gt else .lt

private theorem digitOrder_correct (a b : Bool) (left right : Nat) :
    digitOrder (compare left right) a b = compare (a.toNat + 2 * left) (b.toNat + 2 * right) := by
  cases ordering : compare left right with
  | lt =>
    have grows := Nat.compare_eq_lt.mp ordering
    cases a <;> cases b <;>
      simp only [digitOrder, Bool.toNat_false, Bool.toNat_true, Nat.zero_add] <;>
      exact (Nat.compare_eq_lt.mpr (by omega)).symm
  | gt =>
    have grows := Nat.compare_eq_gt.mp ordering
    cases a <;> cases b <;>
      simp only [digitOrder, Bool.toNat_false, Bool.toNat_true, Nat.zero_add] <;>
      exact (Nat.compare_eq_gt.mpr (by omega)).symm
  | eq =>
    have same := Nat.compare_eq_eq.mp ordering
    subst right
    cases a <;> cases b
    · exact (Nat.compare_eq_eq.mpr rfl).symm
    · exact (Nat.compare_eq_lt.mpr (by change 0 + 2 * left < 1 + 2 * left; omega)).symm
    · exact (Nat.compare_eq_gt.mpr (by change 0 + 2 * left < 1 + 2 * left; omega)).symm
    · exact (Nat.compare_eq_eq.mpr rfl).symm

/-- Compare equal-width operands, or treat the missing high bits of a
shorter operand as zero. The low digit orders equal high parts. -/
def order : (left right : Bits) → Counted Ordering
  | [], [] => ⟨.eq, 1⟩
  | a :: left, [] =>
    let upper := order left []
    ⟨digitOrder upper.value a false, upper.visits + 5⟩
  | [], b :: right =>
    let upper := order [] right
    ⟨digitOrder upper.value false b, upper.visits + 5⟩
  | a :: left, b :: right =>
    let upper := order left right
    ⟨digitOrder upper.value a b, upper.visits + 5⟩
termination_by left right => left.length + right.length

theorem order_value (left right : Bits) :
    (order left right).value = compare (BinaryNatural.decode left) (BinaryNatural.decode right) := by
  match left, right with
  | [], [] => rw [order]; rfl
  | a :: left, [] =>
    rw [order]
    change digitOrder (order left []).value a false = _
    rw [order_value left [], digitOrder_correct]
    rfl
  | [], b :: right =>
    rw [order]
    change digitOrder (order [] right).value false b = _
    rw [order_value [] right, digitOrder_correct]
    rfl
  | a :: left, b :: right =>
    rw [order]
    change digitOrder (order left right).value a b = _
    rw [order_value left right, digitOrder_correct]
    rfl
termination_by left.length + right.length

theorem order_visits (left right : Bits) :
    (order left right).visits ≤ 5 * (left.length + right.length) + 1 := by
  match left, right with
  | [], [] => rw [order]; exact Nat.le_refl _
  | a :: left, [] =>
    rw [order]
    have tail := order_visits left []
    simp only [List.length_cons, List.length_nil] at tail ⊢
    omega
  | [], b :: right =>
    rw [order]
    have tail := order_visits [] right
    simp only [List.length_cons, List.length_nil] at tail ⊢
    omega
  | a :: left, b :: right =>
    rw [order]
    have tail := order_visits left right
    simp only [List.length_cons]
    omega
termination_by left.length + right.length

private def higherOrder (low high : Ordering) : Ordering :=
  match high with
  | .eq => low
  | .lt => .lt
  | .gt => .gt

private theorem higherOrder_assoc (a b c : Ordering) :
    higherOrder (higherOrder a b) c = higherOrder a (higherOrder b c) := by
  cases b <;> cases c <;> rfl

private theorem extend_order (a b : Bool) (high : Ordering) :
    higherOrder (digitOrder .eq a b) high = digitOrder high a b := by
  cases high <;> rfl

private def orderAccum (low : Ordering) : (left right : Bits) → Nat → Counted Ordering
  | [], [], work => ⟨low,work+1⟩
  | a::left, [], work => orderAccum (higherOrder low (digitOrder .eq a false)) left [] (work+8)
  | [], b::right, work => orderAccum (higherOrder low (digitOrder .eq false b)) [] right (work+8)
  | a::left, b::right, work => orderAccum (higherOrder low (digitOrder .eq a b)) left right (work+8)
termination_by left right _ => left.length+right.length

private theorem orderAccum_result (low : Ordering) (left right : Bits) (work : Nat) :
    let actual := orderAccum low left right work
    actual.value = higherOrder low (order left right).value ∧
      actual.visits ≤ work+8*(left.length+right.length)+1 := by
  match left, right with
  | [], [] => rw [order,orderAccum]; exact ⟨rfl,by change work+1 ≤ work+1; exact Nat.le_refl _⟩
  | a::left, [] =>
    rw [order,orderAccum]
    obtain ⟨val,cost⟩ := orderAccum_result (higherOrder low (digitOrder .eq a false)) left [] (work+8)
    exact ⟨val.trans (by rw [higherOrder_assoc,extend_order]),by simp only [List.length_cons]; omega⟩
  | [], b::right =>
    rw [order,orderAccum]
    obtain ⟨val,cost⟩ := orderAccum_result (higherOrder low (digitOrder .eq false b)) [] right (work+8)
    exact ⟨val.trans (by rw [higherOrder_assoc,extend_order]),by simp only [List.length_cons]; omega⟩
  | a::left, b::right =>
    rw [order,orderAccum]
    obtain ⟨val,cost⟩ := orderAccum_result (higherOrder low (digitOrder .eq a b)) left right (work+8)
    exact ⟨val.trans (by rw [higherOrder_assoc,extend_order]),by simp only [List.length_cons]; omega⟩
termination_by left.length+right.length

/-- Each new differing column supersedes the order of the lower bits.
This tail-recursive scan works even for the wide products made by the
rational comparison. -/
def orderStack (left right : Bits) : Counted Ordering := orderAccum .eq left right 0

theorem orderStack_eq (left right : Bits) : (orderStack left right).value = (order left right).value := by
  apply Eq.trans (orderAccum_result .eq left right 0).1
  cases (order left right).value <;> rfl

theorem orderStack_value (left right : Bits) :
    (orderStack left right).value = compare (BinaryNatural.decode left) (BinaryNatural.decode right) := by
  rw [orderStack_eq,order_value]

theorem orderStack_visits (left right : Bits) :
    (orderStack left right).visits ≤ 8*(left.length+right.length)+1 := by
  simpa only [orderStack,Nat.zero_add] using (orderAccum_result .eq left right 0).2

/-- Low zero bits are positional padding; high zero bits are removable
without changing the represented unsigned value. -/
def trim : Bits → Counted Bits
  | [] => ⟨[], 1⟩
  | bit :: tail =>
    let upper := trim tail
    match upper.value with
    | [] => if bit then ⟨[true], upper.visits + 4⟩ else ⟨[], upper.visits + 4⟩
    | _ :: _ => ⟨bit :: upper.value, upper.visits + 4⟩

theorem trim_value (value : Bits) :
    BinaryNatural.decode (trim value).value = BinaryNatural.decode value := by
  induction value with
  | nil => rfl
  | cons bit tail ih =>
    cases seen : (trim tail).value with
    | nil =>
      rw [seen] at ih
      have empty : BinaryNatural.decode tail = 0 := ih.symm
      cases bit <;> simp only [trim, seen, if_true, if_false, Bool.false_eq_true,
        BinaryNatural.decode, Nat.mul_zero, Nat.add_zero, Bool.toNat_false, empty]
    | cons head rest =>
      simp only [trim, seen, BinaryNatural.decode]
      rw [seen] at ih
      rw [← ih]
      rfl

theorem trim_visits (value : Bits) : (trim value).visits = 4 * value.length + 1 := by
  induction value with
  | nil => rfl
  | cons bit tail ih =>
    cases seen : (trim tail).value <;> cases bit <;>
      simp only [trim, seen, if_true, if_false, Bool.false_eq_true, ih, List.length_cons, Nat.mul_add, Nat.mul_one] <;> omega

/-- Binary length can be determined by trimming and one scan. Using it
as a word instruction costs a linear number of digit operations, even
with noncanonical padded input. -/
def activeWidth (value : Bits) : Counted Nat :=
  let significant := trim value
  let length := Counted.length significant.value
  ⟨length.value, significant.visits + length.visits + 2⟩

theorem trim_length_le (value : Bits) : (trim value).value.length ≤ value.length := by
  induction value with
  | nil => exact Nat.le_refl _
  | cons bit tail ih =>
    cases seen : (trim tail).value <;> cases bit <;>
      simp only [trim, seen, if_true, if_false, Bool.false_eq_true, List.length_cons, List.length_nil] at ih ⊢ <;> omega

theorem activeWidth_visits (value : Bits) : (activeWidth value).visits ≤ 5 * value.length + 4 := by
  have fits := trim_length_le value
  simp only [activeWidth, trim_visits, Counted.length_visits]
  omega

private def borrowBit (borrow a b : Bool) : Bool × Bool :=
  (xor (xor a b) borrow, (!a && (b || borrow)) || (b && borrow))

private theorem borrowBit_correct (borrow a b : Bool) :
    a.toNat + 2 * (borrowBit borrow a b).2.toNat =
      b.toNat + borrow.toNat + (borrowBit borrow a b).1.toNat := by
  cases borrow <;> cases a <;> cases b <;> decide

/-- The end flag records an underflow at the width of the wider operand. -/
def borrowSubtract (borrow : Bool) : (left right : Bits) → Counted (Bits × Bool)
  | [], [] => ⟨([], borrow), 1⟩
  | a :: left, [] =>
    let digit := borrowBit borrow a false
    let rest := borrowSubtract digit.2 left []
    ⟨(digit.1 :: rest.value.1, rest.value.2), rest.visits + 8⟩
  | [], b :: right =>
    let digit := borrowBit borrow false b
    let rest := borrowSubtract digit.2 [] right
    ⟨(digit.1 :: rest.value.1, rest.value.2), rest.visits + 8⟩
  | a :: left, b :: right =>
    let digit := borrowBit borrow a b
    let rest := borrowSubtract digit.2 left right
    ⟨(digit.1 :: rest.value.1, rest.value.2), rest.visits + 8⟩
termination_by left right => left.length + right.length

private theorem borrowSubtract_step_value (borrow a b : Bool) (left right : Bits) (rest : Bits × Bool)
    (related : BinaryNatural.decode left + rest.2.toNat * 2 ^ rest.1.length =
      BinaryNatural.decode right + (borrowBit borrow a b).2.toNat + BinaryNatural.decode rest.1) :
    BinaryNatural.decode (a :: left) + rest.2.toNat * 2 ^ ((borrowBit borrow a b).1 :: rest.1).length =
      BinaryNatural.decode (b :: right) + borrow.toNat + BinaryNatural.decode ((borrowBit borrow a b).1 :: rest.1) := by
  have bit := borrowBit_correct borrow a b
  simp only [BinaryNatural.decode, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc]
  have scaled : rest.2.toNat * (2 ^ rest.1.length * 2) = 2 * (rest.2.toNat * 2 ^ rest.1.length) := by ac_rfl
  simp only [Nat.mul_assoc] at *
  rw [scaled]
  omega

theorem borrowSubtract_value (borrow : Bool) (left right : Bits) :
    let result := (borrowSubtract borrow left right).value
    BinaryNatural.decode left + result.2.toNat * 2 ^ result.1.length =
      BinaryNatural.decode right + borrow.toNat + BinaryNatural.decode result.1 := by
  match left, right with
  | [], [] => rw [borrowSubtract]; simp [BinaryNatural.decode]
  | a :: left, [] =>
    rw [borrowSubtract]
    exact borrowSubtract_step_value borrow a false left [] _ (borrowSubtract_value _ left [])
  | [], b :: right =>
    rw [borrowSubtract]
    exact borrowSubtract_step_value borrow false b [] right _ (borrowSubtract_value _ [] right)
  | a :: left, b :: right =>
    rw [borrowSubtract]
    exact borrowSubtract_step_value borrow a b left right _ (borrowSubtract_value _ left right)
termination_by left.length + right.length

theorem borrowSubtract_visits (borrow : Bool) (left right : Bits) :
    (borrowSubtract borrow left right).visits ≤ 8 * (left.length + right.length) + 1 := by
  match left, right with
  | [], [] => rw [borrowSubtract]; exact Nat.le_refl _
  | a :: left, [] =>
    rw [borrowSubtract]
    have tail := borrowSubtract_visits (borrowBit borrow a false).2 left []
    simp only [List.length_cons, List.length_nil] at tail ⊢
    omega
  | [], b :: right =>
    rw [borrowSubtract]
    have tail := borrowSubtract_visits (borrowBit borrow false b).2 [] right
    simp only [List.length_cons, List.length_nil] at tail ⊢
    omega
  | a :: left, b :: right =>
    rw [borrowSubtract]
    have tail := borrowSubtract_visits (borrowBit borrow a b).2 left right
    simp only [List.length_cons]
    omega
termination_by left.length + right.length

theorem decode_lt_pow_length (word : Bits) : BinaryNatural.decode word < 2 ^ word.length := by
  induction word with
  | nil => decide
  | cons head rest ih =>
    simp only [BinaryNatural.decode, List.length_cons, Nat.pow_succ]
    cases head <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_add] <;> omega

/-- The trimmed width gives a strict power-of-two bound, even for
zero or for words supplied with arbitrary high zero padding. -/
theorem activeWidth_value_bound (word : Bits) :
    BinaryNatural.decode word < 2^(activeWidth word).value := by
  simpa only [activeWidth,Counted.length_value,trim_value] using
    decode_lt_pow_length (trim word).value

theorem activeWidth_value_le (word : Bits) : (activeWidth word).value ≤ word.length := by
  simpa only [activeWidth,Counted.length_value] using trim_length_le word

def subtract (left right : Bits) : Counted Bits :=
  let result := borrowSubtract false left right
  ⟨if result.value.2 then [] else result.value.1, result.visits + 2⟩

theorem subtract_value (left right : Bits) :
    BinaryNatural.decode (subtract left right).value = BinaryNatural.decode left - BinaryNatural.decode right := by
  let result := (borrowSubtract false left right).value
  have difference := borrowSubtract_value false left right
  change BinaryNatural.decode left + result.2.toNat * 2 ^ result.1.length =
    BinaryNatural.decode right + false.toNat + BinaryNatural.decode result.1 at difference
  have below := decode_lt_pow_length result.1
  change BinaryNatural.decode (if result.2 then [] else result.1) =
    BinaryNatural.decode left - BinaryNatural.decode right
  cases sign : result.2
  · simp only [sign, if_false, Bool.false_eq_true, Bool.toNat_false, Nat.zero_mul, Nat.add_zero] at difference ⊢
    omega
  · simp only [sign, if_true, Bool.toNat_true, Bool.toNat_false, Nat.one_mul, Nat.add_zero,
      BinaryNatural.decode] at difference ⊢
    omega

theorem subtract_visits (left right : Bits) :
    (subtract left right).visits ≤ 8 * (left.length + right.length) + 3 :=
  Nat.add_le_add_right (borrowSubtract_visits false left right) 2

/-- A uniform tariff for a scalar operation or a copy of a bounded word.
The input bound is the number of digits of each operand. The tariff allows
one padded carry digit and covers the schoolbook product, which is more
expensive than the other scalar operations. -/
def tariff (width : Nat) : Nat := 100 * (width + 1) ^ 2

theorem tariff_covers (left right : Bits) (width : Nat)
    (leftFits : left.length ≤ width) (rightFits : right.length ≤ width) :
    (add false left right).visits ≤ tariff width ∧
    (subtract left right).visits ≤ tariff width ∧
    (multiply left right).visits ≤ tariff width ∧
    (order left right).visits ≤ tariff width ∧
    (activeWidth left).visits ≤ tariff width ∧
    (Counted.append left ([] : Bits)).visits ≤ tariff width := by
  let w := width + 1
  have wPositive : 1 ≤ w := Nat.succ_pos width
  have wSquare : w ≤ w ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ wPositive
  have wOne : 1 ≤ w ^ 2 := Nat.le_trans wPositive wSquare
  have ad := add_visits false left right
  have su := subtract_visits left right
  have cmp := order_visits left right
  have size := activeWidth_visits left
  have copied := Counted.append_visits left ([] : Bits)
  have multiplied := multiply_visits left right
  have common : 16 * (left.length + right.length + 1) + 5 ≤ 37 * w := by
    dsimp only [w]
    omega
  have product : left.length * (16 * (left.length + right.length + 1) + 5) ≤ 37 * w ^ 2 := by
    calc
      _ ≤ w * (37 * w) := Nat.mul_le_mul (Nat.le_trans leftFits (Nat.le_succ _)) common
      _ = _ := by rw [Nat.pow_two]; ac_rfl
  have wid : width ≤ w ^ 2 := Nat.le_trans (Nat.le_succ _) wSquare
  unfold tariff
  change _ ≤ 100 * w ^ 2 ∧ _ ≤ 100 * w ^ 2 ∧ _ ≤ 100 * w ^ 2 ∧
    _ ≤ 100 * w ^ 2 ∧ _ ≤ 100 * w ^ 2 ∧ _ ≤ 100 * w ^ 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The extra scans for wide arithmetic are covered by the same
quadratic word tariff. -/
theorem stack_tariff_covers (left right : Bits) (width : Nat)
    (leftFits : left.length ≤ width) (rightFits : right.length ≤ width) :
    (addStack false left right).visits ≤ tariff width ∧
    (multiplyStack left right).visits ≤ tariff width ∧
    (orderStack left right).visits ≤ tariff width := by
  let w := width+1
  have large : 1 ≤ w := Nat.succ_pos _
  have square : w ≤ w^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ large
  have window : width ≤ w^2 := Nat.le_trans (Nat.le_succ _) square
  have positive : 1 ≤ w^2 := Nat.le_trans large square
  have addWork := addStack_visits false left right
  have mulWork := multiplyStack_visits left right
  have cmpWork := orderStack_visits left right
  have linear : 32*(left.length+right.length+1)+12 ≤ 76*w := by
    change 32*(left.length+right.length+1)+12 ≤ 76*(width+1)
    omega
  have product : left.length*(32*(left.length+right.length+1)+12) ≤ 76*w^2 := by
    calc
      _ ≤ w*(76*w) := Nat.mul_le_mul (Nat.le_trans leftFits (Nat.le_succ _)) linear
      _ = _ := by rw [Nat.pow_two]; ac_rfl
  change _ ≤ 100*w^2 ∧ _ ≤ 100*w^2 ∧ _ ≤ 100*w^2
  exact ⟨by omega,by omega,by omega⟩

end BinaryWord

end Thesis.Probability.BitStream

namespace Thesis.Probability.BinaryNatural
open BitStream

/-- Canonical binary serialization reads parity and shifts the remaining
word until it reaches zero. Both operations use the low bit and the
high suffix of a binary representation. -/
def encodeCounted (value : Nat) : Counted Bits :=
  if positive : 0 < value then
    let tail := encodeCounted (value / 2)
    ⟨(value % 2 == 1) :: tail.value, tail.visits + 6⟩
  else ⟨[], 1⟩
termination_by value
decreasing_by exact Nat.div_lt_self positive (by decide)

theorem encodeCounted_value (value : Nat) : (encodeCounted value).value = encode value := by
  rw [encodeCounted, encode]
  split
  · rename_i positive
    simp only [encodeCounted_value (value / 2)]
  · rfl
termination_by value
decreasing_by exact Nat.div_lt_self (by assumption) (by decide)

theorem encodeCounted_visits (value : Nat) : (encodeCounted value).visits = 6 * (encode value).length + 1 := by
  rw [encodeCounted, encode]
  split
  · rename_i positive
    simp only [List.length_cons, encodeCounted_visits (value / 2), Nat.mul_add, Nat.mul_one]
  · rfl
termination_by value
decreasing_by exact Nat.div_lt_self (by assumption) (by decide)

theorem encode_length_le (value : Nat) : (encode value).length ≤ value := by
  rw [encode]
  split
  · rename_i positive
    have tail := encode_length_le (value / 2)
    have smaller := Nat.div_lt_self positive (show 1 < 2 by decide)
    simp only [List.length_cons]
    omega
  · exact Nat.zero_le _
termination_by value
decreasing_by exact Nat.div_lt_self (by assumption) (by decide)

theorem encode_length_pos (value : Nat) (positive : 0 < value) :
    (encode value).length = value.log2 + 1 := by
  by_cases large : 2 ≤ value
  · have halfPositive : 0 < value / 2 := by omega
    rw [encode, dif_pos positive, List.length_cons, encode_length_pos (value / 2) halfPositive,
      Nat.log2_def value, if_pos large]
  · have one : value = 1 := by omega
    subst value
    rw [encode_one]
    rfl
termination_by value
decreasing_by exact Nat.div_lt_self (by assumption) (by decide)

theorem encode_log2 (value : Nat) : (encode value).length - 1 = value.log2 := by
  by_cases positive : 0 < value
  · rw [encode_length_pos value positive, Nat.add_sub_cancel]
  · have eq : value = 0 := by omega
    subst value
    rw [encode_zero]
    rfl

end Thesis.Probability.BinaryNatural
