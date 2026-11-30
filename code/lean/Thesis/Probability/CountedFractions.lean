import Thesis.Probability.BinaryWordExecution
import Thesis.Probability.Distros.RationalLinearOrder

namespace Thesis.Probability.BitStream
open BinaryWord

/-!
# Scalar clocks for exact fraction operations

The operations use explicit signed numerators and positive denominators.
The word tariff comes from binary digit implementations. We use a
deliberately generous operand bound expressed in terms of the magnitude
fields. A signed operation uses one sign test and an unsigned operation,
or an unsigned comparison followed by addition or subtraction. Cross
products and their sum are charged separately.
-/

namespace Scalar

def natMul (a b : Nat) : Counted Nat :=
  ⟨a * b, tariff (a + b + 1)⟩

def natAdd (a b : Nat) : Counted Nat :=
  ⟨a + b, tariff (a + b + 1)⟩

def natSub (a b : Nat) : Counted Nat :=
  ⟨a - b, tariff (a + b + 1)⟩

def intMul (a b : Int) : Counted Int :=
  ⟨a * b, 3 * tariff (a.natAbs + b.natAbs + 2)⟩

def intAdd (a b : Int) : Counted Int :=
  ⟨a + b, 4 * tariff (a.natAbs + b.natAbs + 2)⟩

def intNeg (a : Int) : Counted Int :=
  ⟨-a, 2 * tariff (a.natAbs + 2)⟩

theorem natOperands_fit (a b : Nat) :
    (BinaryNatural.encode a).length ≤ a + b + 1 ∧
      (BinaryNatural.encode b).length ≤ a + b + 1 := by
  have left := BinaryNatural.encode_length_le a
  have right := BinaryNatural.encode_length_le b
  exact ⟨by omega, by omega⟩

theorem intOperands_fit (a b : Int) :
    (BinaryNatural.encode a.natAbs).length + 1 ≤ a.natAbs + b.natAbs + 2 ∧
      (BinaryNatural.encode b.natAbs).length + 1 ≤ a.natAbs + b.natAbs + 2 := by
  have left := BinaryNatural.encode_length_le a.natAbs
  have right := BinaryNatural.encode_length_le b.natAbs
  exact ⟨by omega, by omega⟩

theorem natMul_execution (a b : Nat) :
    let actual := multiply (BinaryNatural.encode a) (BinaryNatural.encode b)
    BinaryNatural.decode actual.value = (natMul a b).value ∧ actual.visits ≤ (natMul a b).visits := by
  obtain ⟨first, second⟩ := natOperands_fit a b
  refine ⟨?_, (tariff_covers _ _ _ first second).2.2.1⟩
  rw [multiply_value, BinaryNatural.decode_encode, BinaryNatural.decode_encode]
  rfl

theorem natAdd_execution (a b : Nat) :
    let actual := add false (BinaryNatural.encode a) (BinaryNatural.encode b)
    BinaryNatural.decode actual.value = (natAdd a b).value ∧ actual.visits ≤ (natAdd a b).visits := by
  obtain ⟨first, second⟩ := natOperands_fit a b
  refine ⟨?_, (tariff_covers _ _ _ first second).1⟩
  simp only [add_value, BinaryNatural.decode_encode, Bool.toNat_false, Nat.zero_add, natAdd]

theorem natSub_execution (a b : Nat) :
    let actual := subtract (BinaryNatural.encode a) (BinaryNatural.encode b)
    BinaryNatural.decode actual.value = (natSub a b).value ∧ actual.visits ≤ (natSub a b).visits := by
  obtain ⟨first, second⟩ := natOperands_fit a b
  refine ⟨?_, (tariff_covers _ _ _ first second).2.1⟩
  rw [subtract_value, BinaryNatural.decode_encode, BinaryNatural.decode_encode]
  rfl

/-- Logarithm of a canonical binary natural is its digit count minus
one, truncated at zero. It can use a single digit scan and a decrement. -/
def log2Digits (word : Bits) : Counted Nat :=
  let size := Counted.length word
  ⟨size.value - 1, size.visits + 2⟩

theorem log2Digits_execution (n : Nat) :
    (log2Digits (BinaryNatural.encode n)).value = Nat.log2 n ∧
      (log2Digits (BinaryNatural.encode n)).visits ≤ tariff ((BinaryNatural.encode n).length + 1) := by
  constructor
  · simp only [log2Digits, Counted.length_value, BinaryNatural.encode_log2]
  · simp only [log2Digits, Counted.length_visits, tariff]
    let k := (BinaryNatural.encode n).length + 1
    have lower : k + 1 ≤ (k + 1) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change k + 2 ≤ 100 * (k + 1) ^ 2
    omega

/-- A parity test reads only the low bit. Two halves implement the
division used for groups of four selector slots. -/
theorem divideFour_value (word : Bits) :
    BinaryNatural.decode (half (half word).value).value = BinaryNatural.decode word / 4 := by
  rw [half_value, half_value, Nat.div_div_eq_div_mul]

theorem lowBit_parity (word : Bits) :
    (word.headD false).toNat = BinaryNatural.decode word % 2 := by
  cases word with
  | nil => rfl
  | cons bit rest =>
    cases bit <;> simp only [List.headD, BinaryNatural.decode, Bool.toNat_false, Bool.toNat_true] <;> omega

private def signedMagnitude (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

private theorem signedMagnitude_value (a : Int) :
    signedMagnitude (decide (a < 0)) a.natAbs = a := by
  by_cases negative : a < 0
  · simpa only [signedMagnitude, decide_eq_true negative, if_true] using
      (Int.eq_neg_natAbs_of_nonpos (Int.le_of_lt negative)).symm
  · simpa only [signedMagnitude, decide_eq_false negative, Bool.false_eq_true, if_false] using
      Int.ofNat_natAbs_of_nonneg (Int.le_of_not_gt negative)

private theorem signedMagnitude_mul (negativeA negativeB : Bool) (a b : Nat) :
    signedMagnitude (xor negativeA negativeB) (a * b) =
      signedMagnitude negativeA a * signedMagnitude negativeB b := by
  cases negativeA <;> cases negativeB <;>
    simp [signedMagnitude, Bool.xor, Int.natCast_mul, Int.neg_mul, Int.mul_neg]

/-- Multiplication uses schoolbook arithmetic on the magnitudes and one
sign computation. The sign may be represented separately even when the
result is zero. -/
def signedProductDigits (a b : Int) : Counted (Bool × Bits) :=
  let work := multiply (BinaryNatural.encode a.natAbs) (BinaryNatural.encode b.natAbs)
  ⟨(xor (decide (a < 0)) (decide (b < 0)), work.value), work.visits + 5⟩

theorem intMul_execution (a b : Int) :
    let run := signedProductDigits a b
    signedMagnitude run.value.1 (BinaryNatural.decode run.value.2) = (intMul a b).value ∧
      run.visits ≤ (intMul a b).visits := by
  obtain ⟨first, second⟩ := intOperands_fit a b
  have leftFits : (BinaryNatural.encode a.natAbs).length ≤ a.natAbs + b.natAbs + 2 :=
    Nat.le_trans (Nat.le_succ _) first
  have rightFits : (BinaryNatural.encode b.natAbs).length ≤ a.natAbs + b.natAbs + 2 :=
    Nat.le_trans (Nat.le_succ _) second
  have paid := (tariff_covers _ _ _ leftFits rightFits).2.2.1
  have atLeast : 5 ≤ tariff (a.natAbs + b.natAbs + 2) := by
    unfold tariff
    have nn : 0 < (a.natAbs + b.natAbs + 2 + 1) ^ 2 := Nat.pow_pos (by omega)
    omega
  constructor
  · simp only [signedProductDigits, intMul, multiply_value, BinaryNatural.decode_encode,
      signedMagnitude_mul, signedMagnitude_value]
  · simp only [signedProductDigits, intMul]
    omega

/-- A sum with opposite signs compares magnitudes and subtracts in the
corresponding order. Both cases retain a correct sign even at cancellation. -/
def signedSumDigits (a b : Int) : Counted (Bool × Bits) :=
  let na := decide (a < 0)
  let nb := decide (b < 0)
  let x := BinaryNatural.encode a.natAbs
  let y := BinaryNatural.encode b.natAbs
  if na = nb then
    let sum := add false x y
    ⟨(na, sum.value), sum.visits + 5⟩
  else
    let selected := order x y
    match selected.value with
    | .lt =>
      let diff := subtract y x
      ⟨(nb, diff.value), selected.visits + diff.visits + 7⟩
    | _ =>
      let diff := subtract x y
      ⟨(na, diff.value), selected.visits + diff.visits + 7⟩

private theorem signedMagnitude_add_same (s : Bool) (a b : Nat) :
    signedMagnitude s (a + b) = signedMagnitude s a + signedMagnitude s b := by
  cases s <;> simp [signedMagnitude, Int.natCast_add, Int.neg_add]

private theorem signedMagnitude_add_different (s t : Bool) (a b : Nat) (opposed : s ≠ t) (ordered : b ≤ a) :
    signedMagnitude s (a - b) = signedMagnitude s a + signedMagnitude t b := by
  cases s <;> cases t
  · exact (opposed rfl).elim
  · simp only [signedMagnitude, if_true, Bool.false_eq_true, if_false, Int.ofNat_sub ordered]
    omega
  · simp only [signedMagnitude, if_true, Bool.false_eq_true, if_false, Int.ofNat_sub ordered]
    omega
  · exact (opposed rfl).elim

theorem intAdd_execution (a b : Int) :
    let run := signedSumDigits a b
    signedMagnitude run.value.1 (BinaryNatural.decode run.value.2) = (intAdd a b).value ∧
      run.visits ≤ (intAdd a b).visits := by
  let na := decide (a < 0)
  let nb := decide (b < 0)
  let x := BinaryNatural.encode a.natAbs
  let y := BinaryNatural.encode b.natAbs
  let span := a.natAbs + b.natAbs + 2
  obtain ⟨first, second⟩ := intOperands_fit a b
  have xFits : x.length ≤ span := Nat.le_trans (Nat.le_succ _) first
  have yFits : y.length ≤ span := Nat.le_trans (Nat.le_succ _) second
  obtain ⟨addWork, subWork, _, orderWork, _, _⟩ := tariff_covers x y span xFits yFits
  have reverseWork := (tariff_covers y x span yFits xFits).2.1
  have spare : 7 ≤ tariff span := by
    unfold tariff
    have nn : 0 < (span + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos _)
    omega
  unfold signedSumDigits
  dsimp only
  by_cases same : na = nb
  · have checked : decide (a < 0) = decide (b < 0) := same
    rw [if_pos checked]
    constructor
    · change signedMagnitude na (BinaryNatural.decode (add false x y).value) = a + b
      simp only [add_value, x, y, BinaryNatural.decode_encode, Bool.toNat_false, Nat.zero_add]
      rw [signedMagnitude_add_same]
      conv in signedMagnitude na b.natAbs => rw [same]
      simp only [na, nb, signedMagnitude_value]
    · change (add false x y).visits + 5 ≤ 4 * tariff span
      omega
  · have checked : decide (a < 0) ≠ decide (b < 0) := same
    rw [if_neg checked]
    have cmp := order_value x y
    simp only [x, y, BinaryNatural.decode_encode] at cmp
    cases selected : (order x y).value with
    | lt =>
      have lt : a.natAbs < b.natAbs := Nat.compare_eq_lt.mp (cmp.symm.trans selected)
      constructor
      · change signedMagnitude nb (BinaryNatural.decode (subtract y x).value) = a + b
        simp only [subtract_value, x, y, BinaryNatural.decode_encode]
        rw [signedMagnitude_add_different nb na b.natAbs a.natAbs (Ne.symm same) (Nat.le_of_lt lt)]
        change signedMagnitude (decide (b < 0)) b.natAbs + signedMagnitude (decide (a < 0)) a.natAbs = a + b
        rw [signedMagnitude_value, signedMagnitude_value, Int.add_comm]
      · change (order x y).visits + (subtract y x).visits + 7 ≤ 4 * tariff span
        omega
    | eq =>
      have exactMagnitude := Nat.compare_eq_eq.mp (cmp.symm.trans selected)
      have ordered : b.natAbs ≤ a.natAbs := exactMagnitude.symm ▸ Nat.le_refl _
      constructor
      · change signedMagnitude na (BinaryNatural.decode (subtract x y).value) = a + b
        simp only [subtract_value, x, y, BinaryNatural.decode_encode]
        rw [signedMagnitude_add_different na nb a.natAbs b.natAbs same ordered]
        simp only [na, nb, signedMagnitude_value]
      · change (order x y).visits + (subtract x y).visits + 7 ≤ 4 * tariff span
        omega
    | gt =>
      have ordered := Nat.le_of_lt (Nat.compare_eq_gt.mp (cmp.symm.trans selected))
      constructor
      · change signedMagnitude na (BinaryNatural.decode (subtract x y).value) = a + b
        simp only [subtract_value, x, y, BinaryNatural.decode_encode]
        rw [signedMagnitude_add_different na nb a.natAbs b.natAbs same ordered]
        simp only [na, nb, signedMagnitude_value]
      · change (order x y).visits + (subtract x y).visits + 7 ≤ 4 * tariff span
        omega

def signedAdd (a b : SignedRatio) : Counted SignedRatio :=
  let first := intMul a.num b.den
  let second := intMul b.num a.den
  let above := intAdd first.value second.value
  let below := natMul a.den b.den
  ⟨⟨above.value, below.value, Nat.mul_pos a.den_pos b.den_pos⟩,
    first.visits + second.visits + above.visits + below.visits + 6⟩

theorem signedAdd_value (a b : SignedRatio) : (signedAdd a b).value = a.add b := rfl

def signedNeg (a : SignedRatio) : Counted SignedRatio :=
  let above := intNeg a.num
  ⟨⟨above.value, a.den, a.den_pos⟩, above.visits + 2⟩

theorem signedNeg_value (a : SignedRatio) : (signedNeg a).value = a.neg := rfl

def signedSub (a b : SignedRatio) : Counted SignedRatio :=
  let right := signedNeg b
  let sum := signedAdd a right.value
  ⟨sum.value, right.visits + sum.visits + 2⟩

theorem signedSub_value (a b : SignedRatio) : (signedSub a b).value = a.sub b := rfl

def signedScale (coefficient : Int) (a : SignedRatio) : Counted SignedRatio :=
  let above := intMul coefficient a.num
  let below := natMul 1 a.den
  ⟨⟨above.value, below.value, Nat.mul_pos Nat.zero_lt_one a.den_pos⟩, above.visits + below.visits + 3⟩

theorem signedScale_value (coefficient : Int) (a : SignedRatio) :
    (signedScale coefficient a).value = a.scaleInt coefficient := rfl

def signedDivide (a : SignedRatio) (n : Nat) (positive : 0 < n) : Counted SignedRatio :=
  let below := natMul a.den n
  ⟨⟨a.num, below.value, Nat.mul_pos a.den_pos positive⟩, below.visits + 2⟩

theorem signedDivide_value (a : SignedRatio) (n : Nat) (positive : 0 < n) :
    (signedDivide a n positive).value = a.divideNat n positive := rfl

def signedLE (a b : SignedRatio) : Counted Bool :=
  let difference := signedSub b a
  ⟨decide (0 ≤ difference.value.num), difference.visits + 3⟩

theorem signedLE_value (a b : SignedRatio) :
    (signedLE a b).value = decide (SignedRatio.LE a b) := rfl

def probAdd (a b : QProb) : Counted QProb :=
  let first := natMul a.num b.den
  let second := natMul b.num a.den
  let above := natAdd first.value second.value
  let below := natMul a.den b.den
  ⟨⟨above.value, below.value, Nat.mul_pos a.den_pos b.den_pos⟩,
    first.visits + second.visits + above.visits + below.visits + 5⟩

def probMul (a b : QProb) : Counted QProb :=
  let above := natMul a.num b.num
  let below := natMul a.den b.den
  ⟨⟨above.value, below.value, Nat.mul_pos a.den_pos b.den_pos⟩, above.visits + below.visits + 3⟩

def probSub (a b : QProb) (_ordered : QProb.LE b a) : Counted QProb :=
  let first := natMul a.num b.den
  let second := natMul b.num a.den
  let above := natSub first.value second.value
  let below := natMul a.den b.den
  ⟨⟨above.value, below.value, Nat.mul_pos a.den_pos b.den_pos⟩,
    first.visits + second.visits + above.visits + below.visits + 5⟩

def probDiv (a b : QProb) (positive : 0 < b.num) : Counted QProb :=
  let above := natMul a.num b.den
  let below := natMul a.den b.num
  ⟨⟨above.value, below.value, Nat.mul_pos a.den_pos positive⟩, above.visits + below.visits + 3⟩

end Scalar

end Thesis.Probability.BitStream
