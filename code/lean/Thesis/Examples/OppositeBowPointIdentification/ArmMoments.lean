import Thesis.Examples.OppositeBowPointIdentification.Moments

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability FiniteProbRecord

/-!
# Moments for the binary response tables

For the interaction cases there are three independent bits: the private
shift of A and the two inputs to the common gate. The XOR case uses the
three pairwise products of their sign means. A sole true corner instead
uses the probability of both inputs being true and the signed mass of A
on that corner. The complement is handled by negating the relevant signs.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:65 " +ₛ " => SignedRatio.add
local infixl:70 " *ₛ " => SignedRatio.mul

structure ArmBits (Value : Fin 4 → Type) where
  shift : Value 0 → Bool
  outgoing : Value 1 → Bool
  incoming : Value 3 → Bool

namespace ArmBits

variable {Value : Fin 4 → Type} (bits : ArmBits Value)
variable (factor : (i : Fin 4) → FiniteProbRecord (Value i))

abbrev Draw (Value : Fin 4 → Type) := FiniteProduct.Assignment 4 Value

def shiftBit (draw : Draw Value) := bits.shift (draw (0 : Fin 4))
def outgoingBit (draw : Draw Value) := bits.outgoing (draw (1 : Fin 4))
def incomingBit (draw : Draw Value) := bits.incoming (draw (3 : Fin 4))

def shiftProb := (factor 0).probVal bits.shift
def outgoingProb := (factor 1).probVal bits.outgoing
def incomingProb := (factor 3).probVal bits.incoming

def parentBit (draw : Draw Value) := Bool.xor (bits.shiftBit draw) (bits.incomingBit draw)

def gateBit (gate : Bool → Bool → Bool) (draw : Draw Value) :=
  gate (bits.incomingBit draw) (bits.outgoingBit draw)

def factualBit (gate : Bool → Bool → Bool) (draw : Draw Value) :=
  Bool.xor (bits.parentBit draw) (bits.gateBit gate draw)

def forcedBit (gate : Bool → Bool → Bool) (draw : Draw Value) :=
  gate (bits.shiftBit draw) (bits.outgoingBit draw)

private theorem from_sign {test : Event (Draw Value)} {value : SignedRatio}
    (h : expect (FiniteProduct.record 4 Value factor) (fun draw => characterSign (test draw)) ≈ₛ value) :
    signMean (FiniteProduct.record 4 Value factor) test ≈ₛ value :=
  SignedRatio.equiv_trans (SignedRatio.equiv_symm (expect_sign _ _)) h

private theorem from_indicator {test : Event (Draw Value)} {value : QProb}
    (h : expect (FiniteProduct.record 4 Value factor) (fun draw => indicator (test draw)) ≈ₛ asSigned value) :
    QProb.Equiv ((FiniteProduct.record 4 Value factor).probVal test) value := by
  have same := SignedRatio.equiv_trans (SignedRatio.equiv_symm (expect_indicator _ _)) h
  simp only [SignedRatio.Equiv, asSigned] at same
  exact_mod_cast same

private theorem removeFirst {x y one : SignedRatio} (same : one ≈ₛ SignedRatio.one) :
    x *ₛ (one *ₛ y) ≈ₛ x *ₛ y :=
  SignedRatio.mul_congr (SignedRatio.equiv_refl x)
    (SignedRatio.equiv_trans (SignedRatio.mul_congr same (SignedRatio.equiv_refl y))
      (SignedRatio.one_mul _))

private theorem removeLast {x y one : SignedRatio} (same : one ≈ₛ SignedRatio.one) :
    x *ₛ (y *ₛ one) ≈ₛ x *ₛ y :=
  SignedRatio.mul_congr (SignedRatio.equiv_refl x)
    (SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl y) same)
      (SignedRatio.mul_one _))

private theorem removeOuter {x one : SignedRatio} (same : one ≈ₛ SignedRatio.one) :
    one *ₛ x ≈ₛ x :=
  SignedRatio.equiv_trans (SignedRatio.mul_congr same (SignedRatio.equiv_refl x)) (SignedRatio.one_mul _)

/-- The factual parent is the XOR of its private bit and incoming bit. -/
theorem parentMoment :
    signMean (FiniteProduct.record 4 Value factor) bits.parentBit ≈ₛ signed (bits.shiftProb factor) *ₛ signed (bits.incomingProb factor) := by
  apply from_sign
  have calcMoment := expect_arm factor (fun u => characterSign (bits.shift u)) (fun _ => 1)
    (fun r => characterSign (bits.incoming r))
  simp only [Int.one_mul] at calcMoment
  have order (draw : Draw Value) : characterSign (bits.parentBit draw) =
      characterSign (bits.incomingBit draw) * characterSign (bits.shiftBit draw) := by
    rw [parentBit, characterSign_xor, Int.mul_comm]
  rw [expect_congr _ order]
  refine SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeFirst (expect_const _ 1)) ?_)
  exact SignedRatio.equiv_trans (SignedRatio.mul_comm ..)
    (SignedRatio.mul_congr (expect_sign _ _) (expect_sign _ _))

/-- The gate sign with XOR interaction averages the two gate inputs. -/
theorem xorGateMoment :
    signMean (FiniteProduct.record 4 Value factor) (bits.gateBit Bool.xor) ≈ₛ
      signed (bits.incomingProb factor) *ₛ signed (bits.outgoingProb factor) := by
  apply from_sign
  have calcMoment := expect_arm factor (fun _ => 1) (fun v => characterSign (bits.outgoing v))
    (fun r => characterSign (bits.incoming r))
  simp only [Int.mul_one] at calcMoment
  have order (draw : Draw Value) : characterSign (bits.gateBit Bool.xor draw) =
      characterSign (bits.incomingBit draw) * characterSign (bits.outgoingBit draw) :=
    characterSign_xor _ _
  rw [expect_congr _ order]
  exact SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeLast (expect_const _ 1))
    (SignedRatio.mul_congr (expect_sign _ _) (expect_sign _ _)))

/-- Under XOR interaction the incoming character occurs twice and cancels. -/
theorem xorFactualMoment :
    signMean (FiniteProduct.record 4 Value factor) (bits.factualBit Bool.xor) ≈ₛ
      signed (bits.outgoingProb factor) *ₛ signed (bits.shiftProb factor) := by
  apply from_sign
  have calcMoment := expect_arm factor (fun u => characterSign (bits.shift u))
    (fun v => characterSign (bits.outgoing v)) (fun _ => 1)
  simp only [Int.one_mul] at calcMoment
  have cancels : ∀ a v r : Bool, characterSign ((a ^^ r) ^^ (r ^^ v)) =
      characterSign v * characterSign a := by decide
  have same (draw : Draw Value) : characterSign (bits.factualBit Bool.xor draw) =
      characterSign (bits.outgoingBit draw) * characterSign (bits.shiftBit draw) := cancels _ _ _
  rw [expect_congr _ same]
  exact SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeOuter (expect_const _ 1))
    (SignedRatio.mul_congr (expect_sign _ _) (expect_sign _ _)))

theorem andGateProbability :
    QProb.Equiv ((FiniteProduct.record 4 Value factor).probVal (bits.gateBit Bool.and))
      (QProb.mul (bits.incomingProb factor) (bits.outgoingProb factor)) := by
  apply from_indicator
  have calcMoment := expect_arm factor (fun _ => 1) (fun v => indicator (bits.outgoing v))
    (fun r => indicator (bits.incoming r))
  simp only [Int.mul_one] at calcMoment
  have mulInd (r v : Bool) : indicator (r && v) = indicator r * indicator v := by
    cases r <;> cases v <;> rfl
  have same (draw : Draw Value) : indicator (bits.gateBit Bool.and draw) =
      indicator (bits.incomingBit draw) * indicator (bits.outgoingBit draw) := mulInd _ _
  rw [expect_congr _ same]
  exact SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeLast (expect_const _ 1))
    (SignedRatio.mul_congr (expect_indicator _ _) (expect_indicator _ _)))

theorem andForcedProbability :
    QProb.Equiv ((FiniteProduct.record 4 Value factor).probVal (bits.forcedBit Bool.and))
      (QProb.mul (bits.shiftProb factor) (bits.outgoingProb factor)) := by
  apply from_indicator
  have calcMoment := expect_arm factor (fun x => indicator (bits.shift x))
    (fun v => indicator (bits.outgoing v)) (fun _ => 1)
  simp only [Int.one_mul] at calcMoment
  have mulInd (a v : Bool) : indicator (a && v) = indicator v * indicator a := by
    cases a <;> cases v <;> rfl
  have same (draw : Draw Value) : indicator (bits.forcedBit Bool.and draw) =
      indicator (bits.outgoingBit draw) * indicator (bits.shiftBit draw) := mulInd _ _
  rw [expect_congr _ same]
  refine SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeOuter (expect_const _ 1)) ?_)
  exact SignedRatio.equiv_trans (SignedRatio.mul_comm ..)
    (SignedRatio.mul_congr (expect_indicator _ _) (expect_indicator _ _))

/-- On the true corner the incoming bit is true, so the sign of the
factual A there is the negative of its private sign. Flipping A on that
corner consequently contributes twice the private sign times its mass. -/
theorem andFactualMoment :
    signMean (FiniteProduct.record 4 Value factor) (bits.factualBit Bool.and) ≈ₛ
      (signed (bits.shiftProb factor) *ₛ signed (bits.incomingProb factor)) +ₛ
        (twice *ₛ signed (bits.shiftProb factor)) *ₛ asSigned (QProb.mul (bits.incomingProb factor) (bits.outgoingProb factor)) := by
  apply from_sign
  let prior := FiniteProduct.record 4 Value factor
  let localA := fun draw => characterSign (bits.parentBit draw)
  let corner := fun draw => indicator (bits.incomingBit draw) *
    (indicator (bits.outgoingBit draw) * characterSign (bits.shiftBit draw))
  have split : ∀ a v r : Bool, characterSign ((a ^^ r) ^^ (r && v)) =
      characterSign (a ^^ r) + 2 * (indicator r * (indicator v * characterSign a)) := by decide
  have same (draw : Draw Value) : characterSign (bits.factualBit Bool.and draw) =
      localA draw + 2 * corner draw := split _ _ _
  rw [expect_congr _ same]
  have first := SignedRatio.equiv_trans (expect_sign prior bits.parentBit) (bits.parentMoment factor)
  have second := expect_arm factor (fun u => characterSign (bits.shift u))
    (fun v => indicator (bits.outgoing v)) (fun r => indicator (bits.incoming r))
  have reordered := SignedRatio.equiv_trans second (SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.mul_assoc ..)) (SignedRatio.mul_comm ..))
  have separated := SignedRatio.mul_congr (expect_sign (factor 0) bits.shift)
    (SignedRatio.mul_congr (expect_indicator (factor 3) bits.incoming)
      (expect_indicator (factor 1) bits.outgoing))
  have scaled := SignedRatio.equiv_trans (expect_scale prior 2 corner)
    (SignedRatio.mul_congr (SignedRatio.equiv_refl twice) (SignedRatio.equiv_trans reordered separated))
  exact SignedRatio.equiv_trans (expect_add prior localA _)
    (SignedRatio.add_congr first
      (SignedRatio.equiv_trans scaled (SignedRatio.equiv_symm (SignedRatio.mul_assoc ..))))

end ArmBits
end Thesis.Causality.Examples.OppositeBowPointIdentification
