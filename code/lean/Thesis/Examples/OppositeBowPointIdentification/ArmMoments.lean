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

structure ArmBits (original : ProjectedHiddenDAGModel graph) where
  shift : EdgeValue original 0 → Bool
  outgoing : EdgeValue original 1 → Bool
  incoming : EdgeValue original 3 → Bool

namespace ArmBits

variable {original : ProjectedHiddenDAGModel graph} (bits : ArmBits original)

abbrev Draw (original : ProjectedHiddenDAGModel graph) := (grouped original).latent.Assignment

def shiftBit (draw : Draw original) := bits.shift (draw (0 : Fin 4))
def outgoingBit (draw : Draw original) := bits.outgoing (draw (1 : Fin 4))
def incomingBit (draw : Draw original) := bits.incoming (draw (3 : Fin 4))

def shiftProb := ((grouped original).factor (0 : Fin 4)).probVal bits.shift
def outgoingProb := ((grouped original).factor (1 : Fin 4)).probVal bits.outgoing
def incomingProb := ((grouped original).factor (3 : Fin 4)).probVal bits.incoming

def parentBit (draw : Draw original) := Bool.xor (bits.shiftBit draw) (bits.incomingBit draw)

def gateBit (gate : Bool → Bool → Bool) (draw : Draw original) :=
  gate (bits.incomingBit draw) (bits.outgoingBit draw)

def factualBit (gate : Bool → Bool → Bool) (draw : Draw original) :=
  Bool.xor (bits.parentBit draw) (bits.gateBit gate draw)

def forcedBit (gate : Bool → Bool → Bool) (draw : Draw original) :=
  gate (bits.shiftBit draw) (bits.outgoingBit draw)

private theorem from_sign {test : Event (Draw original)} {value : SignedRatio}
    (h : expect (grouped original).prior (fun draw => characterSign (test draw)) ≈ₛ value) :
    signMean (grouped original).prior test ≈ₛ value :=
  SignedRatio.equiv_trans (SignedRatio.equiv_symm (expect_sign _ _)) h

private theorem from_indicator {test : Event (Draw original)} {value : QProb}
    (h : expect (grouped original).prior (fun draw => indicator (test draw)) ≈ₛ asSigned value) :
    QProb.Equiv ((grouped original).prior.probVal test) value := by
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
    signMean (grouped original).prior bits.parentBit ≈ₛ signed bits.shiftProb *ₛ signed bits.incomingProb := by
  apply from_sign
  have calcMoment := expect_arm original (fun u => characterSign (bits.shift u)) (fun _ => 1)
    (fun r => characterSign (bits.incoming r))
  simp only [Int.one_mul] at calcMoment
  have order (draw : Draw original) : characterSign (bits.parentBit draw) =
      characterSign (bits.incomingBit draw) * characterSign (bits.shiftBit draw) := by
    rw [parentBit, characterSign_xor, Int.mul_comm]
  rw [expect_congr _ order]
  refine SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeFirst (expect_const _ 1)) ?_)
  exact SignedRatio.equiv_trans (SignedRatio.mul_comm ..)
    (SignedRatio.mul_congr (expect_sign _ _) (expect_sign _ _))

/-- The gate sign with XOR interaction averages the two gate inputs. -/
theorem xorGateMoment :
    signMean (grouped original).prior (bits.gateBit Bool.xor) ≈ₛ
      signed bits.incomingProb *ₛ signed bits.outgoingProb := by
  apply from_sign
  have calcMoment := expect_arm original (fun _ => 1) (fun v => characterSign (bits.outgoing v))
    (fun r => characterSign (bits.incoming r))
  simp only [Int.mul_one] at calcMoment
  have order (draw : Draw original) : characterSign (bits.gateBit Bool.xor draw) =
      characterSign (bits.incomingBit draw) * characterSign (bits.outgoingBit draw) :=
    characterSign_xor _ _
  rw [expect_congr _ order]
  exact SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeLast (expect_const _ 1))
    (SignedRatio.mul_congr (expect_sign _ _) (expect_sign _ _)))

/-- Under XOR interaction the incoming character occurs twice and cancels. -/
theorem xorFactualMoment :
    signMean (grouped original).prior (bits.factualBit Bool.xor) ≈ₛ
      signed bits.outgoingProb *ₛ signed bits.shiftProb := by
  apply from_sign
  have calcMoment := expect_arm original (fun u => characterSign (bits.shift u))
    (fun v => characterSign (bits.outgoing v)) (fun _ => 1)
  simp only [Int.one_mul] at calcMoment
  have cancels : ∀ a v r : Bool, characterSign ((a ^^ r) ^^ (r ^^ v)) =
      characterSign v * characterSign a := by decide
  have same (draw : Draw original) : characterSign (bits.factualBit Bool.xor draw) =
      characterSign (bits.outgoingBit draw) * characterSign (bits.shiftBit draw) := cancels _ _ _
  rw [expect_congr _ same]
  exact SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeOuter (expect_const _ 1))
    (SignedRatio.mul_congr (expect_sign _ _) (expect_sign _ _)))

theorem andGateProbability :
    QProb.Equiv ((grouped original).prior.probVal (bits.gateBit Bool.and))
      (QProb.mul bits.incomingProb bits.outgoingProb) := by
  apply from_indicator
  have calcMoment := expect_arm original (fun _ => 1) (fun v => indicator (bits.outgoing v))
    (fun r => indicator (bits.incoming r))
  simp only [Int.mul_one] at calcMoment
  have mulInd (r v : Bool) : indicator (r && v) = indicator r * indicator v := by
    cases r <;> cases v <;> rfl
  have same (draw : Draw original) : indicator (bits.gateBit Bool.and draw) =
      indicator (bits.incomingBit draw) * indicator (bits.outgoingBit draw) := mulInd _ _
  rw [expect_congr _ same]
  exact SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeLast (expect_const _ 1))
    (SignedRatio.mul_congr (expect_indicator _ _) (expect_indicator _ _)))

theorem andForcedProbability :
    QProb.Equiv ((grouped original).prior.probVal (bits.forcedBit Bool.and))
      (QProb.mul bits.shiftProb bits.outgoingProb) := by
  apply from_indicator
  have calcMoment := expect_arm original (fun x => indicator (bits.shift x))
    (fun v => indicator (bits.outgoing v)) (fun _ => 1)
  simp only [Int.one_mul] at calcMoment
  have mulInd (a v : Bool) : indicator (a && v) = indicator v * indicator a := by
    cases a <;> cases v <;> rfl
  have same (draw : Draw original) : indicator (bits.forcedBit Bool.and draw) =
      indicator (bits.outgoingBit draw) * indicator (bits.shiftBit draw) := mulInd _ _
  rw [expect_congr _ same]
  refine SignedRatio.equiv_trans calcMoment (SignedRatio.equiv_trans (removeOuter (expect_const _ 1)) ?_)
  exact SignedRatio.equiv_trans (SignedRatio.mul_comm ..)
    (SignedRatio.mul_congr (expect_indicator _ _) (expect_indicator _ _))

/-- On the true corner the incoming bit is true, so the sign of the
factual A there is the negative of its private sign. Flipping A on that
corner consequently contributes twice the private sign times its mass. -/
theorem andFactualMoment :
    signMean (grouped original).prior (bits.factualBit Bool.and) ≈ₛ
      (signed bits.shiftProb *ₛ signed bits.incomingProb) +ₛ
        (twice *ₛ signed bits.shiftProb) *ₛ asSigned (QProb.mul bits.incomingProb bits.outgoingProb) := by
  apply from_sign
  let prior := (grouped original).prior
  let localA := fun draw => characterSign (bits.parentBit draw)
  let corner := fun draw => indicator (bits.incomingBit draw) *
    (indicator (bits.outgoingBit draw) * characterSign (bits.shiftBit draw))
  have split : ∀ a v r : Bool, characterSign ((a ^^ r) ^^ (r && v)) =
      characterSign (a ^^ r) + 2 * (indicator r * (indicator v * characterSign a)) := by decide
  have same (draw : Draw original) : characterSign (bits.factualBit Bool.and draw) =
      localA draw + 2 * corner draw := split _ _ _
  rw [expect_congr _ same]
  have first := SignedRatio.equiv_trans (expect_sign prior bits.parentBit) bits.parentMoment
  have second := expect_arm original (fun u => characterSign (bits.shift u))
    (fun v => indicator (bits.outgoing v)) (fun r => indicator (bits.incoming r))
  have reordered := SignedRatio.equiv_trans second (SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.mul_assoc ..)) (SignedRatio.mul_comm ..))
  have separated := SignedRatio.mul_congr (expect_sign ((grouped original).factor (0 : Fin 4)) bits.shift)
    (SignedRatio.mul_congr (expect_indicator ((grouped original).factor (3 : Fin 4)) bits.incoming)
      (expect_indicator ((grouped original).factor (1 : Fin 4)) bits.outgoing))
  have scaled := SignedRatio.equiv_trans (expect_scale prior 2 corner)
    (SignedRatio.mul_congr (SignedRatio.equiv_refl twice) (SignedRatio.equiv_trans reordered separated))
  exact SignedRatio.equiv_trans (expect_add prior localA _)
    (SignedRatio.add_congr first
      (SignedRatio.equiv_trans scaled (SignedRatio.equiv_symm (SignedRatio.mul_assoc ..))))

end ArmBits
end Thesis.Causality.Examples.OppositeBowPointIdentification
