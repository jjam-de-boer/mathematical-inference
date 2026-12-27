import Thesis.Probability.Distros.SharedSeedFixedRatePrepare

/-!
# Bit cost of preparing the stored threshold

The logarithm stage receives bounded-width binary fields. The precision
is taken from a measured trim and length, and is bounded by the scale
word's width. This keeps the clock in bit lengths even when a formula
encodes large integers. There is no charge proportional to the magnitude
of the computed rational estimate. Its binary fields pass directly to
the reply comparison.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

def readCutBound (L : Nat) : Nat := roundCutWork L+15*L+25

theorem readCut_bounds (fields : CutFields) (L : Nat)
    (aSize : fields.argumentNum.length ≤ L) (pSize : fields.coefficientNum.length ≤ L)
    (qSize : fields.coefficientDen.length ≤ L) (sSize : fields.stepScale.length ≤ L) :
    (readCut fields).visits ≤ readCutBound L ∧
    ∀ cut, (readCut fields).value = some cut →
      cut.pos.length ≤ roundCutWidth L ∧ cut.neg.length ≤ roundCutWidth L ∧ cut.den.length ≤ roundCutWidth L := by
  let precision := activeWidth fields.stepScale
  let weight : LogFraction := ⟨fields.coefficientNum,fields.coefficientDen⟩
  let rounded := roundCutWords fields.argumentNum weight precision.value
  have p := Nat.le_trans (activeWidth_value_le fields.stepScale) sSize
  have widthCharge := activeWidth_visits fields.stepScale
  change precision.visits ≤ _ at widthCharge
  obtain ⟨cost,pos,neg,den⟩ := roundCutWords_bounds fields.argumentNum weight precision.value L
    aSize ⟨pSize,qSize⟩ p
  change rounded.visits ≤ roundCutWork L at cost
  have checkArg := order_visits fields.argumentNum [false,true]
  have checkDen := order_visits fields.coefficientDen []
  simp only [List.length_cons,List.length_nil] at checkArg checkDen
  simp only [readCut]
  split
  · refine ⟨?_,?_⟩
    · change (order fields.argumentNum [false,true]).visits+(order fields.coefficientDen []).visits+4+2 ≤ readCutBound L
      unfold readCutBound
      omega
    · intro cut found
      cases found
  · refine ⟨?_,?_⟩
    · change (order fields.argumentNum [false,true]).visits+(order fields.coefficientDen []).visits+4+
        (precision.visits+rounded.visits+2)+3 ≤ readCutBound L
      unfold readCutBound
      omega
    · intro cut found
      have same := Option.some.inj found
      rw [← same]
      exact ⟨pos,neg,den⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
