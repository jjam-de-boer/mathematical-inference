import Thesis.Probability.Distros.SharedSeedFixedRatePrepare
import Thesis.Probability.Distros.SharedSeedFixedRateRoundCost

/-!
# Cost of the actual rounding and comparison fields

These bounds begin at the encoded formula results and end at the
serialized fields stored by the caller. Every field read is charged
according to its actual length, and the magnitude bounds control
arithmetic on the decoded small fields. A malformed internal field
takes the charged validation path.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

/-- Uniform cap shared by the logarithm numerator fields, multiplier
fields and the dyadic denominator. -/
def cutInputCap (U : Nat) : Nat := 2*U+3

/-- Cost of decoding the small fields, building the dyadic scale,
performing both rational log searches and storing the rounded cut. -/
def readCutBound (U L : Nat) : Nat :=
  let B := cutInputCap U
  4*(1+L*(2*tariff (U+3)+3))+(7*U+6)+tariff (U+2)+1+(U+1)*(tariff (B+3)+2)+
    tariff (2*U+B+1)+7+roundAtBound B+12*cutStorageBound B+8

set_option maxHeartbeats 850000 in
theorem readCut_bounds (fields : CutFields) (U L : Nat)
    (aSize : fields.argumentNum.length ≤ L) (pSize : fields.coefficientNum.length ≤ L)
    (qSize : fields.coefficientDen.length ≤ L) (sSize : fields.stepScale.length ≤ L)
    (aCap : BinaryNatural.decode fields.argumentNum ≤ U)
    (pCap : BinaryNatural.decode fields.coefficientNum ≤ U)
    (qCap : BinaryNatural.decode fields.coefficientDen ≤ U)
    (sCap : BinaryNatural.decode fields.stepScale ≤ U) :
    (readCut fields).visits ≤ readCutBound U L ∧
    ∀ cut, (readCut fields).value = some cut →
      cut.pos.length ≤ cutStorageBound (cutInputCap U) ∧
      cut.neg.length ≤ cutStorageBound (cutInputCap U) ∧
      cut.den.length ≤ cutStorageBound (cutInputCap U) := by
  let a := decodeSmall fields.argumentNum
  let p := decodeSmall fields.coefficientNum
  let q := decodeSmall fields.coefficientDen
  let s := decodeSmall fields.stepScale
  let lg := binaryLog2 s.value
  let d := lg.value+1
  let D := powerTwo d
  let B := cutInputCap U
  have pay (word : Bits) (size : word.length ≤ L) (bounded : BinaryNatural.decode word ≤ U) :
      (decodeSmall word).visits ≤ 1+L*(2*tariff (U+3)+3) :=
    Nat.le_trans (decodeSmall_visits word U bounded)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ size) 1)
  have payA : a.visits ≤ _ := pay _ aSize aCap
  have payP : p.visits ≤ _ := pay _ pSize pCap
  have payQ : q.visits ≤ _ := pay _ qSize qCap
  have payS : s.visits ≤ _ := pay _ sSize sCap
  have hv : s.value ≤ U := by simpa only [s,decodeSmall_value] using sCap
  have hl : lg.value ≤ U := by
    change (binaryLog2 s.value).value ≤ _
    rw [binaryLog2_value]
    exact Nat.le_trans (Nat.log2_le_self _) hv
  have depth : d ≤ U+1 := Nat.add_le_add_right hl 1
  have Dcap : D.value ≤ B := by
    change (powerTwo ((binaryLog2 s.value).value+1)).value ≤ B
    rw [powerTwo_value,binaryLog2_value,Nat.pow_succ]
    unfold B cutInputCap
    by_cases zero : s.value = 0
    · rw [zero]
      change 2 ≤ 2*U+3
      omega
    · have lo := Nat.log2_self_le zero
      omega
  have payLog : lg.visits ≤ 7*U+6 := Nat.le_trans (binaryLog2_visits _) (by omega)
  have payDepth := Formula.tariff_mono (show lg.value+1+1 ≤ U+2 by omega)
  have pow := powerTwo_visits d
  have larger := Formula.tariff_mono (show 2^d+3 ≤ B+3 by
    rw [show D.value = 2^d from powerTwo_value d] at Dcap
    exact Nat.add_le_add_right Dcap 3)
  have payD : D.visits ≤ 1+(U+1)*(tariff (B+3)+2) :=
    Nat.le_trans pow (Nat.add_le_add_left (Nat.mul_le_mul depth (Nat.add_le_add_right larger 2)) 1)
  have va : a.value ≤ U := by simpa only [a,decodeSmall_value] using aCap
  have vp : p.value ≤ U := by simpa only [p,decodeSmall_value] using pCap
  have vq : q.value ≤ U := by simpa only [q,decodeSmall_value] using qCap
  have check := Formula.tariff_mono (show a.value+q.value+D.value+1 ≤ 2*U+B+1 by omega)
  let prefixCost := a.visits+p.visits+q.visits+s.visits+lg.visits+tariff (lg.value+1+1)+D.visits+
    tariff (a.value+q.value+D.value+1)+7
  have payPrefix : prefixCost ≤
      4*(1+L*(2*tariff (U+3)+3))+(7*U+6)+tariff (U+2)+1+(U+1)*(tariff (B+3)+2)+
        tariff (2*U+B+1)+7 := by
    unfold prefixCost
    omega
  simp only [readCut]
  change (let result := if valid : 0 < a.value ∧ 0 < q.value ∧ 0 < D.value then
    let rounded := roundAt ⟨a.value,2,valid.1,by decide⟩ ⟨p.value,q.value,valid.2.1⟩ D.value valid.2.2
    let stored := encodeCut rounded.value
    (⟨some stored.value,prefixCost+rounded.visits+stored.visits+3⟩ : Counted (Option ReplyWords))
    else ⟨none,prefixCost+2⟩
    result.visits ≤ readCutBound U L ∧ ∀ cut, result.value = some cut →
      cut.pos.length ≤ cutStorageBound B ∧ cut.neg.length ≤ cutStorageBound B ∧
      cut.den.length ≤ cutStorageBound B)
  split
  · rename_i valid
    let rounded := roundAt ⟨a.value,2,valid.1,by decide⟩ ⟨p.value,q.value,valid.2.1⟩ D.value valid.2.2
    have B0 : 3 ≤ B := by unfold B cutInputCap; omega
    have UB : U ≤ B := by unfold B cutInputCap; omega
    obtain ⟨payR, num, den⟩ := roundAt_bounds
      ⟨a.value,2,valid.1,by decide⟩ ⟨p.value,q.value,valid.2.1⟩ D.value B valid.2.2 B0
      (Nat.le_trans va UB) (show 2 ≤ B by omega) (Nat.le_trans vp UB) (Nat.le_trans vq UB) Dcap
    change rounded.visits ≤ roundAtBound B at payR
    obtain ⟨write,pp,pq,pd⟩ := encodeCut_bounds rounded.value (cutStorageBound B) num den
    constructor
    · change prefixCost+rounded.visits+(encodeCut rounded.value).visits+3 ≤ _
      unfold readCutBound
      change _ ≤ 4*(1+L*(2*tariff (U+3)+3))+(7*U+6)+tariff (U+2)+1+(U+1)*(tariff (B+3)+2)+
        tariff (2*U+B+1)+7+roundAtBound B+12*cutStorageBound B+8
      omega
    · intro cut found
      have same : (encodeCut rounded.value).value = cut := Option.some.inj found
      rw [← same]
      exact ⟨pp,pq,pd⟩
  · constructor
    · unfold readCutBound
      change prefixCost+2 ≤ 4*(1+L*(2*tariff (U+3)+3))+(7*U+6)+tariff (U+2)+1+(U+1)*(tariff (B+3)+2)+
        tariff (2*U+B+1)+7+roundAtBound B+12*cutStorageBound B+8
      omega
    · intro cut found
      cases found

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
