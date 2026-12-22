import Thesis.Probability.Distros.SharedSeedFixedRateWordFinish
import Thesis.Probability.CountedFractions
import Thesis.Probability.FrontierWordArithmetic

/-!
# Moving validated fields to and from structural loop counts

The input threshold is read as a word. We compare it with the encoded
dimension before it can become a structural loop count. Internal
formula outputs also have a proved small magnitude. For those fields
the counted numeric read scans every bit and charges the arithmetic
that reconstructs the value. The oracle's reply stays in binary and
never takes this path. Its rational fields can have arbitrary magnitude.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

/-- Counted reconstruction of a small natural from its binary digits. -/
def decodeSmall : Bits → Counted Nat
  | [] => ⟨0,1⟩
  | digit::rest =>
    let high := decodeSmall rest
    let shift := Scalar.natMul 2 high.value
    let full := Scalar.natAdd digit.toNat shift.value
    ⟨full.value,high.visits+shift.visits+full.visits+3⟩

@[simp] theorem decodeSmall_value (bits : Bits) : (decodeSmall bits).value = BinaryNatural.decode bits := by
  induction bits with
  | nil => rfl
  | cons d t ih => simp only [decodeSmall,Scalar.natMul,Scalar.natAdd,ih,BinaryNatural.decode]

set_option maxHeartbeats 650000 in
/-- Every reconstructed prefix is bounded by the value of the full
field. The width clock applies to high zero padding as well. -/
theorem decodeSmall_visits (bits : Bits) (U : Nat) (cap : BinaryNatural.decode bits ≤ U) :
    (decodeSmall bits).visits ≤ 1+bits.length*(2*tariff (U+3)+3) := by
  induction bits with
  | nil => simp [decodeSmall]
  | cons d t ih =>
    let X := BinaryNatural.decode t
    change d.toNat+2*X ≤ U at cap
    have smaller : X ≤ U := by omega
    have prior := ih smaller
    have first := Formula.tariff_mono (show 2+X+1 ≤ U+3 by omega)
    have second := Formula.tariff_mono (show d.toNat+2*X+1 ≤ U+3 by omega)
    change (decodeSmall t).visits+tariff (2+(decodeSmall t).value+1)+
      tariff (d.toNat+2*(decodeSmall t).value+1)+3 ≤ _
    simp only [decodeSmall_value,List.length_cons,Nat.add_mul,Nat.one_mul]
    change (decodeSmall t).visits+tariff (2+X+1)+tariff (d.toNat+2*X+1)+3 ≤ _
    omega

/-- A signed threshold is stored in the same three binary fields the
reply comparison already supports. The inactive part is the empty
zero word. -/
def encodeCut (q : SignedRatio) : Counted ReplyWords :=
  let den := BinaryNatural.encodeCounted q.den
  match q.num with
  | .ofNat a =>
    let pos := BinaryNatural.encodeCounted a
    ⟨⟨pos.value,[],den.value⟩,pos.visits+den.visits+3⟩
  | .negSucc a =>
    let neg := BinaryNatural.encodeCounted (a+1)
    ⟨⟨[],neg.value,den.value⟩,neg.visits+den.visits+3⟩

theorem encodeCut_den (q : SignedRatio) :
    BinaryNatural.decode (encodeCut q).value.den = q.den := by
  unfold encodeCut
  split <;> simp only [BinaryNatural.encodeCounted_value,BinaryNatural.decode_encode]

theorem encodeCut_value (q : SignedRatio) :
    (encodeCut q).value.ratio (encodeCut_den q ▸ q.den_pos) = q := by
  cases q with
  | mk num den pos =>
    cases num <;>
      simp only [encodeCut,ReplyWords.ratio,BinaryNatural.encodeCounted_value,BinaryNatural.decode_encode,
        BinaryNatural.decode,Int.natCast_zero,Int.sub_zero,Int.zero_sub] <;> rfl

theorem encodeCut_bounds (q : SignedRatio) (U : Nat) (top : q.num.natAbs ≤ U) (bottom : q.den ≤ U) :
    (encodeCut q).visits ≤ 12*U+5 ∧
    (encodeCut q).value.pos.length ≤ U ∧ (encodeCut q).value.neg.length ≤ U ∧
    (encodeCut q).value.den.length ≤ U := by
  have oneSide (t : Nat) (bounded : t ≤ U) : (BinaryNatural.encode t).length ≤ U :=
    Nat.le_trans (BinaryNatural.encode_length_le t) bounded
  have cost (t : Nat) (bounded : t ≤ U) :
      6*(BinaryNatural.encode t).length+1+(6*(BinaryNatural.encode q.den).length+1)+3 ≤ 12*U+5 := by
    have tops := oneSide t bounded
    have low := oneSide q.den bottom
    omega
  unfold encodeCut
  split
  · rename_i a ha
    rw [ha] at top
    have small : a ≤ U := top
    simp only [BinaryNatural.encodeCounted_visits,BinaryNatural.encodeCounted_value,List.length_nil]
    exact ⟨cost a small,oneSide a small,Nat.zero_le _,oneSide q.den bottom⟩
  · rename_i a ha
    have small : a+1 ≤ U := by simpa only [ha,Int.natAbs_negSucc] using top
    simp only [BinaryNatural.encodeCounted_visits,BinaryNatural.encodeCounted_value,List.length_nil]
    exact ⟨cost (a+1) small,Nat.zero_le _,oneSide (a+1) small,oneSide q.den bottom⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
