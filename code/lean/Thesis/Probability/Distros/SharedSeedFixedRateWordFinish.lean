import Thesis.Probability.Distros.SharedSeedFrontierBitReduction
import Thesis.Probability.Distros.SharedSeedFixedRateDecision

/-!
# Finishing the fixed-budget query on its binary reply

The saved threshold and the oracle's reply both have one unsigned
positive field, one unsigned negative field and a positive denominator.
Cross multiplication places both expressions on the same denominator.
The binary arithmetic uses accumulator loops for the wider stored cuts.
Moving the negative products to the opposing sides allows a single
unsigned word comparison, regardless of either input's sign.

The complete codec rejects malformed and trailing data. The measured
denominator check rejects the zero field, including padded encodings.
The bound uses the whole serialized reply length and the widths of the
already constructed threshold fields. The final Boolean is written to
the output stream as one bit.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord FrontierPrecision.WordQuery

/-- Compare two signed binary ratios without reducing their fields. -/
def compareRatioWords (cut answer : ReplyWords) : Counted Bool :=
  let p := multiplyStack cut.pos answer.den
  let q := multiplyStack answer.neg cut.den
  let r := multiplyStack answer.pos cut.den
  let s := multiplyStack cut.neg answer.den
  let left := addStack false p.value q.value
  let right := addStack false r.value s.value
  let order := BinaryWord.orderStack left.value right.value
  ⟨order.value != .gt,p.visits+q.visits+r.visits+s.visits+left.visits+right.visits+order.visits+6⟩

theorem compareRatioWords_value (cut answer : ReplyWords)
    (cp : 0 < BinaryNatural.decode cut.den) (ap : 0 < BinaryNatural.decode answer.den) :
    (compareRatioWords cut answer).value = decodeFixedDecision (cut.ratio cp) (answer.ratio ap) := by
  apply Bool.eq_iff_iff.mpr
  simp only [compareRatioWords,orderStack_value,addStack_value,multiplyStack_value,Bool.toNat_false,Nat.zero_add,
    decodeFixedDecision,decide_eq_true_eq,bne_iff_ne,ne_eq,Nat.compare_eq_gt]
  rw [SignedRatio.le_iff_cross]
  simp only [ReplyWords.ratio,Int.sub_mul]
  rw [Nat.not_lt,← Int.ofNat_le]
  simp only [Int.natCast_add,Int.natCast_mul]
  constructor <;> intro bound <;> omega

/-- Cross products have at most three operand widths, and their sum
requires at most one more bit. All the intermediate word operations are
covered by that one conservative width. -/
theorem compareRatioWords_visits (cut answer : ReplyWords) (L : Nat)
    (cpos : cut.pos.length ≤ L) (cneg : cut.neg.length ≤ L) (cden : cut.den.length ≤ L)
    (apos : answer.pos.length ≤ L) (aneg : answer.neg.length ≤ L) (aden : answer.den.length ≤ L) :
    (compareRatioWords cut answer).visits ≤ 7*tariff (3*L+1)+6 := by
  let p := multiplyStack cut.pos answer.den
  let q := multiplyStack answer.neg cut.den
  let r := multiplyStack answer.pos cut.den
  let s := multiplyStack cut.neg answer.den
  let A := addStack false p.value q.value
  let B := addStack false r.value s.value
  let W := 3*L+1
  have fit (x y : Bits) (hx : x.length ≤ L) (hy : y.length ≤ L) :
      (multiplyStack x y).value.length ≤ 3*L := by
    have result := multiplyStack_length x y
    omega
  have pfit : p.value.length ≤ 3*L := fit _ _ cpos aden
  have qfit : q.value.length ≤ 3*L := fit _ _ aneg cden
  have rfit : r.value.length ≤ 3*L := fit _ _ apos cden
  have sfit : s.value.length ≤ 3*L := fit _ _ cneg aden
  have pCost := (stack_tariff_covers cut.pos answer.den W (by unfold W; omega) (by unfold W; omega)).2.1
  have qCost := (stack_tariff_covers answer.neg cut.den W (by unfold W; omega) (by unfold W; omega)).2.1
  have rCost := (stack_tariff_covers answer.pos cut.den W (by unfold W; omega) (by unfold W; omega)).2.1
  have sCost := (stack_tariff_covers cut.neg answer.den W (by unfold W; omega) (by unfold W; omega)).2.1
  have aCost := (stack_tariff_covers p.value q.value W (by unfold W; omega) (by unfold W; omega)).1
  have bCost := (stack_tariff_covers r.value s.value W (by unfold W; omega) (by unfold W; omega)).1
  have af : A.value.length ≤ W := by
    change (addStack false p.value q.value).value.length ≤ W
    rw [addStack_length]
    unfold W
    omega
  have bf : B.value.length ≤ W := by
    change (addStack false r.value s.value).value.length ≤ W
    rw [addStack_length]
    unfold W
    omega
  have decision := (stack_tariff_covers A.value B.value W af bf).2.2
  change p.visits+q.visits+r.visits+s.visits+A.visits+B.visits+(orderStack A.value B.value).visits+6 ≤ 7*tariff W+6
  change p.visits ≤ tariff W at pCost
  change q.visits ≤ tariff W at qCost
  change r.visits ≤ tariff W at rCost
  change s.visits ≤ tariff W at sCost
  change A.visits ≤ tariff W at aCost
  change B.visits ≤ tariff W at bCost
  omega

/-- Read one serialized reply and write one serialized decision. -/
def finishFixed (cut : ReplyWords) (stream : Bits) : Counted (Option Bits) :=
  let run := replyCodec.read stream
  match run.complete with
  | none => ⟨none,run.visits+2⟩
  | some (p,q,d) =>
    let positive := orderStack d []
    if positive.value == .gt then
      let compare := compareRatioWords cut ⟨p,q,d⟩
      let out := Writer.single compare.value
      ⟨some out.value,run.visits+positive.visits+compare.visits+out.visits+5⟩
    else ⟨none,run.visits+positive.visits+5⟩

theorem finishFixed_value (cut answer : ReplyWords)
    (cp : 0 < BinaryNatural.decode cut.den) (ap : 0 < BinaryNatural.decode answer.den) :
    (finishFixed cut (replyCodec.encode (answer.pos,answer.neg,answer.den))).value =
      some [decodeFixedDecision (cut.ratio cp) (answer.ratio ap)] := by
  have parsed := (replyCodec.decode_iff _ (answer.pos,answer.neg,answer.den)).mpr rfl
  change (replyCodec.read _).complete = _ at parsed
  have nonzero : (orderStack answer.den []).value = .gt := by
    rw [orderStack_value]
    exact Nat.compare_eq_gt.mpr ap
  simp only [finishFixed,parsed,nonzero,BEq.rfl,if_true,Writer.single,
    compareRatioWords_value cut answer cp ap]

/-- Malformed or trailing input never emits a decision. -/
theorem finishFixed_malformed (cut : ReplyWords) (stream : Bits) (bad : replyCodec.decode stream = none) :
    (finishFixed cut stream).value = none := by
  change (replyCodec.read stream).complete = none at bad
  simp only [finishFixed,bad]

/-- Every presentation of a zero denominator is rejected after parsing. -/
theorem finishFixed_zero_den (cut : ReplyWords) (stream : Bits) (p q d : Bits)
    (parsed : replyCodec.decode stream = some (p,q,d)) (zero : BinaryNatural.decode d = 0) :
    (finishFixed cut stream).value = none := by
  change (replyCodec.read stream).complete = some (p,q,d) at parsed
  have empty : (orderStack d []).value = .eq := by
    rw [orderStack_value,zero]
    rfl
  simp only [finishFixed,parsed,empty]
  rfl

/-- Every path, including invalid input, has this polynomial reply bound. -/
theorem finishFixed_visits (cut : ReplyWords) (stream : Bits) (L : Nat) (fits : stream.length ≤ L)
    (cp : cut.pos.length ≤ L) (cq : cut.neg.length ≤ L) (cd : cut.den.length ≤ L) :
    (finishFixed cut stream).visits ≤ 30+5*L+tariff L+7*tariff (3*L+1)+12 := by
  have cost := reply_read_visits stream
  unfold finishFixed
  cases h : (replyCodec.read stream).complete with
  | none =>
    simp only [h]
    omega
  | some fields =>
    obtain ⟨p,q,d⟩ := fields
    change replyCodec.decode stream = some (p,q,d) at h
    obtain ⟨fp,fq,fd⟩ := reply_fields_le stream p q d h
    have ordering := (stack_tariff_covers d [] L (Nat.le_trans fd fits) (Nat.zero_le _)).2.2
    have compared := compareRatioWords_visits cut ⟨p,q,d⟩ L cp cq cd
      (Nat.le_trans fp fits) (Nat.le_trans fq fits) (Nat.le_trans fd fits)
    change (replyCodec.read stream).complete = some (p,q,d) at h
    simp only [h]
    split <;> simp only [Writer.single] <;> omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
