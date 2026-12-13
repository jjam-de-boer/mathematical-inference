import Thesis.Probability.Distros.SharedSeedFrontierWordQuery
import Thesis.Probability.BitStreamFields

/-!
# Executing the numerical decoder on signed binary fractions

The oracle can return any fraction with a positive denominator. Its
numerator is encoded as the difference of two natural fields. Each
comparison cross multiplies with the original denominators, and moves
negative products across the inequality. There is no division, float
conversion or rational canonicalization in the executable decoder.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery

open BitStream BitStream.BinaryWord

private abbrev F := Formula
local notation "lit" => Formula.literal
local infixl:65 " ⊞ " => Formula.plus
local infixl:65 " ⊟ " => Formula.minus
local infixl:70 " ⊠ " => Formula.times

/-- A signed numerator stored as the difference of two unsigned formulas. -/
private structure RatioFormula (k : Nat) where
  pos : F k
  neg : F k
  den : F k

private def RatioFormula.ofUnsigned (num den : F k) : RatioFormula k := ⟨num,lit 0,den⟩

private def RatioFormula.plus (a b : RatioFormula k) : RatioFormula k :=
  ⟨a.pos ⊠ b.den ⊞ b.pos ⊠ a.den, a.neg ⊠ b.den ⊞ b.neg ⊠ a.den, a.den ⊠ b.den⟩

private def RatioFormula.flip (a : RatioFormula k) : RatioFormula k := ⟨a.neg,a.pos,a.den⟩

private def RatioFormula.times (a b : RatioFormula k) : RatioFormula k :=
  ⟨a.pos ⊠ b.pos ⊞ a.neg ⊠ b.neg, a.pos ⊠ b.neg ⊞ a.neg ⊠ b.pos, a.den ⊠ b.den⟩

private def RatioFormula.Represents (a : RatioFormula k) (args : Fin k → Nat) (r : SignedRatio) : Prop :=
  ((a.pos.value args : Nat) : Int)-((a.neg.value args : Nat) : Int) = r.num ∧ a.den.value args = r.den

private theorem unsigned_rep (a b : F k) (args : Fin k → Nat) (positive : 0 < b.value args) :
    (RatioFormula.ofUnsigned a b).Represents args ⟨Int.ofNat (a.value args),b.value args,positive⟩ :=
  ⟨Int.sub_zero _,rfl⟩

private theorem plus_rep {a b : RatioFormula k} {args : Fin k → Nat} {s t : SignedRatio}
    (first : a.Represents args s) (second : b.Represents args t) : (a.plus b).Represents args (SignedRatio.add s t) := by
  obtain ⟨f,fd⟩ := first
  obtain ⟨g,gd⟩ := second
  constructor
  · simp only [RatioFormula.plus,Formula.value,SignedRatio.add,← f,← g,← fd,← gd,
      Int.natCast_add,Int.natCast_mul,Int.sub_mul]
    omega
  · simp only [RatioFormula.plus,Formula.value,SignedRatio.add,fd,gd]

private theorem flip_rep {a : RatioFormula k} {args : Fin k → Nat} {s : SignedRatio}
    (first : a.Represents args s) : (a.flip).Represents args (SignedRatio.neg s) := by
  exact ⟨(Int.neg_sub ..).symm.trans (congrArg (fun x : Int => -x) first.1),first.2⟩

private theorem times_rep {a b : RatioFormula k} {args : Fin k → Nat} {s t : SignedRatio}
    (first : a.Represents args s) (second : b.Represents args t) : (a.times b).Represents args (SignedRatio.mul s t) := by
  obtain ⟨f,fd⟩ := first
  obtain ⟨g,gd⟩ := second
  constructor
  · simp only [RatioFormula.times,Formula.value,SignedRatio.mul,← f,← g,
      Int.natCast_add,Int.natCast_mul,Int.sub_mul,Int.mul_sub]
    omega
  · simp only [RatioFormula.times,Formula.value,SignedRatio.mul,fd,gd]

private def leftCross (cut reply : RatioFormula k) : F k := cut.pos ⊠ reply.den ⊞ reply.neg ⊠ cut.den
private def rightCross (cut reply : RatioFormula k) : F k := reply.pos ⊠ cut.den ⊞ cut.neg ⊠ reply.den

private theorem cross_rep {cut reply : RatioFormula k} {args : Fin k → Nat} {c r : SignedRatio}
    (first : cut.Represents args c) (second : reply.Represents args r) :
    (leftCross cut reply).value args ≤ (rightCross cut reply).value args ↔ SignedRatio.LE c r := by
  obtain ⟨f,fd⟩ := first
  obtain ⟨g,gd⟩ := second
  rw [SignedRatio.le_iff_cross,← f,← g,← fd,← gd,Int.sub_mul,Int.sub_mul,← Int.ofNat_le]
  simp only [leftCross,rightCross,Formula.value,Int.natCast_add,Int.natCast_mul]
  constructor <;> intro checked <;> omega

private def fN : F 6 := .input 1
private def fDim : F 6 := .input 0
private def fWidth : F 6 := .input 2
private def fReply : RatioFormula 6 := ⟨.input 3,.input 4,.input 5⟩

private def cutFormula : RatioFormula 6 :=
  let u := RatioFormula.ofUnsigned
  let N := fN
  let w := fWidth
  let e := u (lit 1) (budgetFormula fDim N)
  let sq := e.times e
  let cube := e.times sq
  let leading := (u (N ⊟ lit 1) (lit 2)).times sq
  let signal := (u (N ⊠ N) (lit 2)).times (u (w ⊟ lit 1) w)
  let shift := u ((N ⊟ lit 1) ⊠ (N ⊟ lit 2)) (lit 6)
  let cubic := (signal.plus shift.flip).times cube
  let halfGap := u (lit 4 ⊠ (N ⊠ N)) (toleranceDenFormula fDim N)
  (leading.plus cubic).plus halfGap.flip

private theorem cutFormula_rep (args : Fin 6 → Nat) (dim : 0 < args 0) (width : 0 < args 2) :
    cutFormula.Represents args (SignedRatio.sub (candidate (args 1) (args 2) width (budget (args 0) (args 1)))
      (QProb.scale 4 (tolerance (args 0) (args 1) dim)).toSignedRatio) := by
  have e := unsigned_rep (lit 1) (budgetFormula fDim fN) args (budgetDenominator_pos (args 0) (args 1))
  apply plus_rep
  · apply plus_rep
    · apply times_rep
      · exact unsigned_rep _ (lit 2) args (by decide : 0 < 2)
      · apply times_rep <;> exact e
    · apply times_rep
      · apply plus_rep
        · apply times_rep
          · exact unsigned_rep _ (lit 2) args (by decide : 0 < 2)
          · exact unsigned_rep _ fWidth args width
        · exact flip_rep (unsigned_rep _ (lit 6) args (by decide : 0 < 6))
      · apply times_rep
        · exact e
        · apply times_rep <;> exact e
  · exact flip_rep (unsigned_rep _ (toleranceDenFormula fDim fN) args (tolerance (args 0) (args 1) dim).den_pos)

/-- Encoding of the oracle's signed rational. Its digits can have high
zeros. Redundant positive and negative parts still have one meaning. -/
structure ReplyWords where
  pos : Bits
  neg : Bits
  den : Bits

/-- Semantic interpretation of a well-formed reply. -/
def ReplyWords.ratio (words : ReplyWords) (positive : 0 < BinaryNatural.decode words.den) : SignedRatio :=
  ⟨(BinaryNatural.decode words.pos : Int) - (BinaryNatural.decode words.neg : Int),BinaryNatural.decode words.den,positive⟩

/-- All six operands are binary words. The index being tested is a
structural loop counter with an explicit binary serialization charge. -/
private def comparisonArgs (dimension size width : Bits) (reply : ReplyWords) : Fin 6 → Bits :=
  fun i => match i.val with
    | 0 => dimension
    | 1 => size
    | 2 => width
    | 3 => reply.pos
    | 4 => reply.neg
    | _ => reply.den

private def compareLeft : F 6 := leftCross cutFormula fReply
private def compareRight : F 6 := rightCross cutFormula fReply

/-- Measured comparison at one candidate width. The order loop returns
one Boolean, reading the actual results of the two arithmetic formulas. -/
def testWords (dimension size width : Bits) (reply : ReplyWords) : Counted Bool :=
  let args := comparisonArgs dimension size width reply
  let first := compareLeft.execute args
  let second := compareRight.execute args
  let compared := order first.value second.value
  ⟨compared.value != .gt,first.visits+second.visits+compared.visits+3⟩

theorem testWords_value (dimension size width : Bits) (reply : ReplyWords)
    (dp : 0 < BinaryNatural.decode dimension) (wp : 0 < BinaryNatural.decode width)
    (rp : 0 < BinaryNatural.decode reply.den) :
    let n := BinaryNatural.decode dimension
    let N := BinaryNatural.decode size
    let w := BinaryNatural.decode width
    (testWords dimension size width reply).value =
      compareRat (SignedRatio.sub (candidate N w wp (budget n N)) (QProb.scale 4 (tolerance n N dp)).toSignedRatio)
        (reply.ratio rp) := by
  let args := fun i => BinaryNatural.decode (comparisonArgs dimension size width reply i)
  have cut := cutFormula_rep args dp wp
  have ans : fReply.Represents args (reply.ratio rp) := ⟨rfl,rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [testWords,order_value,Formula.execute_value,compareRat_true,compareLeft,compareRight]
  rw [show (compare ((leftCross cutFormula fReply).value args) ((rightCross cutFormula fReply).value args) != .gt) = true ↔
      (leftCross cutFormula fReply).value args ≤ (rightCross cutFormula fReply).value args from by
    constructor
    · intro check
      by_cases good : (leftCross cutFormula fReply).value args ≤ (rightCross cutFormula fReply).value args
      · exact good
      · have tooLarge := Nat.compare_eq_gt.mpr (Nat.lt_of_not_ge good)
        simp [tooLarge] at check
    · intro good
      cases h : compare ((leftCross cutFormula fReply).value args) ((rightCross cutFormula fReply).value args) with
      | lt => decide
      | eq => decide
      | gt => exact False.elim (Nat.not_lt_of_ge good (Nat.compare_eq_gt.mp h))]
  exact cross_rep cut ans

private def comparisonWidth (L : Nat) : Nat := (compareLeft.widthFactor+compareRight.widthFactor)*(L+1)

/-- The measured comparison pays for two formula evaluations and one
scalar order loop on words of the certified intermediate width. -/
def comparisonBound (L : Nat) : Nat := (compareLeft.steps+compareRight.steps+1)*tariff (comparisonWidth L)+3

theorem testWords_visits (dimension size width : Bits) (reply : ReplyWords) (L : Nat)
    (d : dimension.length ≤ L) (s : size.length ≤ L) (w : width.length ≤ L)
    (p : reply.pos.length ≤ L) (q : reply.neg.length ≤ L) (b : reply.den.length ≤ L) :
    (testWords dimension size width reply).visits ≤ comparisonBound L := by
  let args := comparisonArgs dimension size width reply
  have each (i : Fin 6) : (args i).length ≤ L := by
    unfold args comparisonArgs
    split <;> assumption
  let W := comparisonWidth L
  have cap₂ : compareRight.widthFactor*(L+1) ≤ W := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have cap₁ : compareLeft.widthFactor*(L+1) ≤ W := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have p₁ := Nat.le_trans (Formula.execute_visits args compareLeft L each) (Nat.mul_le_mul_left _ (Formula.tariff_mono cap₁))
  have p₂ := Nat.le_trans (Formula.execute_visits args compareRight L each) (Nat.mul_le_mul_left _ (Formula.tariff_mono cap₂))
  have po := (tariff_covers _ _ W (Nat.le_trans (Formula.execute_width args compareLeft L each) cap₁)
    (Nat.le_trans (Formula.execute_width args compareRight L each) cap₂)).2.2.2.1
  have sum := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add p₁ p₂) po) 3
  change _ ≤ (compareLeft.steps+compareRight.steps+1)*tariff W+3
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact sum


/-- The measured descending scan uses at most `remaining` comparisons.
The width in each comparison is freshly encoded, and its cost is part
of that iteration. -/
def scanWidths (dimension size : Bits) (reply : ReplyWords) : Nat → Counted Nat
  | 0 => ⟨0,1⟩
  | k+1 =>
    let candidate := BinaryNatural.encodeCounted (k+1)
    let test := testWords dimension size candidate.value reply
    if test.value then ⟨k+1,candidate.visits+test.visits+2⟩
    else
      let rest := scanWidths dimension size reply k
      ⟨rest.value,candidate.visits+test.visits+rest.visits+2⟩

theorem scanWidths_value (dimension size : Bits) (reply : ReplyWords)
    (dp : 0 < BinaryNatural.decode dimension) (rp : 0 < BinaryNatural.decode reply.den) :
    (scanWidths dimension size reply (BinaryNatural.decode dimension)).value =
      decode (BinaryNatural.decode dimension) (BinaryNatural.decode size) dp (reply.ratio rp) := by
  let n := BinaryNatural.decode dimension
  let N := BinaryNatural.decode size
  let test := fun k => compareRat (SignedRatio.sub (candidate N (k+1) (Nat.succ_pos k) (budget n N))
    (QProb.scale 4 (tolerance n N dp)).toSignedRatio) (reply.ratio rp)
  change (scanWidths dimension size reply n).value = lastCrossing test n
  suffices ∀ left, (scanWidths dimension size reply left).value = lastCrossing test left from this n
  intro left
  induction left with
  | zero => rfl
  | succ k ih =>
    have checked := testWords_value dimension size (BinaryNatural.encode (k+1)) reply dp
      (by rw [BinaryNatural.decode_encode]; exact Nat.succ_pos k) rp
    have agrees : (testWords dimension size (BinaryNatural.encode (k+1)) reply).value = test k := by
      simpa only [test,BinaryNatural.decode_encode] using checked
    simp only [scanWidths,BinaryNatural.encodeCounted_value,agrees,lastCrossing]
    cases h : test k <;> simp [h,ih]

/-- Uniform charge for one iteration, including the serialized width and
the cost of comparing the supplied signed rational. -/
def scanIterationBound (L : Nat) : Nat := comparisonBound L + 6*L+3

theorem scanWidths_visits (dimension size : Bits) (reply : ReplyWords) (remaining L : Nat)
    (within : remaining ≤ L) (dim : dimension.length ≤ L) (sz : size.length ≤ L)
    (pos : reply.pos.length ≤ L) (neg : reply.neg.length ≤ L) (den : reply.den.length ≤ L) :
    (scanWidths dimension size reply remaining).visits ≤ 1 + remaining*scanIterationBound L := by
  induction remaining with
  | zero => simp [scanWidths]
  | succ k ih =>
    have width := Nat.le_trans (BinaryNatural.encode_length_le (k+1)) within
    have testCost := testWords_visits dimension size (BinaryNatural.encode (k+1)) reply L dim sz width pos neg den
    have next := ih (Nat.le_trans (Nat.le_succ k) within)
    simp only [scanWidths, BinaryNatural.encodeCounted_visits, BinaryNatural.encodeCounted_value, Nat.succ_mul]
    have ordered := Nat.mul_le_mul_left 6 width
    unfold scanIterationBound at next
    split <;> simp only <;> unfold scanIterationBound at ⊢ <;> omega

/-- The scan cannot emit a width larger than the structural loop bound.
This is useful for charging the final binary writer even for an
out-of-tolerance reply. -/
theorem scanWidths_bounded (dimension size : Bits) (reply : ReplyWords) (remaining : Nat) :
    (scanWidths dimension size reply remaining).value ≤ remaining := by
  induction remaining with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    simp only [scanWidths]
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans ih (Nat.le_succ _)

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery
