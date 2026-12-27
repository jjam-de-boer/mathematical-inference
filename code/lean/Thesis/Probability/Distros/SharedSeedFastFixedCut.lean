import Thesis.Probability.Distros.SharedSeedFastLog
import Thesis.Probability.Distros.SharedSeedFixedRateRounding
import Thesis.Probability.Distros.SharedSeedFixedRateWordFinish

/-!
# A certified cut for the binary fixed-rejection query

The analytic midpoint uses one weighted logarithm and the logarithm of
(3/2). Each is evaluated by an exact rational prefix. The remaining
arithmetic is a binary product and a common-denominator subtraction.
The caller already accepts redundant positive and negative numerators,
so the rounded threshold can be kept in the same three word fields used
for the oracle reply. There is no conversion through a unary-sized
numeric representation and no need to reduce the resulting fraction.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus BitStream FrontierPrecision.WordQuery
open BitStream.BinaryWord hiding add
local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

private abbrev decode := BinaryNatural.decode
private def twoBits : Bits := [false,true]
private def threeBits : Bits := [true,true]
private def threeHalves : PositiveRatio := ⟨3,2,by decide,by decide⟩

private def difference (a b : LogFraction) : Counted ReplyWords :=
  let pos := multiplyStack b.den a.num
  let neg := multiplyStack a.den b.num
  let den := multiplyStack a.den b.den
  ⟨⟨pos.value,neg.value,den.value⟩,pos.visits+neg.visits+den.visits+3⟩

private theorem difference_valid (a b : LogFraction) (ha : a.Valid) (hb : b.Valid) :
    0 < decode (difference a b).value.den := by
  change 0 < BinaryNatural.decode (multiplyStack a.den b.den).value
  rw [multiplyStack_value]
  exact Nat.mul_pos ha hb

private theorem difference_value (a b : LogFraction) (ha : a.Valid) (hb : b.Valid) :
    (difference a b).value.ratio (difference_valid a b ha hb) =
      SignedRatio.sub (a.mass ha).toSignedRatio (b.mass hb).toSignedRatio := by
  simp only [ReplyWords.ratio,difference,LogFraction.mass,LogFraction.value,multiplyStack_value,
    SignedRatio.sub,SignedRatio.add,SignedRatio.neg,QProb.toSignedRatio]
  congr 1
  simp only [Int.sub_eq_add_neg,Int.natCast_mul,Int.neg_mul]
  rw [Int.mul_comm (decode b.den : Int),Int.mul_comm (decode a.den : Int)]

/-- The arithmetic used by preparation once the argument and weight
denominator pass the binary checks. Both logarithms have arguments
at least one on that path. -/
def roundCutWords (arg : Bits) (weight : LogFraction) (precision : Nat) : Counted ReplyWords :=
  let large := logMagnitude arg twoBits precision
  let small := logMagnitude threeBits twoBits precision
  let weighted := LogFraction.product weight large.value
  let cut := difference weighted.value small.value
  ⟨cut.value,large.visits+small.visits+weighted.visits+cut.visits+4⟩

theorem roundCutWords_valid (arg : Bits) (weight : LogFraction) (precision : Nat)
    (argPos : 0 < decode arg) (weightPos : weight.Valid) :
    0 < decode (roundCutWords arg weight precision).value.den :=
  difference_valid _ _ (LogFraction.product_valid _ _ weightPos (logMagnitude_valid _ _ _ argPos))
    (logMagnitude_valid _ _ _ (by decide))

private theorem roundCutWords_formula (arg : Bits) (weight : LogFraction) (precision : Nat)
    (argPos : 0 < decode arg) (weightPos : weight.Valid) :
    let large := logMagnitude arg twoBits precision
    let small := logMagnitude threeBits twoBits precision
    let signed := (roundCutWords arg weight precision).value.ratio
      (roundCutWords_valid arg weight precision argPos weightPos)
    Equiv (ofSignedRatio signed) (readMass (weight.mass weightPos)*ᶜ
      readMass (large.value.mass (logMagnitude_valid _ _ _ argPos))-ᶜ
      readMass (small.value.mass (logMagnitude_valid _ _ _ (by decide)))) := by
  intro large small signed
  let ha : large.value.Valid := logMagnitude_valid _ _ _ argPos
  let hb : small.value.Valid := logMagnitude_valid _ _ _ (by decide)
  let weighted := (weight.product large.value).value
  let hw : weighted.Valid := LogFraction.product_valid _ _ weightPos ha
  have shape : signed = SignedRatio.sub (weighted.mass hw).toSignedRatio (small.value.mass hb).toSignedRatio :=
    difference_value weighted small.value hw hb
  have same : weighted.mass hw = QProb.mul (weight.mass weightPos) (large.value.mass ha) :=
    LogFraction.product_mass weight large.value weightPos ha
  rw [shape,same]
  exact equiv_trans (equiv_symm (ofSignedRatio_sub _ _))
    (add_congr (readMass_mul _ _) (equiv_refl _))

private theorem evaluation_error {r : QProb} {x y : ConstructiveReal}
    (l : y ≤ᶜ x) (u : x ≤ᶜ (y +ᶜ readMass r)) : Within r x y :=
  ⟨u,(le_congr (add_zero y) (equiv_refl _)).mp (add_le_add l (readMass_nonnegative r))⟩

private theorem thresholdBudget (w e r : QProb)
    (weight : QProb.LE w (QProb.ofNat 2)) (unit : e.num = 1) (rnum : r.num = 1)
    (depth : 4*e.den ≤ r.den) : (readMass w*ᶜreadMass r+ᶜreadMass r) ≤ᶜ readMass e := by
  have first := mul_le_mul_nonnegative_right (readMass_nonnegative r) (readMass_le weight)
  refine le_trans (add_le_add first (le_refl _)) ?_
  have payment : QProb.LE (QProb.scale 3 r) e := by
    change (3*r.num)*e.den ≤ e.num*r.den
    rw [unit,rnum,Nat.mul_one,Nat.one_mul]
    omega
  have rational : QProb.Equiv (QProb.mul (QProb.ofNat 3) r) (QProb.scale 3 r) := by
    simp [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat]
  let R := readMass r
  have shape : Equiv (readMass (QProb.ofNat 2)*ᶜR +ᶜ R) (readMass (QProb.scale 3 r)) :=
    equiv_trans (polynomialIdentity 1 [R] (rc[2,1]*ₚpv[0]+ₚpv[0]) (rc[3,1]*ₚpv[0]) (by decide +kernel))
      (equiv_trans (equiv_symm (readMass_mul (QProb.ofNat 3) r)) (readMass_equiv rational))
  exact le_trans shape.1 (readMass_le payment)

set_option maxHeartbeats 650000 in
/-- The logarithm radius contributes at most three copies of the error:
two for the weight bound and one for the subtracted logarithm. The
precision field provides enough room for both in the existing cut
tolerance, independently of the oracle error and the earlier gap bound. -/
theorem roundCutWords_certified {n : Nat} (graph : Graph (Fin n)) (k : Nat)
    (many : 2 ≤ k) (kn : k ≤ n) (arg : Bits) (weight : LogFraction) (precision : Nat)
    (argEq : decode arg = (thresholdArgument graph).num)
    (weightPos : weight.Valid) (weightEq : weight.mass weightPos = thresholdWeight graph k many)
    (pay : 4*(fixedTolerance graph (by omega)).den ≤ 2^precision) :
    let argPos : 0 < decode arg := argEq ▸ (thresholdArgument graph).num_pos
    MidpointRounded graph k many kn
      ((roundCutWords arg weight precision).value.ratio (roundCutWords_valid arg weight precision argPos weightPos)) := by
  intro argPos
  let e := fixedTolerance graph (by omega)
  let w := thresholdWeight graph k many
  let r := logDyadicError precision
  let large := logMagnitude arg twoBits precision
  let small := logMagnitude threeBits twoBits precision
  let a := readMass (large.value.mass (logMagnitude_valid _ _ _ argPos))
  let b := readMass (small.value.mass (logMagnitude_valid _ _ _ (by decide)))
  have argSize : 2 ≤ decode arg := by
    rw [argEq]
    change 2 ≤ 2*(2*anchorCount graph+1)-1
    have live : 0 < anchorCount graph := Nat.pow_pos (by decide)
    omega
  let x : PositiveRatio := ⟨decode arg,2,argPos,by decide⟩
  have same : x = thresholdArgument graph := PositiveRatio.ext argEq rfl
  have big : Within r (logNats x) a := by
    obtain ⟨l,u⟩ := logMagnitude_enclosure arg twoBits precision argPos (by decide) argSize
    exact evaluation_error l u
  rw [same] at big
  have little : Within r (logNats threeHalves) b := by
    obtain ⟨l,u⟩ := logMagnitude_enclosure threeBits twoBits precision (by decide) (by decide) (by decide)
    exact evaluation_error l u
  have payoff := thresholdBudget w e r (thresholdWeight_cap graph k many) rfl rfl pay
  have rounded := round_difference (readMass w) (logNats (thresholdArgument graph)) (logNats threeHalves) a b
    (readMass r) (readMass e) (readMass_nonnegative w) payoff big.2 big.1 little.2 little.1
  have exactMid : Equiv (idealMidpoint graph k many)
      (readMass w*ᶜlogNats (thresholdArgument graph)-ᶜlogNats threeHalves) :=
    equiv_trans (idealMidpoint_two_logs graph k many)
      (equiv_trans (add_congr (logNats_inv threeHalves) (equiv_refl _)) (add_comm _ _))
  have approx := roundCutWords_formula arg weight precision argPos weightPos
  change Equiv (ofSignedRatio ((roundCutWords arg weight precision).value.ratio _))
    (readMass (weight.mass weightPos)*ᶜa-ᶜb) at approx
  rw [weightEq] at approx
  exact ⟨(le_congr (add_congr (equiv_symm exactMid) (equiv_refl _)) (equiv_symm approx)).mp rounded.1,
    (le_congr (equiv_symm approx) (add_congr (equiv_symm exactMid) (equiv_refl _))).mp rounded.2⟩

def roundCutOperandWidth (L : Nat) : Nat := fastLogWidth (L+4) L+L

def roundCutWidth (L : Nat) : Nat := 3*(3*roundCutOperandWidth L)

def roundCutWork (L : Nat) : Nat := 2*fastLogWork (L+4) L+
  2*LogFraction.mulWork (roundCutOperandWidth L)+
  3*LogFraction.mulWork (3*roundCutOperandWidth L)+9

private theorem difference_bounds (a b : LogFraction) (W : Nat) (ha : a.Fits W) (hb : b.Fits W) :
    let out := difference a b
    out.visits ≤ 3*LogFraction.mulWork W+3 ∧ out.value.pos.length ≤ 3*W ∧
      out.value.neg.length ≤ 3*W ∧ out.value.den.length ≤ 3*W := by
  intro out
  obtain ⟨an,ad⟩ := ha
  obtain ⟨bn,bd⟩ := hb
  have p := LogFraction.one_mul_work b.den a.num W bd an
  have n := LogFraction.one_mul_work a.den b.num W ad bn
  have d := LogFraction.one_mul_work a.den b.den W ad bd
  have pw := multiplyStack_length b.den a.num
  have nw := multiplyStack_length a.den b.num
  have dw := multiplyStack_length a.den b.den
  exact ⟨by change (multiplyStack b.den a.num).visits+(multiplyStack a.den b.num).visits+
      (multiplyStack a.den b.den).visits+3 ≤ _; omega,
    by change (multiplyStack b.den a.num).value.length ≤ _; omega,
    by change (multiplyStack a.den b.num).value.length ≤ _; omega,
    by change (multiplyStack a.den b.den).value.length ≤ _; omega⟩

theorem roundCutWords_bounds (arg : Bits) (weight : LogFraction) (p L : Nat)
    (argSize : arg.length ≤ L) (weightSize : weight.Fits L) (precision : p ≤ L) :
    let out := roundCutWords arg weight p
    out.visits ≤ roundCutWork L ∧ out.value.pos.length ≤ roundCutWidth L ∧
      out.value.neg.length ≤ roundCutWidth L ∧ out.value.den.length ≤ roundCutWidth L := by
  intro out
  let W := roundCutOperandWidth L
  let large := logMagnitude arg twoBits p
  let small := logMagnitude threeBits twoBits p
  let weighted := LogFraction.product weight large.value
  have largeInput : arg.length+twoBits.length ≤ L+4 := by change arg.length+2 ≤ L+4; omega
  have smallInput : threeBits.length+twoBits.length ≤ L+4 := by change 4 ≤ L+4; omega
  obtain ⟨hl,cl⟩ := logMagnitude_bounds arg twoBits p (L+4) L largeInput precision
  obtain ⟨hs,cs⟩ := logMagnitude_bounds threeBits twoBits p (L+4) L smallInput precision
  change large.value.Fits (fastLogWidth (L+4) L) at hl
  change small.value.Fits (fastLogWidth (L+4) L) at hs
  change large.visits+5*(L+4)+4 ≤ fastLogWork (L+4) L at cl
  change small.visits+5*(L+4)+4 ≤ fastLogWork (L+4) L at cs
  have fw : fastLogWidth (L+4) L ≤ W := Nat.le_add_right ..
  have lw : L ≤ W := Nat.le_add_left ..
  have tw : W ≤ 3*W := by omega
  have fitsL : large.value.Fits W := ⟨Nat.le_trans hl.1 fw,Nat.le_trans hl.2 fw⟩
  have fitsS : small.value.Fits (3*W) :=
    ⟨Nat.le_trans hs.1 (Nat.le_trans fw tw),Nat.le_trans hs.2 (Nat.le_trans fw tw)⟩
  have fitsW : weight.Fits W := ⟨Nat.le_trans weightSize.1 lw,Nat.le_trans weightSize.2 lw⟩
  have wide : weighted.value.Fits (3*W) := by
    rw [show 3*W = 2*W+W by omega]
    exact LogFraction.product_fits weight large.value fitsW fitsL
  have hmul : weighted.visits ≤ 2*LogFraction.mulWork W+2 :=
    LogFraction.product_work weight large.value W fitsW fitsL
  obtain ⟨cost,pos,neg,den⟩ := difference_bounds weighted.value small.value (3*W) wide fitsS
  refine ⟨?_,pos,neg,den⟩
  change large.visits+small.visits+weighted.visits+(difference weighted.value small.value).visits+4 ≤ _
  change _ ≤ 2*fastLogWork (L+4) L+2*LogFraction.mulWork W+3*LogFraction.mulWork (3*W)+9
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
