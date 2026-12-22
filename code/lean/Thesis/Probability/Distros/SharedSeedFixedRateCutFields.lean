import Thesis.Probability.Distros.SharedSeedFixedRateRounding
import Thesis.Probability.FrontierWordArithmetic

/-!
# Measured binary fields for the fixed-rejection query

Only a fixed arithmetic expression is evaluated on the dimension, the
selected padding size and the validated CLIQUE threshold. Its outputs
are the tolerance denominator, both coefficient fields, the large log
numerator and the grid scale requested by the two log searches. The
subexpressions retain unreduced natural denominators, which is exactly
the representation in the semantic threshold proof.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord MotzkinStraus

private abbrev F := Formula 3
local notation "lit" => Formula.literal
local infixl:65 " ⊞ " => Formula.plus
local infixl:65 " ⊟ " => Formula.minus
local infixl:70 " ⊠ " => Formula.times

private def fN : F := .input 0
private def fM : F := .input 1
private def fK : F := .input 2
private def fSize : F := lit 2 ⊠ fM ⊞ lit 1
private def fW : F := lit 2 ⊠ fSize ⊟ lit 1
private def fCap : F := lit 3 ⊠ fSize
private def fS : F := lit 4 ⊠ fM
private def previous : F := fK ⊟ lit 1
private def midNum : F := (previous ⊟ lit 1) ⊠ (lit 2 ⊠ fK) ⊞ previous ⊠ (lit 2 ⊠ previous)
private def midDen : F := lit 2 ⊠ ((lit 2 ⊠ previous) ⊠ (lit 2 ⊠ fK))
private def tailDen : F := fCap ⊠ fS ⊠ fS ⊠ midDen
private def weightTop : F := fW ⊠ tailDen ⊞ (lit 2 ⊠ midNum) ⊠ fCap
private def weightBottom : F := fCap ⊠ tailDen
private def toleranceBottom : F := lit 16 ⊠ fN ⊠ fN ⊠ (fCap ⊠ fCap ⊠ fCap)
private def errorTop : F := lit 2 ⊠ fW ⊞ lit 1
private def scaleField : F := lit 4 ⊠ toleranceBottom ⊠ (lit 7 ⊞ (errorTop ⊟ lit 7))

/-- The measured arithmetic data, still in little-endian binary. -/
structure CutFields where
  toleranceDen : Bits
  argumentNum : Bits
  coefficientNum : Bits
  coefficientDen : Bits
  stepScale : Bits

private def cutInputs (n M k : Bits) : Fin 3 → Bits :=
  fun i => if i = 0 then n else if i = 1 then M else k

def cutFields (n M k : Bits) : Counted CutFields :=
  let args := cutInputs n M k
  let tolerance := toleranceBottom.execute args
  let argument := fW.execute args
  let num := weightTop.execute args
  let den := weightBottom.execute args
  let scale := scaleField.execute args
  ⟨⟨tolerance.value,argument.value,num.value,den.value,scale.value⟩,
    tolerance.visits+argument.visits+num.visits+den.visits+scale.visits+6⟩

set_option maxHeartbeats 650000 in
/-- The actual numerical fields of a nontrivial encoded query match
the analytic specification before logarithm evaluation. -/
theorem cutFields_value {n : Nat} (graph : Graph (Fin n)) (k : Nat) (many : 2 ≤ k) (kn : k ≤ n)
    (kBits : Bits) (decodes : BinaryNatural.decode kBits = k) :
    let out := (cutFields (BinaryNatural.encode n) (BinaryNatural.encode (anchorCount graph))
      kBits).value
    BinaryNatural.decode out.toleranceDen = (fixedTolerance graph (by omega)).den ∧
    BinaryNatural.decode out.argumentNum = (thresholdArgument graph).num ∧
    BinaryNatural.decode out.coefficientNum = (thresholdWeight graph k many).num ∧
    BinaryNatural.decode out.coefficientDen = (thresholdWeight graph k many).den ∧
    BinaryNatural.decode out.stepScale = cutPrecision graph (by omega) * errorNumerator graph := by
  let M := anchorCount graph
  let a := 2*(2*M+1)-1
  let D := 3*(2*M+1)
  have terms : 7+(2*a+1-7) = max 7 (2*a+1) := by
    have pos : 0 < M := Nat.pow_pos (by decide)
    have cover : 7 ≤ 2*a+1 := by unfold a; omega
    rw [Nat.max_eq_right cover,Nat.add_sub_of_le cover]
  let input := cutInputs (BinaryNatural.encode n) (BinaryNatural.encode M) kBits
  let values : Fin 3 → Nat := fun i => if i = 0 then n else if i = 1 then M else k
  have decoded : (fun i => BinaryNatural.decode (input i)) = values := by
    funext i
    unfold input values cutInputs
    split
    · exact BinaryNatural.decode_encode _
    · split
      · exact BinaryNatural.decode_encode _
      · exact decodes
  have interpret (f : F) : BinaryNatural.decode (f.execute input).value = f.value values := by
    rw [Formula.execute_value,decoded]
  change BinaryNatural.decode (toleranceBottom.execute input).value = _ ∧
    BinaryNatural.decode (fW.execute input).value = _ ∧
    BinaryNatural.decode (weightTop.execute input).value = _ ∧
    BinaryNatural.decode (weightBottom.execute input).value = _ ∧
    BinaryNatural.decode (scaleField.execute input).value = _
  rw [interpret,interpret,interpret,interpret,interpret]
  constructor
  · have tol : toleranceBottom.value values = 16*n*n*(D*D*D) := rfl
    rw [tol]
    simp only [fixedTolerance,cellMass,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,D,M,codeSize]
  constructor
  · rfl
  constructor
  · have f1 : values 1 = M := rfl
    have f2 : values 2 = k := rfl
    simp only [weightTop,tailDen,midDen,midNum,previous,fS,fCap,fW,fSize,fM,fK,Formula.value,f1,f2,
      thresholdWeight,anchorWeight,referenceOdds,cliqueValue,factorMidpoint,QProb.mul,QProb.add,
      cellMass,Nat.one_mul,Nat.mul_one,codeSize,M]
  constructor
  · have f1 : values 1 = M := rfl
    have f2 : values 2 = k := rfl
    simp only [weightBottom,tailDen,midDen,previous,fS,fCap,fSize,fM,fK,Formula.value,f1,f2,
      thresholdWeight,anchorWeight,referenceOdds,cliqueValue,factorMidpoint,QProb.mul,QProb.add,
      cellMass,codeSize,M]
  · have ss : scaleField.value values = 4*(16*n*n*(D*D*D))*(7+(2*a+1-7)) := rfl
    rw [ss,terms]
    simp only [cutPrecision,fixedTolerance,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,errorNumerator,
      thresholdArgument,codeSize,D,M,a]

private def totalFactor : Nat :=
  toleranceBottom.widthFactor+fW.widthFactor+weightTop.widthFactor+weightBottom.widthFactor+scaleField.widthFactor

/-- Arithmetic width and visit caps of the fixed formulas. -/
def cutFieldsWidth (L : Nat) : Nat := totalFactor*(L+1)

def cutFieldsBound (L : Nat) : Nat :=
  (toleranceBottom.steps+fW.steps+weightTop.steps+weightBottom.steps+scaleField.steps)*
    tariff (cutFieldsWidth L)+6

theorem cutFields_visits (n M k : Bits) (L : Nat)
    (fn : n.length ≤ L) (fm : M.length ≤ L) (fk : k.length ≤ L) :
    (cutFields n M k).visits ≤ cutFieldsBound L := by
  let args := cutInputs n M k
  have fits (i : Fin 3) : (args i).length ≤ L := by
    unfold args cutInputs
    split <;> (try assumption)
    split <;> assumption
  have pay (expr : F) (cap : expr.widthFactor ≤ totalFactor) :
      (expr.execute args).visits ≤ expr.steps*tariff (cutFieldsWidth L) :=
    Nat.le_trans (Formula.execute_visits args expr L fits)
      (Nat.mul_le_mul_left _ (Formula.tariff_mono (Nat.mul_le_mul_right _ cap)))
  have one := pay toleranceBottom (by unfold totalFactor; omega)
  have two := pay fW (by unfold totalFactor; omega)
  have three := pay weightTop (by unfold totalFactor; omega)
  have four := pay weightBottom (by unfold totalFactor; omega)
  have five := pay scaleField (by unfold totalFactor; omega)
  change _+_+_+_+_+6 ≤ _
  unfold cutFieldsBound
  simp only [Nat.add_mul]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add one two) three) four) five) 6

/-- The scalar magnitude bound controls the subsequent log searches,
which are polynomial in these restricted, explicitly bounded numbers. -/
def cutFieldsDegree : Nat := max (max toleranceBottom.degreeBound fW.degreeBound)
  (max (max weightTop.degreeBound weightBottom.degreeBound) scaleField.degreeBound)

theorem cutFields_magnitudes (n M k : Bits) (U : Nat) (enough : 16 ≤ U)
    (hn : BinaryNatural.decode n ≤ U) (hm : BinaryNatural.decode M ≤ U) (hk : BinaryNatural.decode k ≤ U) :
    let out := (cutFields n M k).value
    BinaryNatural.decode out.toleranceDen ≤ U^cutFieldsDegree ∧
    BinaryNatural.decode out.argumentNum ≤ U^cutFieldsDegree ∧
    BinaryNatural.decode out.coefficientNum ≤ U^cutFieldsDegree ∧
    BinaryNatural.decode out.coefficientDen ≤ U^cutFieldsDegree ∧
    BinaryNatural.decode out.stepScale ≤ U^cutFieldsDegree := by
  let args := fun i => BinaryNatural.decode (cutInputs n M k i)
  have fits (i : Fin 3) : args i ≤ U := by
    unfold args cutInputs
    split <;> (try assumption)
    split <;> assumption
  have pay (f : F) (cap : f.degreeBound ≤ cutFieldsDegree) (literal : f.literalBound ≤ 16) :
      BinaryNatural.decode (f.execute (cutInputs n M k)).value ≤ U^cutFieldsDegree := by
    rw [Formula.execute_value]
    exact Nat.le_trans (Formula.value_le_power args f U (by omega) fits (Nat.le_trans literal enough))
      (Nat.pow_le_pow_right (by omega) cap)
  refine ⟨pay _ ?_ (by decide),pay _ ?_ (by decide),pay _ ?_ (by decide),pay _ ?_ (by decide),pay _ ?_ (by decide)⟩ <;>
    unfold cutFieldsDegree <;> omega

/-- The arithmetic output widths include all high zero padding emitted
by the actual binary formula evaluation. -/
theorem cutFields_widths (n M k : Bits) (L : Nat)
    (fn : n.length ≤ L) (fm : M.length ≤ L) (fk : k.length ≤ L) :
    let out := (cutFields n M k).value
    out.toleranceDen.length ≤ cutFieldsWidth L ∧ out.argumentNum.length ≤ cutFieldsWidth L ∧
      out.coefficientNum.length ≤ cutFieldsWidth L ∧ out.coefficientDen.length ≤ cutFieldsWidth L ∧
      out.stepScale.length ≤ cutFieldsWidth L := by
  let args := cutInputs n M k
  have fits (i : Fin 3) : (args i).length ≤ L := by
    unfold args cutInputs
    split <;> (try assumption)
    split <;> assumption
  have pay (expr : F) (cap : expr.widthFactor ≤ totalFactor) :
      (expr.execute args).value.length ≤ cutFieldsWidth L :=
    Nat.le_trans (Formula.execute_width args expr L fits) (Nat.mul_le_mul_right _ cap)
  refine ⟨pay _ ?_,pay _ ?_,pay _ ?_,pay _ ?_,pay _ ?_⟩ <;> unfold totalFactor <;> omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
