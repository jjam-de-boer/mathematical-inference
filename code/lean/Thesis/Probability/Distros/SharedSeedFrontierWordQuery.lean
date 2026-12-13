import Thesis.Probability.FrontierWordArithmetic
import Thesis.Probability.Distros.SharedSeedFrontierDecode

/-!
# Binary arithmetic for the numerical frontier query

The query uses one budget denominator and the numerator and denominator
of its error tolerance. Each is evaluated by a fixed arithmetic expression
on the binary dimension and code size. The same expressions bound the
numeric magnitude, which proves inverse-polynomial accuracy separately
from polynomial bit time. Candidate comparisons use signed numerators
represented as differences of naturals to avoid rounding in the decoder.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery

open BitStream BitStream.BinaryWord

private abbrev F := Formula
local notation "lit" => Formula.literal
local infixl:65 " ⊞ " => Formula.plus
local infixl:65 " ⊟ " => Formula.minus
local infixl:70 " ⊠ " => Formula.times

/-- The arithmetic used by `quarticCount`, with the same intermediate
quantities as the published error bound. -/
def quarticFormula (n size : F k) : F k :=
  let width := size ⊠ (n ⊞ lit 2)
  let transfer := lit 15 ⊠ width ⊠ width ⊞ n ⊠ n ⊠ (lit 4 ⊠ size)
  let quadratic := size ⊠ (width ⊞ size) ⊠ transfer ⊞ lit 10 ⊠ width ⊠ width ⊠ width
  let concentration := quadratic ⊞ size ⊠ size
  let peak := lit 2 ⊠ concentration
  let sharp := lit 3 ⊠ concentration ⊞ (size ⊠ (n ⊞ lit 2 ⊞ lit 3 ⊠ concentration)) ⊠ (lit 4 ⊠ size) ⊞
    (lit 2 ⊠ (n ⊠ n ⊠ n)) ⊠ (lit 4 ⊠ size) ⊠ (lit 4 ⊠ size)
  let transferError := size ⊠ (sharp ⊞ peak ⊠ transfer) ⊞ size ⊠ size ⊠ transfer ⊠ transfer
  let momentError := size ⊠ (peak ⊞ transfer) ⊠ (width ⊠ width ⊞ size ⊠ (width ⊞ size))
  let taylorError := lit 32 ⊠ width ⊠ width ⊠ width ⊠ width
  let witnessTransfer := n ⊠ n ⊠ (lit 2 ⊠ size)
  let witnessError := size ⊠ (size ⊠ (lit 2 ⊠ witnessTransfer))
  let precisionError := size ⊟ lit 1 ⊞ lit 6 ⊠ (size ⊠ size)
  (transferError ⊞ momentError ⊞ taylorError) ⊞ (witnessError ⊞ momentError ⊞ precisionError)

theorem quarticFormula_value (args : Fin k → Nat) (n size : F k) :
    (quarticFormula n size).value args = quarticCount (n.value args) (size.value args) := rfl

def budgetFormula (n size : F k) : F k :=
  lit 60 ⊠ size ⊠ size ⊠ (n ⊞ lit 2) ⊞ lit 16 ⊠ n ⊠ n ⊠ (quarticFormula n size ⊞ lit 1) ⊞ lit 1

theorem budgetFormula_value (args : Fin k → Nat) (n size : F k) :
    (budgetFormula n size).value args = budgetDenominator (n.value args) (size.value args) := rfl

def toleranceDenFormula (n size : F k) : F k :=
  let d := budgetFormula n size
  lit 16 ⊠ n ⊠ n ⊠ (d ⊠ (d ⊠ d))

theorem toleranceDenFormula_value (args : Fin k → Nat) (n size : F k) (positive : 0 < n.value args) :
    (toleranceDenFormula n size).value args = (tolerance (n.value args) (size.value args) positive).den := rfl

private def qSize : F 2 := .input 1
private def qDim : F 2 := .input 0
private def qBudget : F 2 := budgetFormula qDim qSize
private def qToleranceDen : F 2 := toleranceDenFormula qDim qSize
private def qToleranceNum : F 2 := qSize ⊠ qSize

/-- Fixed exponents of the coarse inverse-accuracy bounds. -/
def budgetDegree : Nat := qBudget.degreeBound

def toleranceDegree : Nat := qToleranceDen.degreeBound

/-- Explicit magnitude bound in the problem dimensions. In particular
computing the constant does not require the value of the clique. -/
theorem quarticCount_polynomial (n size : Nat) :
    quarticCount n size ≤ (32+n+size)^(quarticFormula qDim qSize).degreeBound := by
  let args : Fin 2 → Nat := fun i => if i = 0 then n else size
  have large : 2 ≤ 32+n+size := by omega
  have all (i : Fin 2) : args i ≤ 32+n+size := by unfold args; split <;> omega
  have literal : (quarticFormula qDim qSize).literalBound ≤ 32+n+size :=
    Nat.le_trans (show (quarticFormula qDim qSize).literalBound ≤ 32 from by decide) (by omega)
  exact Formula.value_le_power args _ _ large all literal

/-- The query denominator is bounded by an explicit polynomial. -/
theorem budget_polynomial (n size : Nat) : budgetDenominator n size ≤ (60+n+size)^budgetDegree := by
  let args : Fin 2 → Nat := fun i => if i = 0 then n else size
  have all (i : Fin 2) : args i ≤ 60+n+size := by unfold args; split <;> omega
  have literal : qBudget.literalBound ≤ 60+n+size :=
    Nat.le_trans (show qBudget.literalBound ≤ 60 from by decide) (by omega)
  exact Formula.value_le_power args qBudget _ (by omega) all literal

/-- The tolerance is at least the reciprocal of a fixed polynomial
in the input dimensions. This is a numerical magnitude statement and
is distinct from a statement about the number of bits written. -/
theorem tolerance_inverse_polynomial (n size : Nat) (positive : 0 < n) (nonempty : 0 < size) :
    QProb.LE ⟨1,(60+n+size)^toleranceDegree,Nat.pow_pos (by omega)⟩ (tolerance n size positive) := by
  let args : Fin 2 → Nat := fun i => if i = 0 then n else size
  have all (i : Fin 2) : args i ≤ 60+n+size := by unfold args; split <;> omega
  have literal : qToleranceDen.literalBound ≤ 60+n+size :=
    Nat.le_trans (show qToleranceDen.literalBound ≤ 60 from by decide) (by omega)
  have width := Formula.value_le_power args qToleranceDen _ (by omega) all literal
  change 1 * qToleranceDen.value args ≤ size*size*((60+n+size)^qToleranceDen.degreeBound)
  exact Nat.mul_le_mul (Nat.mul_pos nonempty nonempty) width

/-- Send rejection as `1 / budgetDen` and the tolerance in two fields.
The width bounds are on the actual words, including any padded zeros. -/
structure QueryFields where
  budgetDen : Bits
  toleranceNum : Bits
  toleranceDen : Bits

/-- Binary construction of all query numbers. -/
def queryFields (dimension size : Bits) : Counted QueryFields :=
  let inputs : Fin 2 → Bits := fun i => if i = 0 then dimension else size
  let d := qBudget.execute inputs
  let a := qToleranceNum.execute inputs
  let b := qToleranceDen.execute inputs
  ⟨⟨d.value,a.value,b.value⟩,d.visits+a.visits+b.visits+3⟩

theorem queryFields_value (dimension size : Bits) (positive : 0 < BinaryNatural.decode dimension) :
    let n := BinaryNatural.decode dimension
    let N := BinaryNatural.decode size
    let query := (queryFields dimension size).value
    BinaryNatural.decode query.budgetDen = budgetDenominator n N ∧
      BinaryNatural.decode query.toleranceNum = (tolerance n N positive).num ∧
      BinaryNatural.decode query.toleranceDen = (tolerance n N positive).den := by
  let args : Fin 2 → Nat := fun i => BinaryNatural.decode (if i = 0 then dimension else size)
  change BinaryNatural.decode (qBudget.execute _).value = _ ∧
    BinaryNatural.decode (qToleranceNum.execute _).value = _ ∧
    BinaryNatural.decode (qToleranceDen.execute _).value = _
  simp only [Formula.execute_value]
  change qBudget.value args = _ ∧ qToleranceNum.value args = _ ∧ qToleranceDen.value args = _
  exact ⟨rfl,rfl,rfl⟩

/-- Total width bound for the three arithmetic output fields. -/
def queryWidth (L : Nat) : Nat :=
  (qBudget.widthFactor+qToleranceNum.widthFactor+qToleranceDen.widthFactor)*(L+1)

/-- Arithmetic bound before adding the output writer. -/
def queryArithmeticBound (L : Nat) : Nat :=
  (qBudget.steps+qToleranceNum.steps+qToleranceDen.steps)*tariff (queryWidth L)+3

theorem queryFields_width (n size : Bits) (L : Nat) (nFits : n.length ≤ L) (sizeFits : size.length ≤ L) :
    let fields := (queryFields n size).value
    fields.budgetDen.length+fields.toleranceNum.length+fields.toleranceDen.length ≤ queryWidth L := by
  let args : Fin 2 → Bits := fun i => if i = 0 then n else size
  have each (i : Fin 2) : (args i).length ≤ L := by unfold args; split <;> assumption
  have first := Formula.execute_width args qBudget L each
  have second := Formula.execute_width args qToleranceNum L each
  have third := Formula.execute_width args qToleranceDen L each
  change _ ≤ queryWidth L
  simp only [queryFields,queryWidth,Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add first second) third

theorem queryFields_visits (n size : Bits) (L : Nat) (nFits : n.length ≤ L) (sizeFits : size.length ≤ L) :
    (queryFields n size).visits ≤ queryArithmeticBound L := by
  let args : Fin 2 → Bits := fun i => if i = 0 then n else size
  have each (i : Fin 2) : (args i).length ≤ L := by unfold args; split <;> assumption
  let total := qBudget.widthFactor+qToleranceNum.widthFactor+qToleranceDen.widthFactor
  have pay (f : F 2) (fits : f.widthFactor ≤ total) : (f.execute args).visits ≤ f.steps*tariff (queryWidth L) :=
    Nat.le_trans (Formula.execute_visits args f L each) (Nat.mul_le_mul_left _ (Formula.tariff_mono (Nat.mul_le_mul_right _ fits)))
  have combined := Nat.add_le_add (Nat.add_le_add (pay qBudget (by unfold total; omega))
    (pay qToleranceNum (by unfold total; omega))) (pay qToleranceDen (by unfold total; omega))
  simpa only [queryArithmeticBound,queryFields,Nat.add_mul,args] using Nat.add_le_add_right combined 3

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision.WordQuery
