import Thesis.Probability.CountedFractions
import Thesis.Probability.Distros.RationalLinearSolve

namespace Thesis.Causality.QualitativeTies.LocalTies
open Probability Probability.Distros.RationalLinear BitStream

/-!
# The local kernel's two-coordinate elimination

Projection stores the arithmetic coefficients of each new row. Reading
one of these coefficients scans its bounded list and never recomputes a
projected expression. A zero-pivot row only restricts its names.
The input rows consist of constant-size affine templates. There are
at most two projections, so a read follows at most two such restrictions.
-/

private def intLookup (coefficients : Fin variables → Int) (i : Fin variables) : Counted Int :=
  ⟨coefficients i, 24 + variables⟩

private def pivotRun (row : Inequality (variables + 1)) : Counted Int :=
  intLookup row.coefficients (Fin.last variables)

private theorem pivotRun_value (row : Inequality (variables + 1)) : (pivotRun row).value = row.pivot := rfl

private def pairEntry (upper lower : Inequality (variables + 1)) (negLower upperPivot : Int)
    (i : Fin variables) : Counted Int :=
  let a := intLookup upper.coefficients i.castSucc
  let b := intLookup lower.coefficients i.castSucc
  let first := Scalar.intMul negLower a.value
  let second := Scalar.intMul upperPivot b.value
  let summed := Scalar.intAdd first.value second.value
  ⟨summed.value, a.visits + b.visits + first.visits + second.visits + summed.visits + 3⟩

private def pairRun (upper lower : Inequality (variables + 1)) : Counted (Inequality variables) :=
  let up := pivotRun upper
  let down := pivotRun lower
  let neg := Scalar.intNeg down.value
  let coords := Counted.finRange variables
  let coefficients := Counted.map (pairEntry upper lower neg.value up.value) coords.value
  have length : coefficients.value.length = variables := by
    simp only [coefficients, Counted.map_value, List.length_map, coords, Counted.finRange_value, List.length_finRange]
  let firstBound := Scalar.signedScale neg.value upper.bound
  let secondBound := Scalar.signedScale up.value lower.bound
  let bound := Scalar.signedAdd firstBound.value secondBound.value
  ⟨⟨fun i => coefficients.value[i.val]'(length.symm ▸ i.isLt), bound.value⟩,
    up.visits + down.visits + neg.visits + coords.visits + coefficients.visits +
      firstBound.visits + secondBound.visits + bound.visits + 8⟩

private theorem pairRun_value (upper lower : Inequality (variables + 1)) :
    (pairRun upper lower).value = combine upper lower := by
  have same (i : Fin variables) :
      ((pairRun upper lower).value.coefficients i) = (combine upper lower).coefficients i := by
    simp only [pairRun, Counted.map_value, Counted.finRange_value]
    have cast : ((List.finRange variables)[i.val]'(by simp)) = i := by simp
    simp only [List.getElem_map, cast, pairEntry, intLookup, pivotRun, Scalar.intNeg,
      Scalar.intMul, Scalar.intAdd, combine, Inequality.pivot]
  have bound : (pairRun upper lower).value.bound = (combine upper lower).bound := rfl
  have ext {a b : Inequality variables} (c : a.coefficients = b.coefficients) (r : a.bound = b.bound) : a = b := by
    cases a
    cases b
    cases c
    cases r
    rfl
  exact ext (funext same) bound

private def dotRun : (variables : Nat) → (Fin variables → Int) → (Fin variables → SignedRatio) → Counted SignedRatio
  | 0, _, _ => ⟨.zero, 1⟩
  | variables + 1, coefficients, values =>
    let a := intLookup coefficients (Fin.last variables)
    let b := values (Fin.last variables)
    let product := Scalar.signedScale a.value b
    let rest := dotRun variables (fun i => coefficients i.castSucc) (fun i => values i.castSucc)
    let next := Scalar.signedAdd product.value rest.value
    ⟨next.value, a.visits + product.visits + rest.visits + next.visits + 14⟩

private theorem dotRun_value (variables : Nat) (coefficients : Fin variables → Int)
    (values : Fin variables → SignedRatio) : (dotRun variables coefficients values).value = dot variables coefficients values := by
  induction variables with
  | zero => rfl
  | succ variables ih => simp only [dotRun, dot, Scalar.signedAdd_value, Scalar.signedScale_value, intLookup, ih]

private def residualRun (row : Inequality (variables + 1)) (values : Fin variables → SignedRatio) :
    Counted SignedRatio :=
  let previous := dotRun variables row.trim.coefficients values
  let diff := Scalar.signedSub row.bound previous.value
  ⟨diff.value, previous.visits + diff.visits + 3⟩

private theorem residualRun_value (row : Inequality (variables + 1)) (values : Fin variables → SignedRatio) :
    (residualRun row values).value = row.residual values := by
  simp only [residualRun, Scalar.signedSub_value, dotRun_value, Inequality.residual]

private def lowerRun (values : Fin variables → SignedRatio) (row : Inequality (variables + 1)) : Counted SignedRatio :=
  let pivot := pivotRun row
  if negative : pivot.value < 0 then
    let residue := residualRun row values
    let opposite := Scalar.signedNeg residue.value
    let reversed := Scalar.intNeg pivot.value
    let divisor := Scalar.signedDivide opposite.value reversed.value.toNat (by
      change 0 < (-pivot.value).toNat
      omega)
    ⟨divisor.value, pivot.visits + residue.visits + opposite.visits + reversed.visits + divisor.visits + 5⟩
  else ⟨.zero, pivot.visits + 2⟩

private theorem lowerRun_value (values : Fin variables → SignedRatio) (row : Inequality (variables + 1)) :
    (lowerRun values row).value = row.lowerValue values := by
  by_cases negative : row.pivot < 0
  · have checked : (pivotRun row).value < 0 := negative
    simp only [lowerRun, dif_pos checked, Inequality.lowerValue, dif_pos negative, residualRun_value,
      Scalar.signedNeg_value, Scalar.signedDivide_value]
    rfl
  · have checked : ¬ (pivotRun row).value < 0 := negative
    simp only [lowerRun, dif_neg checked, Inequality.lowerValue, dif_neg negative]

private def upperRun (values : Fin variables → SignedRatio) (row : Inequality (variables + 1)) : Counted SignedRatio :=
  let pivot := pivotRun row
  if positive : 0 < pivot.value then
    let residue := residualRun row values
    let divided := Scalar.signedDivide residue.value pivot.value.toNat (by omega)
    ⟨divided.value, pivot.visits + residue.visits + divided.visits + 4⟩
  else ⟨.zero, pivot.visits + 2⟩

private theorem upperRun_value (values : Fin variables → SignedRatio) (row : Inequality (variables + 1)) :
    (upperRun values row).value = row.upperValue values := by
  by_cases positive : 0 < row.pivot
  · have checked : 0 < (pivotRun row).value := positive
    simp only [upperRun, dif_pos checked, Inequality.upperValue, dif_pos positive, residualRun_value, Scalar.signedDivide_value]
    rfl
  · have checked : ¬ 0 < (pivotRun row).value := positive
    simp only [upperRun, dif_neg checked, Inequality.upperValue, dif_neg positive]

def twoCoordinateExecution : Execution where
  projectRun := fun _ rows => projectCounted rows pivotRun pairRun
  projectValue := fun _ rows => projectCounted_value rows pivotRun pairRun pivotRun_value pairRun_value
  liftRun := fun _ rows values valid =>
    liftCounted rows values valid pivotRun pivotRun_value (lowerRun values) (upperRun values)
      (lowerRun_value values) (upperRun_value values) Scalar.signedLE Scalar.signedLE_value
  liftValue := fun _ rows values valid =>
    liftCounted_value rows values valid pivotRun pivotRun_value (lowerRun values) (upperRun values)
      (lowerRun_value values) (upperRun_value values) Scalar.signedLE Scalar.signedLE_value

end Thesis.Causality.QualitativeTies.LocalTies
