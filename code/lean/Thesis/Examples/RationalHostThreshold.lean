import Thesis.Probability.Distros.RationalHostThreshold

/-!
# Exact open and closed precision endpoints

A strict row and a weak row can have the same rational extremum.
Checking the original formula distinguishes those endpoints.
-/

namespace Thesis.Examples.RationalHostThreshold

open Probability Probability.Distros.RationalLinear
open SignedRatio

private def quarter : SignedRatio := ⟨1, 4, by decide⟩

private def interval (strict : Bool) : LinearFormula 1 :=
  [[⟨headRow 0 1 quarter, strict⟩]]

private def reportsQuarter (strict : Bool) : Bool :=
  match unitSupremum (interval strict) with
  | .bounded sharp =>
    decide (Equiv sharp.value quarter) &&
      (decide ((interval strict).Holds (oneValues sharp.value)) == !strict)
  | .empty _ => false

#guard reportsQuarter true
#guard reportsQuarter false

private def firstFailure (strict : Bool) : LinearFormula 1 :=
  [[⟨headRow 0 (-1) (neg quarter), strict⟩]]

private def reportsFirstFailure (strict : Bool) : Bool :=
  match unitInfimum (firstFailure strict) with
  | .bounded sharp =>
    decide (Equiv sharp.value quarter) &&
      (decide ((firstFailure strict).Holds (oneValues sharp.value)) == !strict)
  | .empty _ => false

#guard reportsFirstFailure true
#guard reportsFirstFailure false

end Thesis.Examples.RationalHostThreshold
