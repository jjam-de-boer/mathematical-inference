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

/-- The declared center is zero and the only original reading is one
half. At that first compatible radius the retained law disagrees with
every candidate. This exercises an open endpoint through the whole
solver, including its compatible original-law witness. -/
private def openEndpoint : HostPrecisionProblem 1 1 1 1 where
  host := {
    original := [headRow 0 1 ⟨1, 2, by decide⟩, headRow 0 (-1) ⟨-1, 2, by decide⟩]
    candidates := [headRow 0 1 zero, headRow 0 (-1) zero]
    installed := []
    oldMap := fun _ _ => 1
    newMap := fun _ _ => 0
    safety := []
    readings := fun _ _ => 1
    retainedRows := [(fun _ => 0, fun _ => 1)] }
  centerRows := [headRow 0 1 zero, headRow 0 (-1) zero]

private def replaysOpenEndpoint : openEndpoint.Threshold → Bool
  | .positive sharp _ (.fails center _ population _ _ _) =>
    decide (Equiv sharp.value ⟨1, 2, by decide⟩) &&
      decide (Equiv (center 0) zero) && decide (Equiv (population 0) ⟨1, 2, by decide⟩)
  | _ => false

#guard replaysOpenEndpoint openEndpoint.threshold
#guard replaysOpenEndpoint openEndpoint.lazyThreshold

end Thesis.Examples.RationalHostThreshold
