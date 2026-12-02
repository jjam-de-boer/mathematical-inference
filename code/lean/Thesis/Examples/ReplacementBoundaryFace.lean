import Thesis.Examples.ReplacementToleranceBoundary

/-!
# Replacement safety confined to a face

The marked-replacement example has safe couplings only on the boundary.
The relative-interior checker returns its fallback result, and the
complete two-population check classifies the proposed reading.
-/

namespace Thesis.Examples.ReplacementBoundaryFace

open Probability Causality
open Causality.CoupledSerialHost Causality.ReplacementExperimentDesign
open Thesis.Examples.CoupledReplacement (setup agreement)
open Thesis.Examples.ReplacementToleranceBoundary (priorAgreement)

/-- After replacement the new component visibly marks itself, but still
outputs the same bit as the original. The marked agreement risk changes
from zero to prior agreement. At tolerance zero, only the anticorrelated
boundary can be safe. -/
def markedSetup : Setup Bool Bool Bool Bool Bool Bool Unit :=
  { setup with
    replacement := { Thesis.Examples.PartialAccessReplacement.component false false with
      signal := fun _ => true } }

def markedLedger : Ledger markedSetup 1 1 := ⟨[], by decide⟩

def markedAgreement : Test Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  { agreement with test := fun marked _ _ left right => marked && (left 0 == right 0) }

def boundaryOnly : Bool :=
  match checkDesign markedLedger .zero [markedAgreement] [] with
  | .ambiguous witness =>
    let problem : PairProblem markedLedger := ⟨.zero, [markedAgreement], [priorAgreement]⟩
    match problem.checkNativeBoundaries witness.safeHost witness.safeFits witness.safe with
    | .noInterior _ => true
    | _ => false
  | _ => false

#guard boundaryOnly

def boundaryFallbackDecides : Bool :=
  match checkDesign markedLedger .zero [markedAgreement] [] with
  | .ambiguous witness =>
    match checkAgainstWithTwoPopulationFallback witness [priorAgreement] with
    | .settles .. => true
    | _ => false
  | _ => false

def boundaryDefaultDecides : Bool :=
  match checkDesign markedLedger .zero [markedAgreement] [priorAgreement] with
  | .settles .. => true
  | _ => false

#guard boundaryDefaultDecides

end Thesis.Examples.ReplacementBoundaryFace
