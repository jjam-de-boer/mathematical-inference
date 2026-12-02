import Thesis.Examples.ReplacementBoundaryFace

/-!
Run both algorithms on the same ledger, safety suite, trial and safe
anchor. A prior agreement reading decides safety on the marked host.
An upstream marginal cannot distinguish the anticorrelated safe law
from other compatible laws.
-/

namespace Thesis.Examples.ReplacementProperFace

open Probability Probability.Distros
open Causality.CoupledSerialHost Causality.ReplacementExperimentDesign
open Thesis.Examples.CoupledReplacement (readFirst)
open Thesis.Examples.ReplacementToleranceBoundary (priorAgreement)
open Thesis.Examples.ReplacementBoundaryFace (markedLedger markedAgreement)

def marginal : Thesis.Examples.ReplacementExperimentDesign.Registered :=
  ⟨67, 1, (.before, readFirst), none⟩

def trials (deciding : Bool) : List Thesis.Examples.ReplacementExperimentDesign.Registered :=
  [if deciding then priorAgreement else marginal]

def baseline := checkDesign markedLedger .zero [markedAgreement] []

def properFaceAccepts (deciding : Bool) : Bool :=
  match baseline with
  | .ambiguous witness =>
    let pair : PairProblem markedLedger := ⟨.zero, [markedAgreement], trials deciding⟩
    match pair.checkNativeProperFace witness.safeHost witness.safeFits witness.safe with
    | .decides _ => deciding
    | .crossesFace counterexample =>
      !deciding && decide (¬ Within .zero (counterexample.unsafeHost.change counterexample.violatedTest))
    | .crossesTolerance _ => false
  | _ => false

def twoPopulationsAccepts (deciding : Bool) : Bool :=
  match baseline with
  | .ambiguous witness =>
    let pair : PairProblem markedLedger := ⟨.zero, [markedAgreement], trials deciding⟩
    match checkTwoPopulations pair witness.safeHost witness.safeFits witness.safe with
    | .settles .. => deciding
    | .ambiguous counterexample =>
      !deciding && decide (¬ Within .zero (counterexample.unsafeHost.change counterexample.violatedTest))
    | .incompatible _ => false
  | _ => false

#guard properFaceAccepts true
#guard properFaceAccepts false

end Thesis.Examples.ReplacementProperFace
