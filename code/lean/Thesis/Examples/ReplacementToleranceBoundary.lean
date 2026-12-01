import Thesis.Examples.ReplacementExperimentDesign

/-!
# Single-readout and boundary-only replacement decisions

Prior agreement already determines the fair-bit verdict. With a marked
replacement, the zero-tolerance safe region is confined to the boundary
of the compatible couplings, so the complete two-population check applies.
-/

namespace Thesis.Examples.ReplacementToleranceBoundary

open Probability Probability.Distros Causality
open Causality.CoupledSerialHost Causality.ReplacementExperimentDesign
open Thesis.Examples.CoupledReplacement (setup agreement marginals)
open Thesis.Examples.ReplacementExperimentDesign (Registered tolerance)

/-- A single native readout of whether the original outputs agree. It
does not identify the response cell of an individual unit. -/
def priorAgreement : Registered := ⟨53, 1, (.before, agreement), none⟩

/-- Every compatible population has the same formula for the risk change.
Knowing the probability of prior agreement determines the signed change. -/
theorem priorAgreement_change (host : Host setup) :
    SignedRatio.Equiv (host.change agreement)
      (SignedRatio.sub SignedRatio.one (SignedRatio.scaleInt 2 (host.risk (.before, agreement)).toSignedRatio)) := by
  let law := host.responseLaw
  let before := setup.verdict (.before, agreement)
  let after := setup.verdict (.after, agreement)
  have complement : QProb.Equiv (law.record.probVal after) (law.record.probVal (fun cell => !before cell)) := by
    apply law.record.probVal_congr
    rintro ⟨outside, upstream, downstream⟩
    cases upstream <;> cases downstream <;> rfl
  let a := (host.risk (.before, agreement)).toSignedRatio
  let b := (host.risk (.after, agreement)).toSignedRatio
  have readsBefore := host.risk_eq_responseLaw (.before, agreement)
  have readsAfter := QProb.equiv_trans (host.risk_eq_responseLaw (.after, agreement)) complement
  have balance := QProb.equiv_trans (QProb.add_congr readsBefore readsAfter) (law.probVal_complement_balance before)
  have sum : SignedRatio.Equiv (SignedRatio.add a b) SignedRatio.one :=
    QProb.toSignedRatio_congr balance
  have afterValue : SignedRatio.Equiv b (SignedRatio.sub SignedRatio.one a) :=
    SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.add_sub_cancel_left a b))
      (ratio_sub_congr sum (SignedRatio.equiv_refl a))
  have twice : SignedRatio.Equiv (SignedRatio.scaleInt 2 a) (SignedRatio.add a a) :=
    SignedRatio.equiv_trans (SignedRatio.scaleInt_add_factor 1 1 a)
      (SignedRatio.add_congr (SignedRatio.one_scaleInt a) (SignedRatio.one_scaleInt a))
  change SignedRatio.Equiv (SignedRatio.sub b a) (SignedRatio.sub SignedRatio.one (SignedRatio.scaleInt 2 a))
  exact SignedRatio.equiv_trans (ratio_sub_congr afterValue (SignedRatio.equiv_refl a))
    (SignedRatio.equiv_trans (SignedRatio.add_assoc _ _ _) (SignedRatio.add_congr (SignedRatio.equiv_refl _)
      (SignedRatio.equiv_symm (SignedRatio.equiv_trans (SignedRatio.neg_congr twice) (SignedRatio.neg_add a a)))))

def agreementBoundaryFastPath : Bool :=
  match checkDesign marginals tolerance [agreement] [] with
  | .ambiguous witness =>
    let problem : PairProblem marginals := ⟨tolerance, [agreement], [priorAgreement]⟩
    match problem.checkNativeBoundaries witness.safeHost witness.safeFits witness.safe with
    | .decides _ => true
    | _ => false
  | _ => false

#guard agreementBoundaryFastPath

def agreementDecides : Bool :=
  match checkDesign marginals tolerance [agreement] [priorAgreement] with
  | .settles .. => true
  | _ => false

#guard agreementDecides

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
  match checkDesign markedLedger .zero [markedAgreement] [priorAgreement] with
  | .settles .. => true
  | _ => false

#guard boundaryFallbackDecides

end Thesis.Examples.ReplacementToleranceBoundary
