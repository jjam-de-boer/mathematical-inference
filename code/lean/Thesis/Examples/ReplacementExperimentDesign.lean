import Thesis.CausalTransport.ReplacementExperimentSelection
import Thesis.Examples.CoupledReplacement

/-!
# Which experiment can decide the fair-bit replacement?

The two ordinary marginal readouts are fair under every compatible
population. Their paired readout observes both bits in one execution
and can settle the change in agreement risk. Different possible exact
paired results give different safety decisions.
-/

namespace Thesis.Examples.ReplacementExperimentDesign

open Probability Probability.Distros Causality
open Causality.CoupledSerialHost Causality.ReplacementExperimentDesign
open Thesis.Examples.CoupledReplacement (setup agreement readFirst readNext marginals inconsistent)

abbrev Registered := Trial Bool Bool Bool Bool Bool Bool Unit 1 1

def first : Registered := ⟨50, 1, (.before, readFirst), none⟩

def next : Registered := ⟨51, 1, (.before, readNext), none⟩

def pair : Registered := ⟨52, 3, (.before, readFirst), some readNext.test⟩

def separate : Menu marginals := ⟨[first, next], by decide⟩

def menu : Menu marginals := ⟨[first, next, pair], by decide⟩

def emptyMenu : Menu marginals := ⟨[], by decide⟩

def tolerance : QProb := ⟨1, 2, by decide⟩

def result := recommend menu tolerance [agreement]

def cost : Option Nat :=
  match result with
  | .cheapest design .. => some (designCost design)
  | _ => none

def trialsUsed : List Nat :=
  match result with
  | .cheapest design .. => design.map Trial.id
  | _ => []

#guard cost == some 3 && trialsUsed == [52]

/-- The certificate for the best cheaper inadequate design carries two
native populations, with agreement changes on opposite sides of tolerance. -/
def separateWitness : Option (SignedRatio × SignedRatio) :=
  match result with
  | .cheapest design _ _ _ diagnose =>
    if cheaper : designCost [first, next] < designCost design then
      let witness := diagnose [first, next] (by
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))) cheaper
      some (witness.safeHost.change agreement, witness.unsafeHost.change witness.violatedTest)
    else none
  | _ => none

#guard match separateWitness with
  | some (safe, fails) => decide (Within tolerance safe ∧ ¬ Within tolerance fails)
  | none => false

def unableWithMarginals : Bool :=
  match recommend separate tolerance [agreement] with
  | .impossible _ => true
  | _ => false

#guard unableWithMarginals

def emptyUnable : Bool :=
  match recommend emptyMenu tolerance [agreement] with
  | .impossible _ => true
  | _ => false

#guard emptyUnable

def alreadySettled : Bool :=
  match recommend emptyMenu .zero [readNext] with
  | .cheapest design .. => design.isEmpty
  | _ => false

#guard alreadySettled

def inconsistentReported : Bool :=
  let invalid : Menu inconsistent := ⟨[pair], by decide⟩
  match recommend invalid tolerance [agreement] with
  | .incompatible _ => true
  | _ => false

#guard inconsistentReported

/-- Probability of prior agreement is 3/4. The flip moves it to 1/4,
so the actual change lies on the included negative tolerance boundary. -/
def atBoundary : Readings [pair] :=
  .cons pair ⟨[((false, false), 3), ((false, true), 1), ((true, false), 1), ((true, true), 3)],
    8, by decide, rfl⟩ .nil

def alwaysAgrees : Readings [pair] :=
  .cons pair ⟨[((false, false), 1), ((true, true), 1)], 2, by decide, rfl⟩ .nil

private theorem pairAllowed : [pair].Sublist menu.trials :=
  .cons _ (.cons _ (.cons_cons _ .slnil))

/-- Feed an exact result through the deciding-design certificate and the
existing replacement feasibility checker. -/
def observedDecision (data : Readings [pair]) : Option (Bool × SignedRatio) :=
  match checkDesign marginals tolerance [agreement] [pair] with
  | .settles _ _ decides =>
    match data.decide menu pairAllowed tolerance [agreement] decides with
    | .safe host .. => some (true, host.change agreement)
    | .fails host .. => some (false, host.change agreement)
    | .inconsistent _ => none
  | _ => none

def boundaryAccepted : Bool :=
  match observedDecision atBoundary with
  | some (true, change) => decide (SignedRatio.Equiv change ⟨-1, 2, by decide⟩)
  | _ => false

def largerLossRejected : Bool :=
  match observedDecision alwaysAgrees with
  | some (false, change) => decide (SignedRatio.Equiv change (.neg .one))
  | _ => false

#guard boundaryAccepted
#guard largerLossRejected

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

end Thesis.Examples.ReplacementExperimentDesign
