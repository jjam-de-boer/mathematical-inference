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

end Thesis.Examples.ReplacementExperimentDesign
