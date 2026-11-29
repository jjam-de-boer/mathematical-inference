import Thesis.CausalTransport.ModeExperimentLedger
import Thesis.Examples.LedgerScaleSelection

/-!
# An epistemic update changes the least sufficient scale

The same two settings are scheduled before and after supported conditioning
on both roots being true. The generative SCM stays fixed. At the initial
belief the second-parent query needs both outcome labels. At the updated
belief a certain conjunction implies a certain second parent, so retaining
AND suffices for that query.
-/

namespace Thesis.Examples.ModeExperimentLedger

open Probability Causality Causality.ExactExperimentLedger
open Causality.CausalAbstractionSynthesis (interventionDecidableEq)
open Thesis.Examples.CausalAbstractionInverse (fine spec bothForced bothTrue)
open Thesis.Examples.LedgerScaleSelection (observedFine parentWorkload)
open Thesis.Examples.CausalAbstractionSynthesis (compactSignature)

def model : ExactModel fine :=
  SharedResponse.model fine (observedFine.map fun state node _ => state node)

def initial : ExtensionalMode fine := ⟨model, model.prior⟩

private def learned : Event model.latent.Assignment :=
  fun unit => bothTrue (model.eval unit)

private theorem learnedPositive : model.prior.EventPositive learned := by decide +kernel

def updated : ExtensionalMode fine :=
  ⟨model, model.prior.conditionOn learned learnedPositive⟩

def schedule : Schedule fine :=
  ⟨[(10, .empty fine), (11, bothForced)], by decide⟩

def plans (ledger : Ledger fine) : List (Plan ledger) :=
  [{ coarse := compactSignature, protocol := spec.toProtocol, cost := 1 },
   { coarse := fine
     protocol :=
       { aggregation := identityAggregation fine
         omega := fun action => if ledger.Recorded action then some action else none
         required := [.empty fine, bothForced] }
     cost := 2 }]

def winner (mode : ExtensionalMode fine) : Option Nat :=
  let ledger := modeLedger mode schedule
  match ledger.compareScales parentWorkload (plans ledger) with
  | .leastCost selected .. => some selected.cost
  | _ => none

#guard winner initial == some 2

#guard winner updated == some 1

end Thesis.Examples.ModeExperimentLedger
