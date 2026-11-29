import Thesis.CausalTransport.LedgerMacroRealization
import Thesis.Causality.FeedForwardSCM
import Thesis.Examples.CausalAbstractionInverse

/-!
# Retaining both bits does not validate a proposed edge deletion

A fair first bit has a copying child. Keeping both coordinates is enough
to answer the marginal query with either protocol. Only the directed
coarse signature can generate the observational and intervention laws.
-/

namespace Thesis.Examples.LedgerMacroRealization

open Probability Causality Causality.ExactExperimentLedger Causality.CausalScaleSelection
open Causality.CausalAbstractionSynthesis (Aggregation interventionDecidableEq)
open Causality.FeedForwardSCM (Alphabet)

def edgeless : ObservedSignature := Thesis.Examples.CausalAbstractionInverse.fine

def copySignature : ObservedSignature :=
  FeedForwardSCM.signature (fun _ : Fin 2 => Bool) (fun _ => Alphabet.bool)

def forceFirst : HardIntervention copySignature :=
  (HardIntervention.empty copySignature).set (0 : Fin 2) false

def coarseForceFirst : HardIntervention edgeless :=
  (HardIntervention.empty edgeless).set (0 : Fin 2) false

def observed : FiniteProbRecord copySignature.Assignment :=
  ⟨[(fun _ => false, 1), (fun _ => true, 1)], 2, by decide, rfl⟩

def forced : FiniteProbRecord copySignature.Assignment :=
  ⟨[(fun _ => false, 1)], 1, by decide, rfl⟩

def ledger : Ledger copySignature :=
  ⟨[⟨20, .empty copySignature, observed⟩, ⟨21, forceFirst, forced⟩], by decide⟩

/-- The variable types agree, though the directed signatures differ. -/
def retainBits : Aggregation copySignature edgeless where
  cluster := NodeSet.singleton
  cluster_nonempty i := ⟨i, (NodeSet.singleton_eq_true_iff _ _).mpr rfl⟩
  cluster_disjoint _ _ different := NodeSet.disjoint_singletons_of_ne different
  assignmentMap state := state
  coordinate_local node _ _ agrees := agrees node ((NodeSet.singleton_eq_true_iff _ _).mpr rfl)

def cheap : Plan ledger where
  coarse := edgeless
  protocol :=
    { aggregation := retainBits
      omega := fun action => if action = .empty copySignature then some (.empty edgeless)
        else if action = forceFirst then some coarseForceFirst else none
      required := [.empty edgeless, coarseForceFirst] }
  cost := 1

def copy : Plan ledger where
  coarse := copySignature
  protocol :=
    { aggregation := identityAggregation copySignature
      omega := fun action => if ledger.Recorded action then some action else none
      required := [.empty copySignature, forceFirst] }
  cost := 2

def plans : List (Plan ledger) := [cheap, copy]

def workload : Workload copySignature :=
  ⟨[.empty copySignature, forceFirst],
    [.event (.intervention (.empty copySignature) (fun state => state (1 : Fin 2))) .zero]⟩

def evidenceWinnerCost : Option Nat :=
  match ledger.compareScales workload plans with
  | .leastCost winner .. => some winner.cost
  | _ => none

#guard evidenceWinnerCost == some 1

def realizableWinner : RealizableComparison ledger workload plans :=
  ledger.compareRealizableScales workload plans

def macroWinnerCost : Option Nat :=
  match realizableWinner with
  | .leastCost winner .. => some winner.cost
  | _ => none

#guard macroWinnerCost == some 2

/-- Request the cheaper candidate's certified failure through the
selection result, so this regression also checks the diagnostic path. -/
def cheaperRefuted : Bool :=
  match realizableWinner with
  | .leastCost winner _ _ _ _ _ _ diagnose =>
    if cheaper : cheap.cost < winner.cost then
      match diagnose cheap (List.mem_cons_self ..) cheaper with
      | .macroInfeasible _ => true
      | _ => false
    else false
  | _ => false

#guard cheaperRefuted

/-- Run the synthesized model on every retained joint law, including
the interventional law that ruled out the edgeless graph. -/
def macroExecutes : Bool :=
  match realizableWinner with
  | .leastCost winner _ _ witness .. =>
    winner.origins.map (·.original.id) == [20, 21] &&
      winner.specification.measurements.all fun measurement =>
        winner.coarse.assignmentEnumeration.all fun state =>
          let event := FiniteProbRecord.singletonEvent state
          decide (QProb.Equiv (witness.model.interventionalValue measurement.action.value event)
            (measurement.law.probVal event))
  | _ => false

#guard macroExecutes

end Thesis.Examples.LedgerMacroRealization
