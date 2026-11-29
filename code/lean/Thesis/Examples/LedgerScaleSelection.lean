import Thesis.CausalTransport.LedgerScaleSelection
import Thesis.Examples.CausalScaleSelection

/-!
# Two resolutions of the same experiment record

The fine records count four equally likely assignments in observation and
one assignment when both parents are forced true. A candidate can retain
both labels or retain only their conjunction. Both use the very same two
experiment IDs and each costs its number of retained coordinates.
-/

namespace Thesis.Examples.LedgerScaleSelection

open Probability Causality Causality.CausalAbstractionInverse Causality.CausalScaleSelection
open Causality.ExactExperimentLedger
open Causality.CausalAbstractionSynthesis (interventionDecidableEq)
open Thesis.Examples.CausalAbstractionInverse (fine bothTrue bothForced spec observedBothTrue)
open Thesis.Examples.CausalScaleSelection (forceFirst secondRoot)
open Thesis.Examples.CausalAbstractionSynthesis (compactSignature)

def observedFine : FiniteProbRecord fine.Assignment where
  atoms := fine.assignmentEnumeration.map (fun state => (state, 1))
  den := 4
  den_pos := by decide
  total_mass := rfl

def forcedFine : FiniteProbRecord fine.Assignment where
  atoms := [(fun _ => true, 1)]
  den := 1
  den_pos := by decide
  total_mass := rfl

def commonLedger : Ledger fine where
  experiments := [⟨10, .empty fine, observedFine⟩, ⟨11, bothForced, forcedFine⟩]
  uniqueIds := by decide

def separate : Plan commonLedger where
  coarse := fine
  protocol :=
    { aggregation := identityAggregation fine
      omega := fun action => if commonLedger.Recorded action then some action else none
      required := [.empty fine, bothForced] }
  cost := fine.count

def merge : Plan commonLedger where
  coarse := compactSignature
  protocol := spec.toProtocol
  cost := compactSignature.count

def plans : List (Plan commonLedger) := [merge, separate]

def jointWorkload : Workload fine :=
  ⟨[.empty fine, bothForced], [.event observedBothTrue .zero]⟩

def parentWorkload : Workload fine :=
  ⟨[.empty fine, bothForced], [.event secondRoot .zero]⟩

def winningCost (workload : Workload fine) : Option Nat :=
  match commonLedger.compareScales workload plans with
  | .leastCost winner .. => some winner.cost
  | _ => none

#guard winningCost jointWorkload == some 1

#guard winningCost parentWorkload == some 2

/-- The same coarse information suffices for the conjunction. Keeping
both original outcomes is necessary among the two candidates to
point-identify the second parent's ordinary probability. -/
def losingMergeWidth : Option (SignedRatio × SignedRatio) :=
  match commonLedger.compareScales parentWorkload plans with
  | .leastCost winner _ _ _ _ _ _ diagnose =>
    if cheaper : merge.cost < winner.cost then
      match diagnose merge (List.mem_cons_self ..) cheaper with
      | .workloadFailure (.query _ _ (.tooWide lower upper) _) => some (lower, upper)
      | _ => none
    else none
  | _ => none

#guard match losingMergeWidth with
  | some (lower, upper) =>
    decide (SignedRatio.Equiv lower ⟨1, 4, by decide⟩ ∧ SignedRatio.Equiv upper .one)
  | none => false

#guard match commonLedger.compareScales parentWorkload plans with
  | .leastCost winner .. => winner.origins.map (·.original.id) == [10, 11]
  | _ => false

def splitParentAnswer : Bool :=
  match separate.specification.solveQuery secondRoot with
  | .point _ sharp _ => decide (SignedRatio.Equiv sharp.lower ⟨1, 2, by decide⟩)
  | _ => false

#guard splitParentAnswer

/-- At the actual experiment forcing the first parent, the second parent
is still fair. The mapped lamp probability is one half, unlike the
observation experiment's one quarter. -/
def firstForcedFine : FiniteProbRecord fine.Assignment where
  atoms := [(fun i => i.val == 0, 1), (fun _ => true, 1)]
  den := 2
  den_pos := by decide
  total_mass := rfl

def withSeparateSetting : Ledger fine where
  experiments := commonLedger.experiments ++ [⟨12, forceFirst, firstForcedFine⟩]
  uniqueIds := by decide

def identifySettings (ledger : Ledger fine) : Plan ledger where
  coarse := compactSignature
  protocol :=
    { spec.toProtocol with
      omega := fun action => if action = forceFirst then some (.empty compactSignature)
        else spec.omega action }
  cost := 1

#guard match withSeparateSetting.check with
  | .feasible .. => true
  | .incompatible _ => false

def coalescenceRejected : Bool :=
  match (identifySettings withSeparateSetting).derive with
  | .conflict _ => true
  | _ => false

#guard coalescenceRejected

def unjustifiedSettingRejected : Bool :=
  match (identifySettings commonLedger).derive with
  | .unrecorded .. => true
  | _ => false

#guard unjustifiedSettingRejected

end Thesis.Examples.LedgerScaleSelection
