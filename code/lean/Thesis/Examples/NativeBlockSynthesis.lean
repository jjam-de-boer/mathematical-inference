import Thesis.CausalTransport.NativeBlockMinimax
import Thesis.Examples.NativeProtocolQuotient
import Thesis.Examples.HostSafeMacroSelection

/-!
The one-bit cases exercise the distinct exact verdicts and an attained
nonzero interval-evidence minimax radius. A native two-arm trial then
shows why allowing one held reading changes which fine populations can
share a one-bit macro, despite identical arm marginals.
-/

namespace Thesis.Examples.NativeBlockSynthesis
open Probability Probability.Distros FiniteProbRecord
open Causality Causality.NativeProtocols
open Thesis.Examples.FinitePrior (trialMenu)

abbrev oneBit := Thesis.Examples.HostSafeMacroSelection.signature

def bitTable (bit : Bool) : SharedResponse.Table oneBit := fun _ _ => bit

def bitMenu (actions : Nat) (reuse : Bool) : Menu oneBit actions 2 where
  setting := fun _ => .empty oneBit
  readout := fun _ values => if (show Bool from values (0 : Fin 1)) then 1 else 0
  reuse := fun _ => reuse

def half : SignedRatio := ⟨1,2,by decide⟩

private def bitEvidence (intervals : List (MomentInterval Bool)) : PartialMomentProblem Bool :=
  ⟨[false,true], false, by decide, by decide, intervals⟩

private def oneArm (intervals : List (MomentInterval Bool)) : BlockLedger Bool oneBit 1 2 :=
  ⟨bitEvidence intervals, fun bit _ => if bit then 1 else 0, bitMenu 1 false, 1⟩

private def exactTag (ledger : BlockLedger A oneBit actions 2) (output : ledger.ExactResult) : Nat :=
  match output with
  | .inconsistent _ => 0
  | .disagreement _ _ _ => 1
  | .unrealizable _ _ _ => 2
  | .realized _ _ _ => 3

def fairArm : BlockLedger Bool oneBit 1 2 :=
  oneArm [MomentInterval.exact (eventResponse id) half]

private def impossibleArm : BlockLedger Bool oneBit 1 2 :=
  { fairArm with macroMenu := { fairArm.macroMenu with readout := fun _ _ => 0 } }

private def inconsistentArm : BlockLedger Bool oneBit 1 2 :=
  oneArm [⟨eventResponse id, SignedRatio.one, SignedRatio.zero⟩]

theorem exact_solver_verdicts :
    exactTag fairArm fairArm.synthesizeExact = 3 ∧
    exactTag (oneArm []) (oneArm []).synthesizeExact = 1 ∧
    exactTag impossibleArm impossibleArm.synthesizeExact = 2 ∧
    exactTag inconsistentArm inconsistentArm.synthesizeExact = 0 := by
  decide +kernel

/-- A bit rate between one quarter and three quarters has minimax
one-unit error exactly one quarter on the unconstrained one-bit macro. -/
def intervalArm : BlockLedger Bool oneBit 1 2 :=
  oneArm [⟨eventResponse id, ⟨1,4,by decide⟩, ⟨3,4,by decide⟩⟩]

def computedRadius : Option SignedRatio :=
  match intervalArm.synthesizeMinimax with
  | .inconsistent _ => none
  | .realized _ _ radius _ _ _ => some radius

theorem interval_minimax_radius :
    (computedRadius.map (fun r => decide (SignedRatio.Equiv r ⟨1,4,by decide⟩))) = some true := by
  decide +kernel

open BinaryBow (signature x)

private def trialTable (untreated treated : Bool) : SharedResponse.Table signature :=
  fun child row =>
    if root : child.val = 0 then false
    else
      let childY : child.val = 1 := by
        have bound : child.val < 2 := child.isLt
        omega
      let parents := (SharedResponse.parentWitness signature child).decode row
      if (show Bool from parents x (by simp [signature, x, childY])) then treated else untreated

/-- The fair native arm laws admit the shared-seed coupling that makes
the two potential responses equal, as well as the opposite coupling.
The fine ledger retains all four deterministic response pairs. -/
def nativeTrialEvidence : PartialMomentProblem (SharedResponse.Table signature) where
  cells := [trialTable false false, trialTable false true, trialTable true false, trialTable true true]
  default := trialTable false false
  nonempty := by decide
  distinct := by decide +kernel
  intervals := [0,1].map fun arm => MomentInterval.exact (eventResponse fun table =>
    (trialMenu false).readout arm (SharedResponse.eval signature ((trialMenu false).setting arm).value table) == 1) half

def trialScale (reuse : Bool) : BlockLedger (SharedResponse.Table signature) oneBit 2 2 :=
  BlockLedger.ofNative nativeTrialEvidence (trialMenu reuse).setting (trialMenu reuse).readout (bitMenu 2 reuse) 2

/-- A fair shared latent bit yields either equal or opposite potential
responses. These are actual response-table laws in the declared ledger. -/
def trialPopulationLaw (i : Fin 2) : Distro (SharedResponse.Table signature) :=
  ofWeightedAtoms [(trialTable false (i.val == 1), 1), (trialTable true (i.val == 0), 1)] (by change 0 < 2; decide)

theorem trialPopulation_admitted (reuse : Bool) (i : Fin 2) :
    (trialScale reuse).admits (trialPopulationLaw i) := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  cases reuse <;> rcases two i with rfl | rfl
  all_goals
    refine ⟨?_, ?_⟩
    · intro atom member _
      rcases List.mem_cons.mp member with rfl | rest
      · decide +kernel
      rcases List.mem_cons.mp rest with rfl | impossible
      · decide +kernel
      · exact False.elim (List.not_mem_nil impossible)
    · intro row member
      rcases List.mem_cons.mp member with rfl | rest
      · unfold MomentInterval.LawHolds
        decide +kernel
      rcases List.mem_cons.mp rest with rfl | impossible
      · unfold MomentInterval.LawHolds
        decide +kernel
      · exact False.elim (List.not_mem_nil impossible)

def trialPopulation (i : Fin 2) : ExactModel signature :=
  SharedResponse.model signature (trialPopulationLaw i).record

/-- With both arm settings fresh-only, one native macro reproduces all
observable blocks of every compatible fine law. When a second reading
of the same unit is allowed, the solver produces two compatible fine
laws and a legal probe that separates them. -/
theorem reuse_changes_macro_realizability :
    exactTag (trialScale false) (trialScale false).synthesizeExact = 3 ∧
    exactTag (trialScale true) (trialScale true).synthesizeExact = 1 := by
  decide +kernel

end Thesis.Examples.NativeBlockSynthesis
