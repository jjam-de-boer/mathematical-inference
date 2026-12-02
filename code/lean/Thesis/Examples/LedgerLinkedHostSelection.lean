import Thesis.CausalTransport.LedgerLinkedHostSelection
import Thesis.Examples.HostMacroCoverage

/-!
The fine SCM has two visible bits, and the macro preserves the first.
Every compatible original joint law can lift by assigning the installed
upstream unit the same bit as the original. The declared link also
allows disagreement before imposing the paired evidence. A flipped
macro readout preserves its fair one-bit marginal, but fails the
connection between that readout and the fine aggregation.
-/

namespace Thesis.Examples.LedgerLinkedHostSelection

open Probability Probability.Distros
open Causality
open Causality.FeedForwardSCM Causality.CoupledSerialHost
open Causality.HostMacroInstallation.LedgerLinked
open Thesis.Examples.HostMacroCoverage (fine coarse fineModel macroModel evidence evidence_source plan workload)
open Thesis.Examples.CoupledReplacement (serialFace readFirst agreement)
open Thesis.Examples.PartialAccessReplacement (fairBit component)

def family : Family evidence :=
  ⟨1, by decide, fun _ => fineModel, fun _ => evidence_source⟩

def original : Original family Bool Bool Bool Bool Bool Bool Unit 1 1 where
  face := serialFace
  setting := fun _ => .empty fine
  readout := fun state => state ⟨0, by decide⟩
  signal := fun _ _ => false
  originalDefault := fun _ _ => false
  downstream := component false false
  downstreamUnits := Alphabet.bool
  outsideDefault := ()
  evidence := []
  uniqueIds := by decide

private def pairedReading (id : Nat) (agrees : Bool) : Entry (Run Bool Bool Bool Bool Bool Bool Unit 1 1) :=
  ⟨id, .paired (.before, readFirst) (.after, readFirst),
    fairBit.record.map fun bit => (bit, if agrees then bit else !bit)⟩

private def makeLink (constraints : List (Entry (Run Bool Bool Bool Bool Bool Bool Unit 1 1)))
    (uniqueIds : (constraints.map Entry.id).Nodup) (i : Fin family.size) : Link original i macroModel where
  Carrier := Bool × Bool
  alphabet := ⟨Alphabet.bool.labels.product Alphabet.bool.labels, (false, false)⟩
  oldUnit pair _ := pair.1
  newUnit pair _ := pair.2
  constraints := constraints
  uniqueIds := uniqueIds

private def kept (state : coarse.Assignment) : Bool := state ⟨0, by decide⟩

private def flippedLink (i : Fin family.size) : Link original i macroModel where
  Carrier := Bool
  alphabet := Alphabet.bool
  oldUnit bit _ := bit
  newUnit bit _ := bit
  constraints := []
  uniqueIds := by decide

def candidate (flip : Bool) (cost : Nat) : Candidate original where
  plan := plan cost
  model := macroModel
  setting := some fun _ => .empty coarse
  readout := fun state => if flip then !kept state else kept state
  signal := fun _ _ => false
  link := if flip then flippedLink else makeLink [pairedReading 70 true] (by decide)

def before : Causality.HostMacroInstallation.Baseline Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  original.baseline ⟨0, by decide⟩

/-- The legacy selector judges the fair marginal unchanged even when
the macro readout does not commute with the aggregation. -/
def legacyAllowsFlippedReadout : Bool :=
  match Causality.HostMacroInstallation.select evidence before workload .zero [readFirst]
      [(candidate true 1).at (fun _ => .empty coarse) ⟨0, by decide⟩] true with
  | .leastCost .. => true
  | _ => false

def connectedRejectsFlippedReadout : Bool :=
  let wrong := candidate true 1
  match select original workload .zero [readFirst] [wrong] with
  | .noChoice _ reason =>
    match reason wrong (List.mem_cons_self ..) with
    | .readoutMismatch _ => true
    | _ => false
  | _ => false

def choosesCoveredCollapse : Bool :=
  match select original workload .zero [agreement] [candidate true 1, candidate false 2] with
  | .leastCost winner _ qualified .. =>
    match declared : winner.setting, before.ledger.checkReplacement .zero [] with
    | some setting, .safe host fits .. =>
      let member : Fin family.size := ⟨0, by decide⟩
      let install := (winner.at setting member).install
      let extension := (qualified.connection declared).lift member host fits
      let projected := install.project extension.val
      let upstreamAgrees : Event install.setup.Cell := fun cell =>
        install.setup.verdict (.before, readFirst) cell == install.setup.verdict (.after, readFirst) cell
      winner.plan.cost == 2 && decide (winner.plan.coarse.count < fine.count) &&
        decide (QProb.Equiv (extension.val.responseLaw.record.probVal upstreamAgrees) .one) &&
        decide (QProb.Equiv (projected.risk (.before, agreement)) (host.risk (.before, agreement)))
    | _, _ => false
  | _ => false

def withoutPair : Candidate original :=
  { candidate false 2 with link := makeLink [] (by decide) }

#guard legacyAllowsFlippedReadout
#guard connectedRejectsFlippedReadout

end Thesis.Examples.LedgerLinkedHostSelection
