import Thesis.CausalTransport.HostSafeMacroSelection
import Thesis.Examples.CoupledReplacement

/-!
# A covered collapse of a two-variable subsystem

The original component executes the fine two-node SCM used to generate
the recorded law. The coarse SCM preserves the first bit and discards
its negated copy. Both installations use the same linked latent coin.
An extra marginal observation is compatible with every original joint
law. Requiring prior agreement with the downstream coin, on the other
hand, drops original couplings even though installed populations exist.
-/

namespace Thesis.Examples.HostMacroCoverage

open Probability Probability.Distros Causality FeedForwardSCM PartialAccessSCM
open Causality.CoupledSerialHost Causality.HostMacroInstallation
open Causality.CausalScaleSelection Causality.ExactExperimentLedger
open Causality.CausalAbstractionSynthesis (Aggregation interventionDecidableEq)
open Thesis.Examples.CoupledReplacement (serialFace agreement readFirst)
open Thesis.Examples.PartialAccessReplacement (fairBit component)

def fine : ObservedSignature :=
  signature (fun _ : Fin 2 => Bool) (fun _ => Alphabet.bool)

def coarse : ObservedSignature :=
  signature (fun _ : Fin 1 => Bool) (fun _ => Alphabet.bool)

private def firstFine : Fin fine.count := ⟨0, by decide⟩
private def firstCoarse : Fin coarse.count := ⟨0, by decide⟩

private def bitRoot (S : ObservedSignature) : LatentExtension S where
  count := 1
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> simp
  valueDecidableEq := fun _ => inferInstance
  incident := fun _ _ => true

private def coinModel (S : ObservedSignature) (read : (i : Fin S.count) → Bool → S.Value i) :
    ExactModel S where
  latent := bitRoot S
  factor := fun _ => fairBit.record
  prior := fairBit.record.map (fun bit _ => bit)
  product_law := by
    intro events
    simpa [bitRoot, LatentExtension.rectangularEvent, FiniteProduct.rectangularEvent,
      FiniteProduct.qProduct, QProb.mul, QProb.one, QProb.Equiv] using
      (fairBit.record.map_probVal (fun bit _ => bit) ((bitRoot S).rectangularEvent events))
  mechanism := fun child _ latents => read child (latents ⟨0, Nat.zero_lt_one⟩ rfl)

def fineModel : ExactModel fine :=
  coinModel fine (fun i bit => if i.val = 0 then bit else !bit)

def macroModel : ExactModel coarse := coinModel coarse (fun _ bit => bit)

def evidence : ExactExperimentLedger.Ledger fine :=
  ⟨[⟨60, .empty fine, fineModel.interventionalDist (HardIntervention.empty fine).value⟩], by decide⟩

theorem evidence_source : evidence.Fits fineModel := by
  intro entry listed event
  have equal := List.mem_singleton.mp listed
  subst entry
  exact QProb.equiv_refl _

def aggregation : Aggregation fine coarse where
  cluster := fun _ => NodeSet.singleton firstFine
  cluster_nonempty _ := ⟨firstFine, (NodeSet.singleton_eq_true_iff _ _).mpr rfl⟩
  cluster_disjoint first second distinct := by
    have firstIn : first.val < 1 := first.isLt
    have secondIn : second.val < 1 := second.isLt
    exact False.elim (distinct (Fin.ext (by omega)))
  assignmentMap state := fun _ => state firstFine
  coordinate_local _ _ _ agrees := agrees firstFine ((NodeSet.singleton_eq_true_iff _ _).mpr rfl)

def plan (cost : Nat) : ExactExperimentLedger.Plan evidence where
  coarse := coarse
  protocol :=
    { aggregation := aggregation
      omega := fun action => if action = .empty fine then some (.empty coarse) else none
      required := [.empty coarse] }
  cost := cost

def workload : Workload fine :=
  ⟨[.empty fine], [.event (.intervention (.empty fine) (fun state => state firstFine)) .zero]⟩

def baseline : Baseline Bool Bool Bool Bool Bool Bool Unit 1 1 where
  face := serialFace
  original := Component.ofModel fineModel (fun _ => false) (fun _ => .empty fine) (fun state => state firstFine)
  downstream := component false false
  originalUnits :=
    ⟨FiniteProduct.finiteWitness fineModel.latent.count fineModel.latent.Value fineModel.latent.valueEnumeration
      fineModel.latent.value_complete fineModel.latent.valueDecidableEq, fun _ => false⟩
  downstreamUnits := Alphabet.bool
  outsideDefault := ()
  evidence := []
  uniqueIds := by decide

def installed (restricted : Bool) : Installation baseline coarse where
  model := macroModel
  signal := fun _ => false
  setting := fun _ => .empty coarse
  readout := fun state => state firstCoarse
  Link := Bool
  links := Alphabet.bool
  oldUnit := fun bit _ => bit
  newUnit := fun bit _ => bit
  constraints := if restricted then
    [⟨61, .single (.before, agreement), ⟨[(true, 1)], 1, by decide, rfl⟩⟩]
  else [⟨62, .single (.after, readFirst), fairBit.record⟩]
  uniqueIds := by cases restricted <;> decide

def full : Choice evidence baseline := ⟨plan 2, installed false, none⟩
def restricted : Choice evidence baseline := ⟨plan 1, installed true, none⟩

def selected : Selection evidence baseline workload .zero [agreement] [restricted, full] true :=
  select evidence baseline workload .zero [agreement] [restricted, full] true

def cost : Option Nat :=
  match selected with
  | .leastCost winner .. => some winner.plan.cost
  | _ => none


def negativeJointFeasible : Bool :=
  match (installed true).ledger.checkReplacement .zero [] with
  | .safe .. => true
  | _ => false


/-- Evaluating the returned original population in the native baseline
reveals a prior agreement law outside the restricted installation. -/
def excludedPriorAgreement : Option QProb :=
  match selected with
  | .leastCost winner _ _ _ diagnose =>
    if lower : restricted.plan.cost < winner.plan.cost then
      match diagnose restricted (List.mem_cons_self ..) lower with
      | .uncovered failure => some (failure.original.risk (.before, agreement))
      | _ => none
    else none
  | _ => none


end Thesis.Examples.HostMacroCoverage

open Thesis Probability Causality.CoupledSerialHost
open Thesis.Examples.HostMacroCoverage

def main (args : List String) : IO Unit := do
  let step := args.headD "coverage"
  let err ← IO.getStderr
  err.putStrLn s!"Checking {step}"
  err.flush
  let started ← IO.monoMsNow
  let success : Bool := match step with
    | "projection" => decide ((installed false).projectedRows.length > 0)
    | "coverage" => match (installed false).checkCoverage with
      | .covered .. => true
      | _ => false
    | "restricted" => match (installed true).checkCoverage with
      | .fails .. => true
      | _ => false
    | "fine" => match evidence.check with
      | .feasible .. => true
      | _ => false
    | "feasible" => negativeJointFeasible
    | _ => cost == some 2
  let finished ← IO.monoMsNow
  err.putStrLn s!"Result {success} in {finished - started} ms"
  err.flush
  unless success do throw (IO.userError "Unexpected result")
