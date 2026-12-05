import Thesis.CausalTransport.WholeHostFixedVerdict
import Thesis.CausalTransport.WholeHostSynthesis
import Thesis.Examples.HostMacroCoverage

/-!
Both settings of the fine input have a fair retained outcome. The
joint response can either reuse that bit or flip it at the second
setting. On the macro both fine settings map to observation, so its
two readouts agree on each unit. A paired readout here models a stable
unit under two resettable settings, as declared by the response table.
-/

namespace Thesis.Examples.WholeHostInterventionPair

open Probability Probability.Distros Causality FeedForwardSCM PartialAccessSCM
open CoupledSerialHost WholeHost SharedResponse CausalAbstractionSynthesis
open Thesis.Examples.HostMacroCoverage (fine coarse)
open Thesis.Examples.PartialAccessReplacement (fairBit noOutside)

private def knob : Fin fine.count := ⟨0, by decide⟩
private def outcomeNode : Fin fine.count := ⟨1, by decide⟩
private def macroNode : Fin coarse.count := ⟨0, by decide⟩

def setting (input : Bool) : HardIntervention fine := (HardIntervention.empty fine).set knob input

private def singleUnit : Alphabet Unit :=
  ⟨FiniteWitness.ofList [()] (fun x => by cases x; decide) (by decide), ()⟩

private def face : SerialInterface Bool Bool Unit Bool Bool Bool Unit :=
  ⟨⟨Alphabet.bool, Alphabet.bool, singleUnit.labels, singleUnit.labels, noOutside⟩,
    Alphabet.bool, Alphabet.bool, Alphabet.bool.labels⟩

def agreement : Test Bool Bool Unit Bool Bool Bool Unit 2 1 :=
  ⟨fun _ _ _ i => decide (i.val = 1), fun _ _ _ _ _ => false,
    fun _ _ _ first _ => first 0 == first 1⟩

private def fineTable (flipped bit : Bool) : Table fine :=
  (show Mechanisms fine Bool from fun hidden child parents =>
    if childInput : child = knob then false
    else Bool.xor hidden (flipped && parents knob (by
      apply decide_eq_true
      change 0 < child.val
      have diff : child.val ≠ 0 := fun h => childInput (Fin.ext h)
      omega))).table bit

private def coarseTable (bit : Bool) : Table coarse := fun _ _ => bit

def oldLaw (flipped : Bool) : Distro (TaggedUnit fine Unit) :=
  fairBit.map (fun bit => (fineTable flipped bit, ()))

private def originalModel := taggedModel fine singleUnit.labels (oldLaw false).record

private def exactRead (id : Nat) (action : HardIntervention fine) : ExactExperimentLedger.Experiment fine :=
  ⟨id, action, originalModel.interventionalDist action.value⟩

def original : Base fine Bool Bool Unit Bool Bool Bool Unit 2 1 where
  ledger := ⟨[exactRead 1 (.empty fine), exactRead 2 (setting false), exactRead 3 (setting true)], by decide⟩
  face := face
  upstream := ⟨setting, fun a => a outcomeNode, singleUnit⟩
  downstream := ⟨Unit, Distro.pointMass (), fun _ => false, fun _ _ => false⟩
  downstreamUnits := singleUnit
  outsideDefault := ()
  evidence := []
  uniqueIds := List.nodup_nil

def aggregation : Aggregation fine coarse where
  cluster := fun _ => NodeSet.singleton outcomeNode
  cluster_nonempty _ := ⟨outcomeNode, (NodeSet.singleton_eq_true_iff _ _).mpr rfl⟩
  cluster_disjoint first second distinct := by
    have firstIn : first.val < 1 := first.isLt
    have secondIn : second.val < 1 := second.isLt
    exact False.elim (distinct (Fin.ext (by omega)))
  assignmentMap state := fun _ => state outcomeNode
  coordinate_local _ _ _ agrees := agrees outcomeNode ((NodeSet.singleton_eq_true_iff _ _).mpr rfl)

def protocol : Protocol fine coarse where
  aggregation := aggregation
  omega := fun action =>
    if action = .empty fine ∨ action = setting false ∨ action = setting true then some (.empty coarse) else none
  required := [.empty coarse]

def installed : Installation original coarse where
  port := ⟨fun _ => .empty coarse, fun a => a macroNode, singleUnit⟩
  Link := Bool × Bool
  links := ⟨Alphabet.bool.labels.product Alphabet.bool.labels, (false, false)⟩
  old pair := (fineTable pair.1 pair.2, ())
  new pair := (coarseTable pair.2, ())
  evidence := []
  uniqueIds := List.nodup_nil

def coarseLaw : Distro (TaggedUnit coarse Unit) := fairBit.map (fun bit => (coarseTable bit, ()))

def observationalAgreement : Bool :=
  let agrees := fun action : HardIntervention fine => fine.assignmentEnumeration.all fun state =>
    let event := FiniteProbRecord.singletonEvent state
    let flipped := taggedModel fine singleUnit.labels (oldLaw true).record
    decide (QProb.Equiv (originalModel.interventionalValue action.value event)
      (flipped.interventionalValue action.value event))
  [HardIntervention.empty fine, setting false, setting true].all agrees

def joint (flipped : Bool) : Distro installed.Cell :=
  fairBit.map fun bit => ((), (flipped, bit), ())

def nativeChange (flipped : Bool) : SignedRatio :=
  (installed.replay (installed.project (joint flipped)) coarseLaw (joint flipped)).change agreement

theorem ports : installed.PortsAgree protocol := by
  refine ⟨?_, fun _ _ => rfl⟩
  intro input _
  cases input <;> decide +kernel

#guard decide protocol.Valid
#guard observationalAgreement
#guard decide (SignedRatio.Equiv (nativeChange false) .zero)
#guard decide (SignedRatio.Equiv (nativeChange true) .one)

private instance (row : MomentInterval A) (law : Distro A) : Decidable (row.LawHolds law) := by
  unfold MomentInterval.LawHolds
  infer_instance

theorem joint_fits (flipped : Bool) : installed.FixedFits coarseLaw (joint flipped) := by
  apply (installed.fixedMoments_iff _ _).mp
  cases flipped <;> decide +kernel

theorem native_witness_fits (flipped : Bool) :
    (installed.nativeLedger (installed.project (joint flipped)) coarseLaw).Fits
      (installed.replay (installed.project (joint flipped)) coarseLaw (joint flipped)) :=
  installed.replay_fits _ _ _ (joint_fits flipped) (Distro.SameLaw.refl _)

/-- Zero tolerance forces the flipped links to zero in the safe
subproblem. The full evidence class still contains their violations. -/
def safeLinkCount : Nat := (installed.safeWitnessProblem coarseLaw .zero [agreement]).reduced.cells.length

def unresolvedBySearch : Bool :=
  match installed.checkInstalled coarseLaw .zero [agreement] with
  | .unresolved safe bad =>
    let safeHost := installed.replay (installed.project safe.law) coarseLaw safe.law
    let badHost := installed.replay (installed.project bad.law) coarseLaw bad.law
    decide (SignedRatio.Equiv (safeHost.change agreement) .zero) &&
      decide (¬ Within .zero (badHost.change bad.test))
  | _ => false

#guard safeLinkCount == 2
#guard unresolvedBySearch

end Thesis.Examples.WholeHostInterventionPair
