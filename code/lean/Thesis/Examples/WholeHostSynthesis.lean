import Thesis.CausalTransport.WholeHostSynthesis
import Thesis.CausalTransport.WholeHostFixedVerdict
import Thesis.Examples.CoupledReplacement

/-!
The fine signature records a fair bit and a trivial second variable.
The macro keeps the bit. The evidence says nothing about whether the
exposed tag agrees with that bit on an individual unit. There are
compatible hosts with agreement zero and one. The link keeps the bit
and allows changing the tag when the bit is true. Universal safety at
tolerance one half is possible; at tolerance zero it is impossible.
-/

namespace Thesis.Examples.WholeHostSynthesis

open Probability Probability.Distros Causality
open FeedForwardSCM CoupledSerialHost WholeHost SharedResponse CausalAbstractionSynthesis
open Thesis.Examples.CoupledReplacement (serialFace)
open Thesis.Examples.PartialAccessReplacement (fairBit)

private def unitAlphabet : Alphabet Unit :=
  ⟨FiniteWitness.ofList [()] (by intro x; cases x; decide) (by decide), ()⟩

private def fineType : Fin 2 → Type := Fin.cases Bool (fun _ => Unit)

private def fineAlphabet : (i : Fin 2) → Alphabet (fineType i) :=
  Fin.cases (motive := fun i => Alphabet (fineType i)) Alphabet.bool (fun _ => unitAlphabet)

def fine : ObservedSignature := signature fineType fineAlphabet

def coarse : ObservedSignature := signature (fun _ : Fin 1 => Bool) (fun _ => Alphabet.bool)

private def firstFine : Fin fine.count := ⟨0, by decide⟩

private def firstCoarse : Fin coarse.count := ⟨0, by decide⟩

private def fineAssignment (bit : Bool) : fine.Assignment :=
  Fin.cases (motive := fineType) bit (fun _ => ())

private def originalTable (bit : Bool) : Table fine := fun child _ => fineAssignment bit child

private def targetTable (bit : Bool) : Table coarse := fun _ _ => bit

def ledger : ExactExperimentLedger.Ledger fine :=
  ⟨[⟨1, .empty fine, fairBit.record.map fineAssignment⟩], by decide⟩

def aggregation : Aggregation fine coarse where
  cluster := fun _ => NodeSet.singleton firstFine
  cluster_nonempty _ := ⟨firstFine, (NodeSet.singleton_eq_true_iff _ _).mpr rfl⟩
  cluster_disjoint first second distinct := by
    have firstIn : first.val < 1 := first.isLt
    have secondIn : second.val < 1 := second.isLt
    exact False.elim (distinct (Fin.ext (by omega)))
  assignmentMap state := fun _ => state firstFine
  coordinate_local _ _ _ agrees := agrees firstFine ((NodeSet.singleton_eq_true_iff _ _).mpr rfl)

def protocol : Protocol fine coarse where
  aggregation := aggregation
  omega := fun action => if action = .empty fine then some (.empty coarse) else none
  required := [.empty coarse]

def agreement : Test Bool Bool Bool Bool Bool Bool Unit 1 1 where
  firstRoute _ _ _ _ := false
  nextRoute _ _ _ _ _ := false
  test tag _ _ first _ := tag == first 0

def original (knownAgreement : Option Bool := none) : Base fine Bool Bool Bool Bool Bool Bool Unit 1 1 where
  ledger := ledger
  face := serialFace
  upstream := ⟨fun _ => .empty fine, fun assignment => assignment firstFine, Alphabet.bool⟩
  downstream := ⟨Unit, Distro.pointMass (), fun _ => false, fun _ _ => false⟩
  downstreamUnits := unitAlphabet
  outsideDefault := ()
  evidence := match knownAgreement with
    | none => []
    | some agrees => [⟨2, .single agreement,
        fun result => ProbabilityBand.exact (if (show Bool from result) == agrees then .one else .zero)⟩]
  uniqueIds := by cases knownAgreement <;> simp

def install (knownAgreement : Option Bool := none) : Installation (original knownAgreement) coarse where
  port := ⟨fun _ => .empty coarse, fun assignment => assignment firstCoarse, Alphabet.bool⟩
  Link := Fin 6
  links := ⟨FiniteWitness.ofList (List.finRange 6) (fun x => List.mem_finRange x) (by decide), ⟨0, by decide⟩⟩
  old link := (originalTable (decide (2 ≤ link.val)), decide (link.val % 2 = 1))
  new link := (targetTable (decide (2 ≤ link.val)), decide (4 ≤ link.val))
  evidence := []
  uniqueIds := by cases knownAgreement <;> simp [original]

private def alwaysAgrees : Distro (TaggedUnit coarse Bool) := fairBit.map (fun bit => (targetTable bit, bit))

def reference (agrees : Bool) : Distro (original none).Cell :=
  fairBit.map fun bit => ((), (originalTable bit, if agrees then bit else !bit), ())

def sameObservations : Bool :=
  let retained := (original none).coarseRead protocol (.empty fine)
  let measures := ((reference true).map retained, (reference false).map retained)
  (coarse.assignmentEnumeration.all fun state => decide (QProb.Equiv (measures.1.pmf state) (measures.2.pmf state))) &&
    decide (QProb.Equiv ((reference true).record.probVal ((original none).verdict agreement)) .one ∧
      QProb.Equiv ((reference false).record.probVal ((original none).verdict agreement)) .zero)

def fixedForOneModel : Bool :=
  match (install (some true)).checkFixed alwaysAgrees .zero [agreement] with
  | .certified _ => true
  | _ => false

def wholeClassViolation : Option SignedRatio :=
  let candidate := install none
  match candidate.checkFixed alwaysAgrees ⟨1, 2, by decide⟩ [agreement] with
  | .violation failure =>
    some ((candidate.replay (candidate.project failure.law) alwaysAgrees failure.law).change failure.test)
  | _ => none

def result (tolerance : QProb) := (install none).synthesize protocol tolerance [agreement]

def robustAtHalf : Bool :=
  match result ⟨1, 2, by decide⟩ with
  | .synthesized found =>
    decide (QProb.Equiv (found.model.interventionalValue (HardIntervention.empty coarse).value
      (fun state => state firstCoarse)) ⟨1, 2, by decide⟩)
  | _ => false

def nativeLiftPasses : Bool :=
  let tolerance : QProb := ⟨1, 2, by decide⟩
  match result tolerance with
  | .synthesized found =>
    let lifted := found.liftNative found.retained.reference found.retained.compatible
    decide (Within tolerance (lifted.val.change agreement))
  | _ => false

def impossibleAtZero : Bool :=
  match result .zero with
  | .impossible .. => true
  | _ => false

private def withFineBands (bands : fine.Assignment → ProbabilityBand) :
    Base fine Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  { original none with
    ledger := ⟨[], by decide⟩
    fineBands := [⟨.empty fine, bands⟩] }

def intervalRetainedUndetermined : Bool :=
  let base := withFineBands (fun _ => ⟨.zero, .one, by decide⟩)
  match base.checkRetained protocol with
  | .undetermined .. => true
  | _ => false

def degenerateRetained : Bool :=
  let base := withFineBands (ProbabilityBand.exactBands (assignmentLabels fine) (fairBit.record.map fineAssignment))
  match base.checkRetained protocol with
  | .entailed _ => true
  | _ => false

#guard sameObservations
#guard fixedForOneModel
#guard match wholeClassViolation with
  | some gap => decide (¬ Within ⟨1, 2, by decide⟩ gap)
  | none => false
#guard robustAtHalf
#guard nativeLiftPasses
#guard impossibleAtZero
#guard intervalRetainedUndetermined
#guard degenerateRetained

/-- Restrict replacement to two actual links. They admit the original
population with agreement one and exclude the original population with
agreement zero. The surviving installations still pass the test. -/
def uncoveredInstall : Installation (original none) coarse where
  port := (install none).port
  Link := Bool
  links := Alphabet.bool
  old bit := (originalTable bit, bit)
  new bit := (targetTable bit, bit)
  evidence := []
  uniqueIds := List.nodup_nil

def uncoveredButSafe : Bool :=
  let assessment := uncoveredInstall.assessFixed alwaysAgrees .zero [agreement]
  match assessment.coverage, assessment.verdict with
  | .uncovered old, .safe admitted _ =>
    let host := uncoveredInstall.replay (uncoveredInstall.project admitted.law) alwaysAgrees admitted.law
    decide (Within .zero (host.change agreement)) &&
      decide (¬ QProb.Equiv (old.old.record.probVal ((original none).verdict agreement)) .one)
  | _, _ => false

#guard uncoveredButSafe

/-- Two links assign the new true output an impossible tag under this
fixed macro. The reduced verdict retains the other four link cells. -/
def retainedLinkCells : Nat := ((install none).fixedProblem alwaysAgrees).reduced.cells.length

#guard retainedLinkCells == 4

end Thesis.Examples.WholeHostSynthesis
