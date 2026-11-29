import Thesis.CausalTransport.HostSafeMacroSelection
import Thesis.Examples.CoupledReplacement

/-!
# Choosing an executable macro in the original host

Two one-bit macros are observationally fair and use the very same
latent bit. One implements the flip and the other keeps the bit.
Their measured laws do not determine whether comparing their output
to the fixed downstream bit preserves the host's agreement risk.
-/

namespace Thesis.Examples.HostSafeMacroSelection

open Probability Probability.Distros Causality Causality.FeedForwardSCM
open Causality.HostMacroInstallation Causality.CoupledSerialHost
open Causality.CausalScaleSelection
open Causality.CausalAbstractionSynthesis (interventionDecidableEq)
open Thesis.Examples.CoupledReplacement (agreement serialFace)
open Thesis.Examples.PartialAccessReplacement (component fairBit)

def signature : ObservedSignature :=
  FeedForwardSCM.signature (fun _ : Fin 1 => Bool) (fun _ => Alphabet.bool)

private def rawTable (bit : Bool) : SharedResponse.Table signature := fun _ _ => bit

private def rawModel : ExactModel signature :=
  SharedResponse.model signature (fairBit.record.map rawTable)

def coarseModel (flip : Bool) : ExactModel signature :=
  { rawModel with mechanism := fun node parents unit => Bool.xor (rawModel.mechanism node parents unit) flip }

def ledger : ExactExperimentLedger.Ledger signature :=
  ⟨[⟨40, .empty signature, fairBit.record.map fun bit _ => bit⟩], by decide⟩

def plan (cost : Nat) : ExactExperimentLedger.Plan ledger where
  coarse := signature
  protocol :=
    { aggregation := ExactExperimentLedger.identityAggregation signature
      omega := fun intervention => if ledger.Recorded intervention then some intervention else none
      required := [.empty signature] }
  cost := cost

def workload : Workload signature :=
  ⟨[.empty signature],
    [.event (.intervention (.empty signature) (fun state => state (0 : Fin 1))) .zero]⟩

def baseline : Baseline Bool Bool Bool Bool Bool Bool Unit 1 1 where
  face := serialFace
  original := component false false
  downstream := component false false
  originalUnits := Alphabet.bool
  downstreamUnits := Alphabet.bool
  outsideDefault := ()
  evidence := []
  uniqueIds := by decide

def install (flip : Bool) : Installation baseline signature where
  model := coarseModel flip
  signal := fun _ => false
  setting := fun _ => .empty signature
  readout := fun state => state (0 : Fin 1)
  Link := Bool
  links := Alphabet.bool
  oldUnit := id
  newUnit := fun bit _ => rawTable bit
  constraints := []
  uniqueIds := by decide

theorem fullCoverage (flip : Bool) : (install flip).Covers :=
  (install flip).covers_of_section id (fun _ => rfl) (Distro.SameLaw.refl _) rfl

def flipping : Choice ledger baseline :=
  ⟨plan 1, install true, some ⟨fullCoverage true⟩⟩

def keeping : Choice ledger baseline :=
  ⟨plan 2, install false, some ⟨fullCoverage false⟩⟩

/-- A candidate may impose extra restrictions on installation. Requiring
prior agreement here discards original populations that the common evidence
still admits, despite keeping both component marginals fair. -/
def restricted : Installation baseline signature :=
  { install false with
    constraints := [⟨41, .single (.before, agreement), ⟨[(true, 1)], 1, by decide, rfl⟩⟩]
    uniqueIds := by decide }

def dropped : Choice ledger baseline := ⟨plan 0, restricted, none⟩

def choices : List (Choice ledger baseline) := [dropped, flipping, keeping]

def selected : Selection ledger baseline workload .zero [agreement] choices :=
  select ledger baseline workload .zero [agreement] choices

def cost : Option Nat :=
  match selected with
  | .leastCost winner .. => some winner.plan.cost
  | _ => none

#guard cost == some 2

def cheaperViolation : Option SignedRatio :=
  match selected with
  | .leastCost winner _ _ _ diagnose =>
    if cheaper : flipping.plan.cost < winner.plan.cost then
      match diagnose flipping (List.mem_cons_of_mem _ (List.mem_cons_self ..)) cheaper with
      | .unsafeTest test _ host _ _ => some (host.change test)
      | _ => none
    else none
  | _ => none

#guard match cheaperViolation with
  | some value => decide (SignedRatio.Equiv value (.neg .one))
  | none => false

def coverageRejected : Bool :=
  match selected with
  | .leastCost winner _ _ _ diagnose =>
    if cheaper : dropped.plan.cost < winner.plan.cost then
      match diagnose dropped (List.mem_cons_self ..) cheaper with
      | .missingCoverage _ => true
      | _ => false
    else false
  | _ => false

#guard coverageRejected

def restrictedSafe : Bool :=
  match restricted.ledger.checkReplacement .zero [agreement] with
  | .safe .. => true
  | _ => false

#guard restrictedSafe

private def antiLaw : Distro baseline.setup.Cell :=
  ⟨⟨[(((), false, true), 1), (((), true, false), 1)], 2, by decide, rfl⟩⟩

def anti : Host baseline.setup := Host.ofLaw antiLaw

private theorem readsOfCells {setup : Setup I O V J P W E} (host : Host setup)
    (read : host.UnitState → A) (law : FiniteProbRecord A) [DecidableEq A]
    (labels : List A) (nodup : labels.Nodup) (complete : ∀ a, a ∈ labels)
    (equal : ∀ a, QProb.Equiv ((host.law.record.map read).probVal
      (FiniteProbRecord.singletonEvent a)) (law.probVal (FiniteProbRecord.singletonEvent a))) :
    host.ReadsLaw read law := by
  intro event
  exact QProb.equiv_trans (QProb.equiv_symm (host.law.record.map_probVal read event))
    (FiniteProbRecord.probVal_extensional_of_singletons _ _ labels nodup complete equal event)

theorem anti_fits : baseline.ledger.Fits anti := by
  apply (baseline.ledger.fits_iff_reads anti).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply readsOfCells _ _ _ [()]
    · simp
    · intro sample
      cases sample
      simp
    · intro sample
      cases sample
      decide +kernel
  · apply readsOfCells _ _ _ [false, true]
    · decide
    · intro bit
      cases bit <;> simp
    · intro bit
      cases bit <;> decide +kernel
  · apply readsOfCells _ _ _ [false, true]
    · decide
    · intro bit
      cases bit <;> simp
    · intro bit
      cases bit <;> decide +kernel
  · apply readsOfCells _ _ _ [false, true]
    · decide
    · intro bit
      cases bit <;> simp
    · intro bit
      cases bit <;> decide +kernel
  · intro entry listed
    exact False.elim (List.not_mem_nil listed)

private def beforeAgreement : Event baseline.setup.Cell := fun cell =>
  (show Bool from cell.2.1) == (show Bool from cell.2.2)

/-- The missing coverage is substantive. A perfectly anticorrelated
baseline is admissible, and no permitted installed law can project to it. -/
theorem restricted_cannot_cover : ¬ restricted.Covers := by
  intro covers
  obtain ⟨joint, fits, same⟩ := covers anti anti_fits
  have measured := (restricted.ledger.fits_iff_reads joint).mp fits
  have priorAgreement := measured.2.2.2.2 _ (List.mem_cons_self ..) id
  have installed : QProb.Equiv
      ((restricted.project joint).responseLaw.record.probVal beforeAgreement) .one := by
    refine QProb.equiv_trans
      ((restricted.project joint).law.map_probVal (restricted.project joint).response beforeAgreement) ?_
    refine QProb.equiv_trans (joint.law.record.probVal_congr _ _ ?_) priorAgreement
    intro unit
    refine Eq.trans ?_ (restricted.setup.evalTable_verdict (.before, agreement) (joint.response unit)).symm
    let oldBit : Bool := (joint.response unit).2.1
    let nextBit : Bool := (joint.response unit).2.2
    change (oldBit == nextBit) = (Bool.xor oldBit false == Bool.xor nextBit false)
    cases oldBit <;> cases nextBit <;> rfl
  have contradicted : QProb.Equiv (anti.responseLaw.record.probVal beforeAgreement) .one :=
    QProb.equiv_trans (QProb.equiv_symm (same beforeAgreement)) installed
  exact (by decide +kernel : ¬ QProb.Equiv (anti.responseLaw.record.probVal beforeAgreement) .one) contradicted

end Thesis.Examples.HostSafeMacroSelection
