import Thesis.CausalTransport.ExactExperimentLedger
import Thesis.CausalTransport.CausalScaleSelection

/-!
# Deriving coarse laws from a common experiment record

Every projected experiment carries its original identifier, intervention,
and law. Equal coarse tags can be coalesced only after their entire mapped
laws agree. The inverse specification checks all fine representatives of a
measured coarse action. That is sound over the original evidence when those
representatives are recorded or when a separate entailment certificate
covers the missing experiment.
-/

namespace Thesis.Causality.ExactExperimentLedger

open Probability Probability.Distros CausalAbstractionInverse CausalScaleSelection
open CausalAbstractionSynthesis (Protocol interventionDecidableEq)

variable {fine coarse : ObservedSignature.{0}} {ledger : Ledger fine}

structure Origin (fine coarse : ObservedSignature.{0}) where
  original : Experiment fine
  target : HardIntervention coarse

def Origin.measurement (origin : Origin fine coarse) (protocol : Protocol fine coarse) :
    Measurement coarse :=
  ⟨origin.target, origin.original.law.map protocol.aggregation.assignmentMap⟩

/-- An unrecorded intervention can enter the old inverse solver only if
its projected law is already entailed by the common fine evidence. -/
structure UnrecordedCertificate (ledger : Ledger fine) (protocol : Protocol fine coarse) : Type where
  derives : ∀ (origin : Origin fine coarse), origin.original ∈ ledger.experiments →
    protocol.omega origin.original.action = some origin.target →
    ∀ action, protocol.omega action = some origin.target → ¬ ledger.Recorded action →
    ∀ model, ledger.Fits model → ∀ event : Event coarse.Assignment,
      QProb.Equiv (model.interventionalValue action.value
        (fun state => event (protocol.aggregation.assignmentMap state)))
        ((origin.measurement protocol).law.probVal event)

structure Plan (ledger : Ledger fine) where
  coarse : ObservedSignature.{0}
  protocol : Protocol fine coarse
  cost : Nat
  unrecorded : Option (UnrecordedCertificate ledger protocol) := none

def Plan.origins (plan : Plan ledger) : List (Origin fine plan.coarse) :=
  ledger.experiments.filterMap fun entry =>
    (plan.protocol.omega entry.action).map (fun target => ⟨entry, target⟩)

theorem Plan.origin_iff (plan : Plan ledger) (origin : Origin fine plan.coarse) :
    origin ∈ plan.origins ↔ origin.original ∈ ledger.experiments ∧
      plan.protocol.omega origin.original.action = some origin.target := by
  constructor
  · intro listed
    obtain ⟨entry, source, projected⟩ := List.mem_filterMap.mp listed
    cases h : plan.protocol.omega entry.action with
    | none => simp only [h, Option.map_none] at projected; contradiction
    | some target =>
      simp only [h, Option.map_some, Option.some.injEq] at projected
      cases projected
      exact ⟨source, h⟩
  · rintro ⟨listed, target⟩
    exact List.mem_filterMap.mpr ⟨origin.original, listed, by rw [target]; cases origin; rfl⟩

/-- Retain the last record at each coarse setting. Its law can stand for
the others once agreement has been checked. The provenance list remains
available with every experiment, including the entries coalesced here. -/
private def representatives : List (Origin fine coarse) → List (Origin fine coarse)
  | [] => []
  | row :: rest =>
    if ∃ later ∈ rest, later.target = row.target then representatives rest
    else row :: representatives rest

private theorem representatives_subset {origins : List (Origin fine coarse)}
    {row : Origin fine coarse} (listed : row ∈ representatives origins) : row ∈ origins := by
  induction origins with
  | nil => exact listed
  | cons head tail ih =>
    by_cases duplicate : ∃ later ∈ tail, later.target = head.target
    · simp only [representatives, if_pos duplicate] at listed
      exact List.mem_cons_of_mem _ (ih listed)
    · simp only [representatives, if_neg duplicate, List.mem_cons] at listed ⊢
      exact listed.elim Or.inl (fun member => Or.inr (ih member))

private theorem representatives_cover {origins : List (Origin fine coarse)}
    (row : Origin fine coarse) (listed : row ∈ origins) :
    ∃ representative ∈ representatives origins, representative.target = row.target := by
  induction origins generalizing row with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons head tail ih =>
    by_cases duplicate : ∃ later ∈ tail, later.target = head.target
    · simp only [representatives, if_pos duplicate]
      rcases List.mem_cons.mp listed with same | later
      · subst head
        obtain ⟨copy, member, sameTarget⟩ := duplicate
        obtain ⟨rep, found, agrees⟩ := ih copy member
        exact ⟨rep, found, agrees.trans sameTarget⟩
      · exact ih row later
    · simp only [representatives, if_neg duplicate]
      rcases List.mem_cons.mp listed with same | later
      · exact ⟨head, List.mem_cons_self .., congrArg Origin.target same.symm⟩
      · obtain ⟨rep, found, agrees⟩ := ih row later
        exact ⟨rep, List.mem_cons_of_mem _ found, agrees⟩

def Plan.specification (plan : Plan ledger) : Specification fine plan.coarse where
  toProtocol := plan.protocol
  measurements := (representatives plan.origins).map (fun row => row.measurement plan.protocol)

def Plan.candidate (plan : Plan ledger) : Candidate fine :=
  ⟨plan.coarse, plan.specification, plan.cost⟩

/-- Equality on the complete coarse alphabet is decidable and implies
all-event equality of the two pushforward laws. -/
private def AgreeAtCells (left right : FiniteProbRecord coarse.Assignment) : Prop :=
  ∀ state ∈ coarse.assignmentEnumeration,
    QProb.Equiv (left.probVal (FiniteProbRecord.singletonEvent state))
      (right.probVal (FiniteProbRecord.singletonEvent state))

private instance (left right : FiniteProbRecord coarse.Assignment) :
    Decidable (AgreeAtCells left right) := by
  unfold AgreeAtCells
  infer_instance

def Plan.Agrees (plan : Plan ledger) : Prop :=
  ∀ left ∈ plan.origins, ∀ right ∈ plan.origins, left.target = right.target →
    AgreeAtCells (left.measurement plan.protocol).law (right.measurement plan.protocol).law

instance (plan : Plan ledger) : Decidable plan.Agrees := by
  unfold Plan.Agrees
  infer_instance

/-- Check that each fine representative of a measured target is recorded. -/
def Plan.RecordsRepresentatives (plan : Plan ledger) : Prop :=
  ∀ pair ∈ plan.specification.comparisons, ledger.Recorded pair.1

instance (plan : Plan ledger) : Decidable plan.RecordsRepresentatives := by
  unfold Plan.RecordsRepresentatives
  infer_instance

theorem Plan.measurement_has_origin (plan : Plan ledger) (measured : Measurement plan.coarse)
    (listed : measured ∈ plan.specification.measurements) :
    ∃ origin ∈ plan.origins, origin.measurement plan.protocol = measured := by
  obtain ⟨origin, member, same⟩ := List.mem_map.mp listed
  exact ⟨origin, representatives_subset member, same⟩

/-- A candidate covers a recorded action exactly when it retains the
projection of that record. In particular a coarse tag alone cannot pass
a requirement for an unrecorded fine action. -/
theorem Plan.covers_recorded_iff (plan : Plan ledger) (action : HardIntervention fine)
    (recorded : ledger.Recorded action) :
    plan.candidate.Covers action ↔ ∃ target, plan.protocol.omega action = some target := by
  constructor
  · rintro ⟨measurement, _, mapped⟩
    exact ⟨measurement.action, mapped⟩
  · rintro ⟨target, mapped⟩
    obtain ⟨entry, listed, same⟩ := recorded
    let row : Origin fine plan.coarse := ⟨entry, target⟩
    have member : row ∈ plan.origins := (plan.origin_iff row).mpr ⟨listed, same.symm ▸ mapped⟩
    obtain ⟨rep, found, agrees⟩ := representatives_cover row member
    exact ⟨rep.measurement plan.protocol, List.mem_map_of_mem found, mapped.trans (congrArg some agrees.symm)⟩

/-- Every model fitting the common ledger is compatible with the
candidate. The equality of measured laws and the justification for
unrecorded representatives are separate hypotheses. -/
theorem Plan.source_fits_candidate (plan : Plan ledger) (agrees : plan.Agrees)
    (coverage : plan.RecordsRepresentatives ∨ Nonempty (UnrecordedCertificate ledger plan.protocol))
    (model : ExactModel fine) (source : ledger.Fits model) : plan.specification.Fits model := by
  intro pair listed event
  obtain ⟨measured, target⟩ := (plan.specification.comparison_iff _ _).mp listed
  obtain ⟨representative, repListed, represents⟩ := plan.measurement_has_origin pair.2 measured
  have repTag : plan.protocol.omega pair.1 = some representative.target :=
    target.trans (congrArg (some ∘ Measurement.action) represents.symm)
  rw [← represents]
  by_cases present : ledger.Recorded pair.1
  · obtain ⟨entry, entryListed, sameAction⟩ := present
    let derived : Origin fine plan.coarse := ⟨entry, representative.target⟩
    have derivedListed : derived ∈ plan.origins :=
      (plan.origin_iff derived).mpr ⟨entryListed, sameAction.symm ▸ repTag⟩
    have sourceLaw : QProb.Equiv (model.interventionalValue pair.1.value
        (fun state => event (plan.protocol.aggregation.assignmentMap state)))
        ((derived.measurement plan.protocol).law.probVal event) := by
      rw [← sameAction]
      exact QProb.equiv_trans (source entry entryListed _)
        (QProb.equiv_symm (entry.law.map_probVal _ _))
    refine QProb.equiv_trans sourceLaw ?_
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ _
      plan.coarse.assignmentEnumeration_nodup plan.coarse.assignmentEnumeration_complete
    intro state
    exact agrees derived derivedListed representative repListed rfl state
      (plan.coarse.assignmentEnumeration_complete state)
  · rcases coverage with recorded | ⟨cert⟩
    · exact False.elim (present (recorded pair listed))
    · cases cert with
      | intro certificate =>
        obtain ⟨repSource, repMapped⟩ := (plan.origin_iff representative).mp repListed
        exact certificate.derives representative repSource repMapped pair.1 repTag present model source event

inductive Derivation (plan : Plan ledger) where
  | conflict (different : ¬ plan.Agrees)
  | unrecorded (missing : ¬ plan.RecordsRepresentatives) (noCertificate : plan.unrecorded = none)
  | derived (preservesSource : ∀ model, ledger.Fits model → plan.specification.Fits model)

/-- Derive an exact candidate even when its protocol forgets some fine
outcomes or settings. Provenance is retained through `Plan.origins`. -/
def Plan.derive (plan : Plan ledger) : Derivation plan :=
  if agrees : plan.Agrees then
    if records : plan.RecordsRepresentatives then
      .derived (plan.source_fits_candidate agrees (Or.inl records))
    else
      match found : plan.unrecorded with
      | none => .unrecorded records found
      | some cert => .derived (plan.source_fits_candidate agrees (Or.inr ⟨cert⟩))
  else .conflict agrees

end Thesis.Causality.ExactExperimentLedger
