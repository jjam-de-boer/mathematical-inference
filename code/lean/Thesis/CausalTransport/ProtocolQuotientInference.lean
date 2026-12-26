import Thesis.CausalTransport.ProtocolQuotient
import Thesis.Probability.Distros.MomentCatalogueMixtures
import Thesis.Probability.Distros.RelativeEntropyReferenceLift
import Thesis.Probability.FiniteRecordSlicing

/-!
# Inference after quotienting a causal protocol catalogue

The quotient preserves every declared transcript law, including zeros.
The reference is pushed through the quotient. A report on a permitted
transcript therefore conditions the same joint class law on either side.
A constraint on that joint law can use the existing supported KL lift.
-/

namespace Thesis.Causality.CatalogueDesign

open Probability Probability.Distros FiniteProbRecord

variable {models : Nat}

def Protocol.joint (protocol : Protocol models) (prior : Distro (Fin models)) :
    Distro (Fin models × protocol.Transcript) :=
  ⟨(RecordMixture.ofSelector prior.record
    (fun model => (protocol.law model).record.map (fun data => (model, data)))).law⟩

theorem Protocol.joint_congr (protocol : Protocol models) {p q : Distro (Fin models)} (same : p.SameLaw q) :
    (protocol.joint p).SameLaw (protocol.joint q) := by
  intro event
  let row := fun model => (protocol.law model).record.map (fun data => (model, data))
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  have left := RecordMixture.ofSelector_event p.record row event
  have right := RecordMixture.ofSelector_event q.record row event
  exact SignedRatio.equiv_trans left (SignedRatio.equiv_trans
    (same.rationalExpectation (fun model => ((row model).probVal event).toSignedRatio))
    (SignedRatio.equiv_symm right))

/-- Preserve the whole pair of class label and transcript before
conditioning. It suffices that the actual transcript row depends only
on the declared class, so this applies to native adaptive protocols. -/
theorem Protocol.joint_map_class (protocol : Protocol models) (prior : Distro (Fin models))
    (classOf : Fin models → Fin models)
    (preserves : ∀ i, (protocol.law i).SameLaw (protocol.law (classOf i))) :
    (((protocol.joint prior).map (fun pair => (classOf pair.1, pair.2)))).SameLaw
      (protocol.joint (prior.map classOf)) := by
  intro event
  let fineRow := fun model => (protocol.law model).record.map (fun data => (model, data))
  let fineEvent := fun pair : Fin models × protocol.Transcript => event (classOf pair.1, pair.2)
  let coarseEvent := fun model data => event (model, data)
  refine QProb.equiv_trans ((protocol.joint prior).map_probVal _ event) ?_
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  have fine := RecordMixture.ofSelector_event prior.record fineRow fineEvent
  have coarse := RecordMixture.ofSelector_event (prior.map classOf).record fineRow event
  have cell (model : Fin models) :
      QProb.Equiv ((fineRow model).probVal fineEvent) ((fineRow (classOf model)).probVal event) := by
    refine QProb.equiv_trans ((protocol.law model).record.map_probVal _ fineEvent) ?_
    exact QProb.equiv_trans (preserves model (coarseEvent (classOf model)))
      (QProb.equiv_symm ((protocol.law (classOf model)).record.map_probVal _ event))
  refine SignedRatio.equiv_trans fine (SignedRatio.equiv_trans ?_ (SignedRatio.equiv_symm coarse))
  refine SignedRatio.equiv_trans
    (prior.rationalExpectation_congr _ _ (fun model => QProb.toSignedRatio_congr (cell model))) ?_
  change SignedRatio.Equiv _ ((prior.map classOf).rationalExpectation
    (fun i => ((fineRow i).probVal event).toSignedRatio))
  rw [prior.rationalExpectation_map classOf]
  exact SignedRatio.equiv_refl _

private theorem row_for_class {target : Fin models → SignedRatio} {protocols : List (Protocol models)}
    {protocol : Protocol models} (permitted : protocol ∈ protocols) (i : Fin models) :
    (protocol.law i).SameLaw (protocol.law (protocolClass target protocols i)) :=
  (protocolClass_preserves target protocols i).2 protocol permitted

/-- Supported hard evidence on any declared transcript gives the same
class posterior joint with the transcript at either causal resolution. -/
theorem condition_protocolClass (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (protocol : Protocol models) (permitted : protocol ∈ protocols) (prior : Distro (Fin models))
    (report : Event protocol.Transcript)
    (fineLive : (protocol.joint prior).record.EventPositive (fun pair => report pair.2)) :
    let classOf := protocolClass target protocols
    let fine := (protocol.joint prior).conditionOn (fun pair => report pair.2) fineLive
    ∃ coarseLive : (protocol.joint (prior.map classOf)).record.EventPositive (fun pair => report pair.2),
      (fine.map (fun pair => (classOf pair.1, pair.2))).SameLaw
        ((protocol.joint (prior.map classOf)).conditionOn (fun pair => report pair.2) coarseLive) := by
  let classOf := protocolClass target protocols
  let f := fun pair : Fin models × protocol.Transcript => (classOf pair.1, pair.2)
  let event := fun pair : Fin models × protocol.Transcript => report pair.2
  let source := protocol.joint prior
  let tagged := source.map f
  let coarse := protocol.joint (prior.map classOf)
  have equality := protocol.joint_map_class prior classOf (row_for_class permitted)
  have taggedLive : tagged.record.EventPositive event := (source.record.map_eventPositive_iff f event).mpr fineLive
  have coarseLive : coarse.record.EventPositive event := (QProb.equiv_num_pos_iff (equality event)).mp taggedLive
  refine ⟨coarseLive, fun query => ?_⟩
  have transport := source.record.map_conditionOn_probVal f event query taggedLive
  exact QProb.equiv_trans ((source.conditionOn event fineLive).map_probVal f query)
    (QProb.equiv_trans (QProb.equiv_symm transport) ((equality.conditionOn event taggedLive coarseLive) query))

/-- Finite reference for the protocol quotient, retaining the original
hypothesis grid and using the pushforward on the class grid. -/
def protocolRefinement (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (reference : Distro (Fin models)) : ReferenceRefinement (Fin models) (Fin models) where
  source := ⟨List.finRange models, finRange_nodup models⟩
  target := ⟨List.finRange models, finRange_nodup models⟩
  meaning := protocolClass target protocols
  covers := fun _ _ => List.mem_finRange _
  reference := reference
  supported := fun _ _ _ => List.mem_finRange _

/-- A constraint on retained transcript laws respects equality of the
class law. With the transported reference, a supported coarse KL fit
lifts to a fine optimum under the corresponding native constraint. -/
theorem lift_protocol_fit (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (protocol : Protocol models) (permitted : protocol ∈ protocols) (reference : Distro (Fin models))
    (constraint : Distro (Fin models × protocol.Transcript) → Prop)
    (respects : ∀ {p q}, p.SameLaw q → constraint p → constraint q)
    (best : (protocolRefinement target protocols reference).Coarse)
    (fits : constraint (protocol.joint best.val))
    (optimal : ∀ point : (protocolRefinement target protocols reference).Coarse,
      constraint (protocol.joint point.val) →
        ExactLog.LE ((protocolRefinement target protocols reference).coarseKL best)
          ((protocolRefinement target protocols reference).coarseKL point)) :
    let R := protocolRefinement target protocols reference
    let project := fun pair : Fin models × protocol.Transcript => (R.meaning pair.1, pair.2)
    constraint ((protocol.joint (R.lift best).val).map project) ∧
      ∀ fine : R.Fine, constraint ((protocol.joint fine.val).map project) →
        ExactLog.LE (R.fineKL (R.lift best)) (R.fineKL fine) := by
  let R := protocolRefinement target protocols reference
  have after := R.lift_minimizer (constraint ∘ protocol.joint)
    (fun same => respects (protocol.joint_congr same)) best fits optimal
  have transport (p : R.Fine) := protocol.joint_map_class p.val R.meaning (row_for_class permitted)
  exact ⟨respects ((transport (R.lift best)).symm) after.1,
    fun fine admitted => after.2 fine (respects (transport fine) admitted)⟩

/-- The project of any attained fine fit solves the coarse problem for
the same report, judged on the retained class and transcript jointly. -/
theorem project_protocol_fit (target : Fin models → SignedRatio) (protocols : List (Protocol models))
    (protocol : Protocol models) (permitted : protocol ∈ protocols) (reference : Distro (Fin models))
    (constraint : Distro (Fin models × protocol.Transcript) → Prop)
    (respects : ∀ {p q}, p.SameLaw q → constraint p → constraint q) :
    let R := protocolRefinement target protocols reference
    let retained := fun p : R.Fine =>
      (protocol.joint p.val).map (fun pair => (R.meaning pair.1, pair.2))
    ∀ best : R.Fine, constraint (retained best) →
      (∀ competitor : R.Fine, constraint (retained competitor) →
        ExactLog.LE (R.fineKL best) (R.fineKL competitor)) →
      constraint (protocol.joint (R.project best).val) ∧
        ∀ competitor : R.Coarse, constraint (protocol.joint competitor.val) →
          ExactLog.LE (R.coarseKL (R.project best)) (R.coarseKL competitor) := by
  intro R retained best fits optimal
  have transport (p : R.Fine) := protocol.joint_map_class p.val R.meaning (row_for_class permitted)
  refine ⟨respects (transport best) fits, ?_⟩
  apply R.project_minimizer (constraint ∘ protocol.joint)
    (fun same => respects (protocol.joint_congr same)) best
  intro competitor admitted
  exact optimal competitor (respects ((transport competitor).symm) admitted)

/-- Null evidence is also invariant under this particular causal quotient. -/
theorem protocolClass_eventPositive_iff (target : Fin models → SignedRatio)
    (protocols : List (Protocol models)) (protocol : Protocol models) (permitted : protocol ∈ protocols)
    (prior : Distro (Fin models)) (report : Event protocol.Transcript) :
    (protocol.joint prior).record.EventPositive (fun pair => report pair.2) ↔
      (protocol.joint (prior.map (protocolClass target protocols))).record.EventPositive
        (fun pair => report pair.2) := by
  let f := fun pair : Fin models × protocol.Transcript =>
    (protocolClass target protocols pair.1, pair.2)
  let event := fun pair : Fin models × protocol.Transcript => report pair.2
  have same := protocol.joint_map_class prior (protocolClass target protocols) (row_for_class permitted)
  exact ((protocol.joint prior).record.map_eventPositive_iff f event).symm.trans
    (QProb.equiv_num_pos_iff (same event))

end Thesis.Causality.CatalogueDesign
