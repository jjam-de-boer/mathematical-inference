import Thesis.Probability.Distros.TicketLikelihoodBayes
import Thesis.Probability.Distros.RelativeEntropyReferenceLift
import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Three kinds of probability report

Hard evidence filters the actual joint record and requires positive
probability of the observed event. A class-mass report supplies exactly
the new class law, and preservation of the live conditional reference
laws determines its lift. A moment report instead declares a feasible
set, with the established rational moment checker; an optimizer is a
separate choice. Certainty and impossibility are boundary cases of
filtering the original tickets.
-/

namespace Thesis.Probability.Distros.EvidenceUpdate
open FiniteProbRecord

inductive HardResult (reference : Distro A) (event : Event A) where
  | impossible (null : ¬ reference.record.EventPositive event)
  | posterior (live : reference.record.EventPositive event)

def hard (reference : Distro A) (event : Event A) : HardResult reference event :=
  if live : reference.record.EventPositive event then .posterior live else .impossible live

def HardResult.law {reference : Distro A} {event : Event A} : HardResult reference event → Option (Distro A)
  | .impossible _ => none
  | .posterior live => some (reference.conditionOn event live)

theorem impossible_event (reference : Distro A) : (hard reference bottomEvent).law = none := by
  have null : ¬ reference.record.EventPositive bottomEvent := by
    change ¬ (0 < eventMass reference.record.atoms (fun _ => false))
    rw [eventMass_false]
    exact Nat.not_lt_zero 0
  simp [hard, null, HardResult.law]

theorem certain_event (reference : Distro A) :
    ∃ posterior, (hard reference topEvent).law = some posterior ∧ posterior.SameLaw reference := by
  have live : reference.record.EventPositive topEvent :=
    (QProb.equiv_num_pos_iff reference.record.normalization).mpr (by decide)
  refine ⟨reference.conditionOn topEvent live, by simp [hard, live, HardResult.law], fun event => ?_⟩
  have included := reference.record.conditionOn_probVal topEvent event live
  have same := reference.record.probVal_congr (fun x => topEvent x && event x) event (fun _ => rfl)
  refine QProb.equiv_trans included (QProb.equiv_trans (QProb.div_congr same reference.record.normalization live (by decide)) ?_)
  simp [QProb.div, QProb.Equiv, QProb.one]

/-- An outcome excluded by a supported event has posterior mass zero. -/
theorem excluded_outcome (reference : Distro A) (event outcome : Event A)
    (live : reference.record.EventPositive event) (separate : disjoint event outcome) :
    QProb.Equiv ((reference.conditionOn event live).record.probVal outcome) QProb.zero := by
  have empty (x : A) : (event x && outcome x) = false := by
    cases e : event x <;> cases o : outcome x
    · rfl
    · rfl
    · rfl
    · exact False.elim (separate x e o)
  refine QProb.equiv_trans (reference.record.conditionOn_probVal event outcome live) ?_
  have null := QProb.equiv_trans (reference.record.probVal_congr _ bottomEvent empty) reference.record.probVal_false
  refine QProb.equiv_trans (QProb.div_congr null (QProb.equiv_refl (reference.record.probVal event)) live live) ?_
  simp [QProb.div, QProb.Equiv, QProb.zero]

/-- The hard-evidence branch for a declared joint sampling kernel gives
ordinary Bayesian reweighting on hypotheses. -/
theorem hard_bayes (kernel : TicketLikelihood H Y) (prior : Distro H) (datum : Event Y)
    (live : (kernel.joint prior).record.EventPositive (TicketLikelihood.dataEvent datum)) :
    ∃ posterior, (hard (kernel.joint prior) (TicketLikelihood.dataEvent datum)).law = some posterior ∧
      (posterior.map Prod.fst).SameLaw
        (prior.reweightNat (kernel.count datum) ((kernel.data_supported prior datum).mp live)) := by
  refine ⟨(kernel.joint prior).conditionOn (TicketLikelihood.dataEvent datum) live, ?_, ?_⟩
  · simp [hard, live, HardResult.law]
  · exact kernel.condition_joint_bayes prior datum live

/-- An exact class-mass report plus within-class locality recovers one
fine law. The declared reference provides those conditional odds. -/
theorem exact_class_update [DecidableEq A] [DecidableEq B] (refinement : ReferenceRefinement A B)
    (reported : refinement.Coarse) (candidate : refinement.Fine)
    (sameMasses : (refinement.project candidate).val.SameLaw reported.val)
    (keepsOdds : refinement.RetainsReferenceRows candidate) :
    candidate.val.SameLaw (refinement.lift reported).val :=
  refinement.lift_unique_from_locality reported candidate sameMasses keepsOdds

end Thesis.Probability.Distros.EvidenceUpdate
