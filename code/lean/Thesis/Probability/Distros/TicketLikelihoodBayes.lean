import Thesis.Probability.Distros.MomentCatalogueMixtures
import Thesis.Probability.Distros.Reweight

/-!
# Bayesian conditioning of an explicit joint reference

A common-denominator sampling kernel is a finite ticket specification
of the likelihood at each hypothesis. The joint reference draws a
hypothesis from the prior, then a data value from the declared row.
Conditioning the reference on a supported data event and projecting to
hypotheses gives exactly the existing Bayesian reweighting operation.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord Combinatorics

/-- All rows use one declared ticket scale. Assignments of probability
zero in individual rows are allowed. -/
structure TicketLikelihood (H : Type u) (Y : Type v) where
  row : H → Distro Y
  denominator : Nat
  positive : 0 < denominator
  common : ∀ h, (row h).record.den = denominator

namespace TicketLikelihood

variable {H : Type u} {Y : Type v} (kernel : TicketLikelihood H Y)

def count (datum : Event Y) (h : H) : Nat := ((kernel.row h).record.probVal datum).num

private def rowJoint (h : H) : FiniteProbRecord (H × Y) :=
  (kernel.row h).record.map (fun y => (h, y))

def joint (prior : Distro H) : Distro (H × Y) :=
  ⟨(RecordMixture.ofSelector prior.record kernel.rowJoint).law⟩

/-- Lift a data event to the joint hypothesis and datum space. -/
def dataEvent (datum : Event Y) : Event (H × Y) := fun xy => datum xy.2

private theorem local_value (datum : Event Y) (query : Event H) (h : H) :
    QProb.Equiv ((kernel.rowJoint h).probVal (fun xy => dataEvent datum xy && query xy.1))
      ⟨if query h then kernel.count datum h else 0, kernel.denominator, kernel.positive⟩ := by
  refine QProb.equiv_trans ((kernel.row h).record.map_probVal _ _) ?_
  cases kept : query h
  · have impossible : (fun y => dataEvent datum (h, y) && query h) = fun _ => false := by
      funext y
      simp only [kept, Bool.and_false]
    rw [impossible]
    exact QProb.equiv_trans (kernel.row h).record.probVal_false (by
      simp only [Bool.false_eq_true, if_false, QProb.Equiv, QProb.zero, Nat.zero_mul])
  · change QProb.Equiv ((kernel.row h).record.probVal (fun y => datum y && query h)) _
    simp only [kept, Bool.and_true, if_true, count, FiniteProbRecord.probVal, QProb.Equiv, kernel.common]

/-- Joint probability of a rectangular hypothesis event and a data event.
The likelihood-weighted numerator is stated in the original prior's
ticket units. -/
theorem joint_value (prior : Distro H) (datum : Event Y) (query : Event H) :
    QProb.Equiv ((kernel.joint prior).record.probVal (fun xy => dataEvent datum xy && query xy.1))
      ⟨natIntegral prior.record.atoms (fun h => if query h then kernel.count datum h else 0),
        prior.record.den * kernel.denominator, Nat.mul_pos prior.record.den_pos kernel.positive⟩ := by
  let items := RecordMixture.sampledTickets prior.record kernel.rowJoint
  have total : RecordMixture.totalTickets items = prior.record.den :=
    RecordMixture.sampledTickets_total prior.record kernel.rowJoint
  let event := fun (xy : H × Y) => dataEvent datum xy && query xy.1
  let d := prior.record.den * kernel.denominator
  let positive : 0 < d := Nat.mul_pos prior.record.den_pos kernel.positive
  have terms := RecordMixture.ofTickets_event_normalized items (total.symm ▸ prior.record.den_pos) event
  refine QProb.equiv_trans terms ?_
  let jointTerms := fun atom : H × Nat => QProb.mul
    ⟨atom.2, RecordMixture.totalTickets items, total.symm ▸ prior.record.den_pos⟩
    ((kernel.rowJoint atom.1).probVal event)
  simp only [items, RecordMixture.sampledTickets, List.map_map, Function.comp_def]
  change QProb.Equiv (QProb.listSum (prior.record.atoms.map jointTerms)) _
  have weights := QProb.listSum_map_congr prior.record.atoms jointTerms
    (fun atom => (⟨atom.2 * (if query atom.1 then kernel.count datum atom.1 else 0), d, positive⟩ : QProb))
    (fun atom => by
      have selector : QProb.Equiv ⟨atom.2, RecordMixture.totalTickets items, total.symm ▸ prior.record.den_pos⟩
          ⟨atom.2, prior.record.den, prior.record.den_pos⟩ := by
        change atom.2 * prior.record.den = atom.2 * RecordMixture.totalTickets items
        rw [total]
      exact QProb.mul_congr selector (kernel.local_value datum query atom.1))
  have cleared := QProb.listSum_mk_same_den d positive
    (prior.record.atoms.map fun atom => atom.2 * (if query atom.1 then kernel.count datum atom.1 else 0))
  simp only [List.map_map, Function.comp_def, natIntegral_eq_sum] at cleared ⊢
  exact QProb.equiv_trans weights cleared

theorem data_supported (prior : Distro H) (datum : Event Y) :
    (kernel.joint prior).record.EventPositive (dataEvent datum) ↔
      0 < natIntegral prior.record.atoms (kernel.count datum) := by
  have actual := kernel.joint_value prior datum topEvent
  simp only [topEvent, Bool.and_true, if_true] at actual
  exact QProb.equiv_num_pos_iff actual

/-- Bayes updating is the hypothesis marginal of the ordinary conditional
of the explicit joint reference. The data support check is equivalent to
positivity of the reweighting normalizer, including zero likelihoods. -/
theorem condition_joint_bayes (prior : Distro H) (datum : Event Y)
    (live : (kernel.joint prior).record.EventPositive (dataEvent datum)) :
    (((kernel.joint prior).conditionOn (dataEvent datum) live).map Prod.fst).SameLaw
      (prior.reweightNat (kernel.count datum) ((kernel.data_supported prior datum).mp live)) := by
  let conditioned := (kernel.joint prior).conditionOn (dataEvent datum) live
  let likelihood := kernel.count datum
  let supported := (kernel.data_supported prior datum).mp live
  intro event
  have joint := kernel.joint_value prior datum event
  have normalizer := kernel.joint_value prior datum topEvent
  simp only [topEvent, Bool.and_true, if_true] at normalizer
  refine QProb.equiv_trans (conditioned.map_probVal Prod.fst event)
    (QProb.equiv_trans ((kernel.joint prior).record.conditionOn_probVal (dataEvent datum) _ live)
      (QProb.equiv_trans (QProb.div_congr joint normalizer live supported) ?_))
  change QProb.Equiv (QProb.div
    ⟨natIntegral prior.record.atoms (fun h => if event h then likelihood h else 0), _, _⟩
    ⟨natIntegral prior.record.atoms likelihood, _, _⟩ supported)
    ((prior.reweightNat likelihood supported).record.probVal event)
  simp only [Distro.reweightNat, ofWeightedAtoms, FiniteProbRecord.probVal,
    eventMass_reweight, totalMass_reweight, QProb.Equiv, QProb.div]
  ac_rfl

end TicketLikelihood
end Thesis.Probability.Distros
