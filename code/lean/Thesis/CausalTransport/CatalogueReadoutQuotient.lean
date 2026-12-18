import Thesis.Probability.Distros.PointMass
import Thesis.Probability.Distros.RationalClearing
import Thesis.Probability.Distros.RationalConcentration
import Thesis.Probability.Distros.Reweight

/-!
# When a catalogue quotient can preserve a Bayesian readout

For each datum, likelihoods are expressed in common denominator units.
A quotient preserves its evidence probability for every prior precisely
when those likelihood weights factor through the quotient. Once they
factor, the posterior means of a signed causal readout agree for every
supported prior precisely when the readout factors on positive likelihood
cells. Point priors supply both converses.

This applies to semantic equivalence relative to a declared query and
protocol. Equality of observational likelihood alone does not establish
equality of interventional or shared-unit readouts.
-/

namespace Thesis.Causality.CatalogueReadoutQuotient

open Probability Probability.Distros
open Probability.Combinatorics

variable {H : Type u} {C : Type v}

/-- All-prior preservation of the evidence mass checks the actual
likelihood scale. Preserving normalized posteriors alone can leave a
common multiplicative likelihood factor undetectable. -/
theorem evidence_preserved_iff (classOf : H → C) (fineWeight : H → Nat) (coarseWeight : C → Nat) :
    (∀ prior : Distro H, QProb.Equiv (prior.expectNat fineWeight) ((prior.map classOf).expectNat coarseWeight)) ↔
      ∀ model, fineWeight model = coarseWeight (classOf model) := by
  constructor
  · intro agrees model
    have equality := agrees (Distro.pointMass model)
    rw [Distro.expectNat_map] at equality
    simpa only [Distro.expectNat, Distro.pointMass, natIntegral, QProb.Equiv,
      Nat.one_mul, Nat.mul_one, Nat.add_zero] using equality
  · intro factors prior
    rw [Distro.expectNat_map]
    have same : fineWeight = fun model => coarseWeight (classOf model) := funext factors
    rw [same]
    exact QProb.equiv_refl _

private theorem target_live (prior : Distro H) (classOf : H → C) (weight : C → Nat)
    (live : 0 < natIntegral prior.record.atoms (fun model => weight (classOf model))) :
    0 < natIntegral (prior.map classOf).record.atoms weight := by
  simpa only [Distro.map, FiniteProbRecord.map, natIntegral_map] using live

private theorem point_posterior (model : H) (weight : H → Nat)
    (live : 0 < natIntegral (Distro.pointMass model).record.atoms weight) :
    ((Distro.pointMass model).reweightNat weight live).SameLaw (Distro.pointMass model) := by
  intro event
  cases selected : event model <;>
    simp [Distro.reweightNat, ofWeightedAtoms, Distro.pointMass, FiniteProbRecord.probVal,
      FiniteProbRecord.eventMass, FiniteProbRecord.totalMass, QProb.Equiv, selected]

private theorem point_readout (model : H) (readout : H → SignedRatio) :
    SignedRatio.Equiv ((Distro.pointMass model).rationalExpectation readout) (readout model) := by
  have total : SignedRatio.Equiv
      (FiniteProbRecord.rationalAtomSum (Distro.pointMass model).record.atoms readout) (readout model) := by
    change SignedRatio.Equiv
      (SignedRatio.add (SignedRatio.scaleNat 1 (readout model)) SignedRatio.zero) (readout model)
    exact SignedRatio.equiv_trans (SignedRatio.add_zero _) (by
      simp only [SignedRatio.scaleNat, SignedRatio.Equiv, Int.natCast_one, Int.one_mul])
  exact SignedRatio.equiv_trans (SignedRatio.divideNat_congr total 1 Nat.zero_lt_one) (by
    simp only [SignedRatio.divideNat, SignedRatio.Equiv, Nat.mul_one])

/-- Once likelihoods have been transported from the class catalogue,
posterior preservation of the causal mean has an exact support-aware
converse. At null-likelihood models, no reading affects this update. -/
theorem posterior_readout_preserved_iff (classOf : H → C) (weight : C → Nat)
    (fineReadout : H → SignedRatio) (coarseReadout : C → SignedRatio) :
    (∀ (prior : Distro H) (live : 0 < natIntegral prior.record.atoms (fun model => weight (classOf model))),
      SignedRatio.Equiv
        ((prior.reweightNat (fun model => weight (classOf model)) live).rationalExpectation fineReadout)
        (((prior.map classOf).reweightNat weight (target_live prior classOf weight live)).rationalExpectation coarseReadout)) ↔
      ∀ model, 0 < weight (classOf model) → SignedRatio.Equiv (fineReadout model) (coarseReadout (classOf model)) := by
  constructor
  · intro agrees model positive
    let prior := Distro.pointMass model
    have live : 0 < natIntegral prior.record.atoms (fun h => weight (classOf h)) := by
      simpa only [prior, Distro.pointMass, natIntegral, Nat.one_mul, Nat.add_zero] using positive
    have fine := (point_posterior model (fun h => weight (classOf h)) live).rationalExpectation fineReadout
    have coarse := (point_posterior (classOf model) weight (target_live prior classOf weight live)).rationalExpectation coarseReadout
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.equiv_trans fine (point_readout model fineReadout)))
      (SignedRatio.equiv_trans (agrees prior live) (SignedRatio.equiv_trans coarse (point_readout (classOf model) coarseReadout)))
  · intro factors prior live
    let posterior := prior.reweightNat (fun model => weight (classOf model)) live
    have commute := prior.reweightNat_map classOf weight (target_live prior classOf weight live)
    rw [← commute, Distro.rationalExpectation_map]
    apply posterior.rationalExpectation_congr_positive
    intro atom member positive
    change atom ∈ prior.record.atoms.map (fun entry => (entry.1, entry.2 * weight (classOf entry.1))) at member
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
    exact factors entry.1 (Nat.pos_of_mul_pos_left positive)

end Thesis.Causality.CatalogueReadoutQuotient
