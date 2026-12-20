import Thesis.Probability.Distros.EntropyUniform

/-!
# Reference priors for deterministic experiments

A deterministic experiment names one observable class of each hypothesis.
The uncertainty removed by observing it is the Shannon entropy of the
class law, since its conditional outcome given a hypothesis is certain.
This module constructs a maximizing rational prior and proves an exact
converse. It leaves the distribution of mass inside a class to any
declared representative or other compatible refinement.
-/

namespace Thesis.Probability.Distros

/-- A deterministic finite experiment has an explicit supported output
grid and an actual representative for each output on that grid. -/
structure DeterministicStudy (H : Type u) (C : Type v) where
  output : EntropyGrid C
  nonempty : 0 < output.cells.length
  readout : H → C
  covered : ∀ h, readout h ∈ output.cells
  representative : C → H
  realizes : ∀ c ∈ output.cells, readout (representative c) = c

namespace DeterministicStudy

variable {H : Type u} {C : Type v} [DecidableEq C] (study : DeterministicStudy H C)

omit [DecidableEq C] in
private theorem push_supported (prior : Distro H) :
    (prior.map study.readout).AlmostSurely (fun cell => cell ∈ study.output.cells) := by
  intro atom listed _
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
  exact study.covered entry.1

def classReference : Distro C := study.output.uniform study.nonempty

def referencePrior : Distro H := study.classReference.map study.representative

omit [DecidableEq C] in
theorem referencePrior_classes : (study.referencePrior.map study.readout).SameLaw study.classReference := by
  intro event
  unfold referencePrior
  rw [Distro.map_comp]
  refine QProb.equiv_trans (study.classReference.map_probVal _ event) ?_
  apply study.classReference.probVal_congr_positive
  intro atom listed live
  have supported := study.output.uniform_support study.nonempty atom listed live
  change event (study.readout (study.representative atom.1)) = event atom.1
  rw [study.realizes atom.1 supported]

/-- Expected information gain of the deterministic experiment. An
outcome conditional on a specific hypothesis is a point mass. -/
def gain (prior : Distro H) : ExactLog :=
  (prior.map study.readout).entropy study.output (study.push_supported prior)

theorem gain_le (prior : Distro H) :
    ExactLog.LE (study.gain prior) (ExactLog.log (PositiveRatio.ofNat study.output.cells.length study.nonempty)) :=
  (prior.map study.readout).entropy_le_log_card study.output (study.push_supported prior) study.nonempty

theorem gain_eq_iff (prior : Distro H) :
    ExactLog.Equiv (study.gain prior) (ExactLog.log (PositiveRatio.ofNat study.output.cells.length study.nonempty)) ↔
      (prior.map study.readout).SameLaw study.classReference :=
  (prior.map study.readout).entropy_eq_log_card_iff study.output (study.push_supported prior) study.nonempty

theorem maximizes_gain (prior : Distro H) :
    ExactLog.LE (study.gain prior) (study.gain study.referencePrior) :=
  (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.equiv_symm
    ((study.gain_eq_iff study.referencePrior).mpr study.referencePrior_classes))).mp (study.gain_le prior)

/-- Uniformity of the class law is forced even when the prior on
hypotheses need not be unique. -/
theorem maximizer_classes (prior : Distro H)
    (optimal : ∀ alternative : Distro H, ExactLog.LE (study.gain alternative) (study.gain prior)) :
    (prior.map study.readout).SameLaw study.classReference := by
  have top := (study.gain_eq_iff study.referencePrior).mpr study.referencePrior_classes
  apply (study.gain_eq_iff prior).mp
  exact (ExactLog.equiv_iff_le _ _).mpr ⟨study.gain_le prior,
    (ExactLog.le_congr top (ExactLog.equiv_refl _)).mp (optimal study.referencePrior)⟩

end DeterministicStudy
end Thesis.Probability.Distros
