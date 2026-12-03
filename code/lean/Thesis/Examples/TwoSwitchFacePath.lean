import Thesis.Examples.TwoSwitchConditionalEntropy
import Thesis.Probability.RationalExposedFace

/-!
The two-switch boundary is an actual rational exposed-face path. With
unit odds for both switches, use the conditioned six-atom
presentation as the base record. Penalize the tuple 11 by one unit of
cost, leaving the tuples 10 and 01 at cost zero. At path parameter
1/(m+1), the raw tilted weights agree with the conditioned product
whose two activation probabilities are 1/(m+2). The face readout
is the same (3/4, 1/8, 1/8) law used in the strict supremum proof.
-/

namespace Thesis.Examples.TwoSwitchConditionalEntropy

open Probability Probability.Distros FiniteProbRecord

private abbrev Draw := (Bool × Bool) × Bool

private def base : FiniteProbRecord Draw :=
  (source (stepSwitch 0) (stepSwitch 0)).conditionOn evidence (step_supported 0)

private def cost (draw : Draw) : Nat := if draw.1.1 && draw.1.2 then 1 else 0

private theorem leading : base.EventPositive (exposedFace cost) := by decide

private def path (m : Nat) : FiniteProbRecord Draw :=
  base.exposedFacePath cost 1 (m + 1) (Nat.zero_lt_succ m) leading

/-- The probability path is realized by the original independent switch
models. Its apparent mixture weights do not add a shared random switch. -/
theorem powerPath_stepLaw (m : Nat) : (⟨(path m).map outcome⟩ : Distro Outcome).SameLaw (stepLaw m) := by
  let original := (source (stepSwitch m) (stepSwitch m)).conditionOn evidence (step_supported m)
  have sameAtoms : (path m).atoms = original.atoms := by
    unfold path
    rw [exposedFacePath_atoms]
    simp [base, original, source, stepSwitch, FiniteProbRecord.product, bernoulliDistro, conditionOn,
      weightedCartesian, evidence, cost, Nat.mul_comm]
  intro event
  have sameTotal : (path m).den = original.den := by
    rw [← (path m).total_mass, ← original.total_mass, sameAtoms]
  change QProb.Equiv (((path m).map outcome).probVal event) ((original.map outcome).probVal event)
  refine QProb.equiv_trans ((path m).map_probVal outcome event) ?_
  apply QProb.equiv_trans _ (QProb.equiv_symm (original.map_probVal outcome event))
  simp only [QProb.Equiv, probVal, sameAtoms, sameTotal]

/-- Restricting the tilt to its leading face yields the claimed limit
under the same readout. The strict theorem in the example guarantees
that this limit is never realized by an original supported model. -/
theorem powerPath_limit :
    (⟨(base.conditionOn (exposedFace cost) leading).map outcome⟩ : Distro Outcome).SameLaw reference := by
  apply Distro.sameLaw_of_pmf
  intro value
  cases value <;> decide +kernel

end Thesis.Examples.TwoSwitchConditionalEntropy
