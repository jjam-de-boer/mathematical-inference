import Thesis.Probability.Distros.EqualEntropyLearnability
import Thesis.Probability.Distros.Reweight

/-!
A finite stochastic experiment can have multiple information-maximizing
prior laws even when every sampling row differs. Two disjoint pairs of
rows admit different prior masses yielding the same uniform output.
All rows have entropy one bit. This checks the distinction between
uniqueness of the optimizing transcript law and the class weights.
-/

namespace Thesis.Examples.LearnabilityNonunique

open Probability Probability.Distros

private def grid : EntropyGrid (Fin 4) := ⟨List.finRange 4, finRange_nodup 4⟩

private def row (label : Fin 4) : Distro (Fin 4) :=
  if label == 0 then ofWeightedAtoms [(0,1),(1,1)] (by decide)
  else if label == 1 then ofWeightedAtoms [(2,1),(3,1)] (by decide)
  else if label == 2 then ofWeightedAtoms [(0,1),(2,1)] (by decide)
  else ofWeightedAtoms [(1,1),(3,1)] (by decide)

private def study : StochasticStudy (Fin 4) (Fin 4) :=
  ⟨grid, row, fun _ atom _ _ => List.mem_finRange atom.1⟩

private def first : Distro (Fin 4) := ofWeightedAtoms [(0,1),(1,1)] (by decide)
private def second : Distro (Fin 4) := ofWeightedAtoms [(2,1),(3,1)] (by decide)

private theorem allCost : ∀ i, ExactLog.Equiv ((study.row i).entropy study.grid (study.supports i))
    (ExactLog.log (PositiveRatio.ofNat 2 (by decide))) := by
  decide +kernel

private theorem firstOutput : (study.output first).SameLaw (grid.uniform (by decide)) := by
  apply Distro.sameLaw_of_pmf
  decide +kernel

private theorem secondOutput : (study.output second).SameLaw (grid.uniform (by decide)) := by
  apply Distro.sameLaw_of_pmf
  decide +kernel

/-- Every distinct pair of rows has some outcome with different mass. -/
theorem rows_distinguishable :
    ∀ i j : Fin 4, i ≠ j → ∃ y : Fin 4, ¬ QProb.Equiv ((row i).pmf y) ((row j).pmf y) := by
  decide +kernel

theorem distinct_optimal_priors :
    (¬ first.SameLaw second) ∧
    ∀ p : Distro (Fin 4), ExactLog.LE (study.gain p) (study.gain first) ∧
      ExactLog.LE (study.gain p) (study.gain second) := by
  refine ⟨?_, fun p => ⟨(study.uniform_output_optimal first p (by decide) _ allCost firstOutput).1,
    (study.uniform_output_optimal second p (by decide) _ allCost secondOutput).1⟩⟩
  intro same
  have mismatch : ¬ QProb.Equiv (first.pmf 0) (second.pmf 0) := by decide +kernel
  exact mismatch (same (FiniteProbRecord.singletonEvent 0))

end Thesis.Examples.LearnabilityNonunique
