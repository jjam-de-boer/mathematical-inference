import Thesis.Probability.Distros.UncertaintyRefinement

/-!
Characterize rational Shannon entropy from the explicit uncertainty axioms.

Deleting zero-count alternatives in place extends positive-count refinement
uniqueness to all count vectors. The statements retain the original input.
Every normalized rational vector has a computed common-count presentation,
so representation invariance transfers equality to arbitrary vectors.
Comparison with the Shannon instance then identifies every admissible measure
with entropy, and the distribution corollary agrees with aggregated grid
entropy while permitting null record outliers.
-/

namespace Thesis.Probability.UncertaintyMeasure
open ProbabilityVector

/-- Uniqueness of rational uncertainty from the stated requirements. The
argument compares arbitrary admissible measures, without assuming either
one is already given by a logarithmic entropy formula. -/
theorem unique (first second : UncertaintyMeasure) (vector : ProbabilityVector) :
    ExactLog.Equiv (first.value vector) (second.value vector) := by
  let presentation := vector.countPresentation
  have firstSame := first.representation
    (ofCounts presentation.counts presentation.den presentation.den_pos presentation.mass) vector presentation.represents
  have secondSame := second.representation
    (ofCounts presentation.counts presentation.den presentation.den_pos presentation.mass) vector presentation.represents
  exact ExactLog.equiv_trans (ExactLog.equiv_symm firstSame)
    (ExactLog.equiv_trans (counts_unique first second presentation.counts presentation.den presentation.den_pos presentation.mass) secondSame)

/-- Shannon's formula is the unique uncertainty satisfying the explicit
rational grouping, ordering, representation and fair-bit requirements. -/
theorem characterization (measure : UncertaintyMeasure) (vector : ProbabilityVector) :
    ExactLog.Equiv (measure.value vector) vector.entropy := measure.unique UncertaintyMeasure.shannon vector

/-- The characterization agrees with the existing distribution entropy,
computed on aggregated observable cells and allowing null record outliers. -/
theorem distro_characterization [DecidableEq A] (measure : UncertaintyMeasure)
    (law : Distros.Distro A) (grid : Distros.EntropyGrid A)
    (support : law.AlmostSurely (fun value => value ∈ grid.cells)) :
    ExactLog.Equiv (measure.value (ofDistro law grid support)) (law.entropy grid support) := by
  have result := measure.characterization (ofDistro law grid support)
  rw [ofDistro_entropy] at result
  exact result

end Thesis.Probability.UncertaintyMeasure
