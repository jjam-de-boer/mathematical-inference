import Thesis.Probability.Distros.EntropyUniform
import Thesis.Probability.Distros.Pinsker

/-!
# From information accuracy to a uniform class law

If an experiment can learn a uniform class law within an information
deficit `gap`, a prior that is within `loss` of that performance is
close to the uniform class law. The conclusion is about total
variation of class masses. Refinements inside experimentally identical
classes do not enter the bound.

The assumptions are numerical statements about a declared information
objective. They can come from decoding bounds for repeated experiments
or from exact comparisons in one experiment. The theorem does not
assume identifiability of the original fine hypotheses.
-/

namespace Thesis.Probability.Distros

open ConstructiveReal

/-- Finite-sample stability from a certified lower information bound at
the uniform prior and the entropy upper bound for the candidate prior. -/
theorem uniform_classes_of_information_bounds {C : Type u} [DecidableEq C]
    (grid : EntropyGrid C) (nonempty : 0 < grid.cells.length)
    (prior : Distro C) (supported : prior.AlmostSurely (fun c => c ∈ grid.cells))
    (uniformGain candidateGain gap loss : ExactLog)
    (learns : ExactLog.LE (ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty)) (ExactLog.add uniformGain gap))
    (near : ExactLog.LE uniformGain (ExactLog.add candidateGain loss))
    (entropyBound : ExactLog.LE candidateGain (prior.entropy grid supported)) :
    let distance := ofSignedRatio (prior.totalVariation (grid.uniform nonempty) grid).toSignedRatio
    LE (mul distance distance)
      (mul (ExactLog.add loss gap).interpret (mul lnTwo (ofSignedRatio ⟨1, 2, by decide⟩))) := by
  let uniform := grid.uniform nonempty
  have refSupport := grid.uniform_support nonempty
  have refPositive := grid.uniform_positive nonempty
  have absolute : prior.GridAbsolutelyContinuous uniform grid := fun c listed _ => refPositive c listed
  let card := ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty)
  let entropy := prior.entropy grid supported
  let slack := ExactLog.add loss gap
  have compared : ExactLog.LE card (ExactLog.add entropy slack) := by
    refine ExactLog.le_trans learns ?_
    have moved := (ExactLog.add_le_add_right_iff _ _ gap).mpr
      (ExactLog.le_trans near (ExactLog.add_le_add entropyBound (ExactLog.le_refl _)))
    rw [ExactLog.add_assoc] at moved
    exact moved
  have small : ExactLog.LE (ExactLog.sub card entropy) slack := by
    have order := (ExactLog.add_le_add_right_iff _ _ (ExactLog.neg entropy)).mpr compared
    have simplify : ExactLog.Equiv (ExactLog.add (ExactLog.add entropy slack) (ExactLog.neg entropy)) slack := by
      rw [ExactLog.add_assoc]
      exact ExactLog.add_sub_cancel slack entropy
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) simplify).mp order
  have uniformScore := prior.crossEntropy_constant uniform (uniform.positiveGrid grid)
    (absolute.support supported) (uniform.positiveGrid_support grid refSupport)
    (uniform.positiveGrid_positive grid) ⟨1, grid.cells.length, nonempty⟩ Nat.zero_lt_one (fun c member => by
      have listed := ((uniform.mem_positiveGrid grid c).mp member).1
      rw [show uniform = grid.uniform nonempty from rfl, grid.uniform_pmf nonempty c listed]
      exact QProb.equiv_refl _)
  have asKL := ExactLog.equiv_trans
    (prior.relativeEntropyOnSupport_cross_sub uniform grid supported refSupport absolute)
    (ExactLog.add_congr uniformScore (ExactLog.equiv_refl _))
  have smallKL := (ExactLog.le_congr (ExactLog.equiv_symm asKL) (ExactLog.equiv_refl _)).mp small
  have bounded := (ExactLog.interpret_le_iff _ _).mpr smallKL
  have halfPositive : LE zero (ofSignedRatio ⟨1, 2, by decide⟩) :=
    (ofSignedRatio_le_iff SignedRatio.zero _).mpr (by decide)
  have lnPositive : LE zero lnTwo := le_trans
    ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
      RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower
  exact le_trans (prior.pinsker_bits uniform grid supported refSupport absolute)
    (mul_le_mul_nonnegative_right (mul_nonnegative lnPositive halfPositive) bounded)

end Thesis.Probability.Distros
