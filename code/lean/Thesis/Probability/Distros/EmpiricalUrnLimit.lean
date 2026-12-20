import Thesis.Probability.Distros.EmpiricalUrnGap
import Thesis.Probability.Distros.CategoricalProduct
import Thesis.Probability.PolynomialGeometricDecay
import Thesis.Probability.Distros.EntropyUniform
import Thesis.Probability.Distros.RelativeEntropyRefinement

/-!
A conditional concentration guarantee expressed on the histogram of
actual independent urn draws. At any sufficiently large admissible
size, an available feasible type suffices to suppress every other
type at a fixed positive KL gap. If near-minimizing feasible witnesses
are available along a sequence, this gives KL concentration along
that sequence. An exact conditioning event at another sample size can
have zero mass. The theorem only conditions when it has a witness.
-/

namespace Thesis.Probability.Distros

open ExactLog Combinatorics FiniteProbRecord

/-- At sizes admitting a feasible supported type, the conditional
probability of a KL-separated region has the requested tolerance.
The all-positive sampling base and its quantitative size are explicit. -/
theorem categorical_occupancy_concentrates
    (weights best : List Nat) (positive : 0 < weights.sum) (nPos : 0 < best.sum)
    (fits : SupportedType best weights) (evidence bad : Event (List Nat)) (feasible : evidence best = true)
    (base : PositiveRatio) (baseStrict : base.den < base.num)
    (tolerance : QProb) (tolerancePositive : 0 < tolerance.num)
    (large : let k := weights.length + weights.length + 1
      k * (k ^ (weights.length + weights.length) * base.den ^ k) * tolerance.den ≤ best.sum)
    (separation : ∀ atom ∈ (multinomialDistro best.sum weights positive).record.atoms,
      0 < atom.2 → (evidence atom.1 && bad atom.1) = true →
      ∃ support : SupportedType atom.1 weights, ∀ live : 0 < atom.1.sum,
      LE (add (log base) (fits.empiricalKL nPos positive)) (support.empiricalKL live positive)) :
    let draw := categoricalOccupancyDistro best.sum weights positive
    ∃ support : draw.record.EventPositive evidence,
    QProb.LE ((draw.conditionOn evidence support).record.probVal bad) tolerance := by
  let iid := categoricalOccupancyDistro best.sum weights positive
  have law := multinomial_categorical_correspondence best.sum weights positive
  obtain ⟨supported, tail⟩ := empirical_KL_tail weights best positive nPos fits evidence bad feasible base separation
  have iidLive : iid.record.EventPositive evidence := (QProb.equiv_num_pos_iff (law evidence)).mpr supported
  refine ⟨iidLive, ?_⟩
  have compared := QProb.le_congr (QProb.equiv_symm (law.conditionOn evidence iidLive supported bad)) (QProb.equiv_refl _) tail
  refine QProb.le_trans compared ?_
  have decay := base.decay_below baseStrict (weights.length + weights.length) best.sum tolerance tolerancePositive large
  simpa only [Nat.pow_add, PositiveRatio.pow] using decay

/-- For an empirical type presented as a law on the outcome grid,
uniform fair tickets turn the operational KL score into log-cardinality
minus Shannon entropy. The pairs hypothesis is the stated mapping of
colour counts to the actual law's singleton masses. -/
theorem empirical_uniform_maxEnt {A : Type u} [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ grid.cells))
    {counts weights : List Nat} (fits : SupportedType counts weights) (nPos : 0 < counts.sum) (wPos : 0 < weights.sum)
    (pairs : SupportedType.normalizedPairs counts.sum weights.sum nPos wPos counts weights =
      grid.cells.map (fun cell => (law.pmf cell, (grid.uniform nonempty).pmf cell))) :
    Equiv (fits.empiricalKL nPos wPos)
      (sub (log (PositiveRatio.ofNat grid.cells.length nonempty)) (law.entropy grid support)) := by
  let uniform := grid.uniform nonempty
  have refSupport := grid.uniform_support nonempty
  have refPositive := grid.uniform_positive nonempty
  have absolute : law.GridAbsolutelyContinuous uniform grid := fun cell member _ => refPositive cell member
  have formula := fits.empiricalKL_eq_finiteKLSum nPos wPos
  rw [pairs] at formula
  have uniformScore := law.crossEntropy_constant uniform (uniform.positiveGrid grid)
    (absolute.support support) (uniform.positiveGrid_support grid refSupport)
    (uniform.positiveGrid_positive grid) ⟨1, grid.cells.length, nonempty⟩ Nat.zero_lt_one (fun cell member => by
      have listed := ((uniform.mem_positiveGrid grid cell).mp member).1
      rw [show uniform = grid.uniform nonempty from rfl, grid.uniform_pmf nonempty cell listed]
      exact QProb.equiv_refl _)
  exact equiv_trans formula <| equiv_trans
    (equiv_symm (law.relativeEntropyOnSupport_eq_gridSum uniform grid support refSupport absolute)) <|
    equiv_trans (law.relativeEntropyOnSupport_cross_sub uniform grid support refSupport absolute)
      (add_congr uniformScore (equiv_refl _))

end Thesis.Probability.Distros
