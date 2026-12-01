import Thesis.Probability.Distros.FiniteProductRationalResponse
import Thesis.Probability.Distros.PartialMomentSupportBounds

namespace Thesis.Probability.Distros.PartialMomentProblem

open FiniteProduct

/-!
# Replace one fitted factor by a catalogue law

Keep every background factor fixed and read the chosen factor's expected
readout as a rational linear objective on its probability grid. The
support-face theorem supplies upper and lower catalogue candidates for
this objective. The replacement samples from the new factor and keeps
independence, including when a previously absent table gains weight.
-/

/-- The representative is realized on the original outcome grid with
the same fitting moments as its feasible coordinate vector. -/
def lawOfSupportPoint (problem : PartialMomentProblem A) (point : problem.SupportPoint) :
    problem.CompatibleLaw :=
  problem.lawOfVector point.2.values point.2.feasible

/-- Integrating an ordinary fitted law is the rational objective on its
grid masses. This accepts duplicate atom occurrences and explicit zeros. -/
theorem gridObjective_iff_mean [DecidableEq A] (problem : PartialMomentProblem A)
    (law : Distro A) (supported : law.AlmostSurely (fun cell => cell ∈ problem.cells)) (readout : A → SignedRatio) :
    SignedRatio.Equiv (law.rationalExpectation readout)
      (rationalObjective (fun i => readout (problem.cells.getD i.val problem.default))
        (gridMasses law problem.cells problem.default)) := by
  unfold rationalObjective gridMasses
  refine SignedRatio.equiv_trans (law.rationalExpectation_grid_pmf problem.cells problem.distinct supported readout) ?_
  have commuted := SignedRatio.listSum_map_congr problem.cells
    (fun cell => SignedRatio.mul (law.pmf cell).toSignedRatio (readout cell))
    (fun cell => SignedRatio.mul (readout cell) (law.pmf cell).toSignedRatio)
    (fun _ => SignedRatio.mul_comm _ _)
  rw [finRange_getD_map problem.cells problem.default (fun cell =>
    SignedRatio.mul (readout cell) (law.pmf cell).toSignedRatio)]
  exact commuted

theorem supportPointObjective_iff_mean (problem : PartialMomentProblem A) (point : problem.SupportPoint)
    (readout : A → SignedRatio) :
    SignedRatio.Equiv ((problem.lawOfSupportPoint point).distro.rationalExpectation readout)
      (rationalObjective (fun i => readout (problem.cells.getD i.val problem.default)) point.2.values) := by
  refine SignedRatio.equiv_trans (simplexGrid_expectation problem.cells problem.default point.2.values
    point.2.feasible.1 problem.nonempty readout) ?_
  apply SignedRatio.listSum_map_congr
  intro i
  exact SignedRatio.mul_comm _ _

section Product

variable {Value : Fin n → Type u}
variable (original : IndependentLaw Value) (alphabet : (i : Fin n) → List (Value i))
variable (complete : ∀ i value, value ∈ alphabet i) (decEq : (i : Fin n) → DecidableEq (Value i))
variable (chosen : Fin n) (readout : Assignment n Value → SignedRatio)
variable (problem : PartialMomentProblem (Value chosen))

include alphabet complete decEq

private theorem original_mean_as_grid
    (supported : (⟨original.factor chosen⟩ : Distro (Value chosen)).AlmostSurely (fun cell => cell ∈ problem.cells)) :
    SignedRatio.Equiv (original.canonical.prior.rationalMean readout)
      (rationalObjective (fun i =>
        original.coordinateReadout chosen readout (problem.cells.getD i.val problem.default))
        (letI := decEq chosen; gridMasses ⟨original.factor chosen⟩ problem.cells problem.default)) := by
  letI := decEq chosen
  have asMean := original.canonical_replace_mean alphabet complete decEq chosen (original.factor chosen) readout
  change SignedRatio.Equiv ((record n Value (replaceFactor original.factor chosen (original.factor chosen))).rationalMean readout)
    ((original.factor chosen).rationalMean (original.coordinateReadout chosen readout)) at asMean
  rw [replaceFactor_self] at asMean
  exact SignedRatio.equiv_trans asMean
    (problem.gridObjective_iff_mean ⟨original.factor chosen⟩ supported (original.coordinateReadout chosen readout))

private theorem replacement_mean_as_grid (point : problem.SupportPoint) :
    SignedRatio.Equiv
      ((original.replace chosen (problem.lawOfSupportPoint point).distro.record).canonical.prior.rationalMean readout)
      (rationalObjective (fun i =>
        original.coordinateReadout chosen readout (problem.cells.getD i.val problem.default)) point.2.values) :=
  SignedRatio.equiv_trans (original.canonical_replace_mean alphabet complete decEq chosen
    (problem.lawOfSupportPoint point).distro.record readout)
    (problem.supportPointObjective_iff_mean point (original.coordinateReadout chosen readout))

/-- The selected factor can be moved to a catalogue law without
decreasing any supplied joint rational readout. -/
theorem replaceWithSupportPoint_upper (exactMoments : problem.HasExactMoments)
    (supported : (⟨original.factor chosen⟩ : Distro (Value chosen)).AlmostSurely (fun cell => cell ∈ problem.cells))
    (moments : ∀ c ∈ problem.intervals, c.LawHolds ⟨original.factor chosen⟩) :
    ∃ point ∈ problem.supportPoints, SignedRatio.LE (original.canonical.prior.rationalMean readout)
      ((original.replace chosen (problem.lawOfSupportPoint point).distro.record).canonical.prior.rationalMean readout) := by
  letI := decEq chosen
  let law : Distro (Value chosen) := ⟨original.factor chosen⟩
  let coefficients := fun i : Fin problem.cells.length =>
    original.coordinateReadout chosen readout (problem.cells.getD i.val problem.default)
  obtain ⟨point, listed, upper⟩ := problem.supportPoints_rational_upper exactMoments coefficients _
    (problem.vectorOfLaw law supported moments)
  exact ⟨point, listed, (SignedRatio.le_congr
    (original_mean_as_grid original alphabet complete decEq chosen readout problem supported)
    (replacement_mean_as_grid original alphabet complete decEq chosen readout problem point)).mpr upper⟩

/-- The same catalogue supplies a replacement without increasing the
joint readout. Its other factors are still exactly the original records. -/
theorem replaceWithSupportPoint_lower (exactMoments : problem.HasExactMoments)
    (supported : (⟨original.factor chosen⟩ : Distro (Value chosen)).AlmostSurely (fun cell => cell ∈ problem.cells))
    (moments : ∀ c ∈ problem.intervals, c.LawHolds ⟨original.factor chosen⟩) :
    ∃ point ∈ problem.supportPoints, SignedRatio.LE
      ((original.replace chosen (problem.lawOfSupportPoint point).distro.record).canonical.prior.rationalMean readout)
      (original.canonical.prior.rationalMean readout) := by
  letI := decEq chosen
  let law : Distro (Value chosen) := ⟨original.factor chosen⟩
  let coefficients := fun i : Fin problem.cells.length =>
    original.coordinateReadout chosen readout (problem.cells.getD i.val problem.default)
  obtain ⟨point, listed, lower⟩ := problem.supportPoints_rational_lower exactMoments coefficients _
    (problem.vectorOfLaw law supported moments)
  exact ⟨point, listed, (SignedRatio.le_congr
    (replacement_mean_as_grid original alphabet complete decEq chosen readout problem point)
    (original_mean_as_grid original alphabet complete decEq chosen readout problem supported)).mpr lower⟩

end Product
end Thesis.Probability.Distros.PartialMomentProblem
