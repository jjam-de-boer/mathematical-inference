import Thesis.Probability.Distros.FiniteGridMoments
import Thesis.Probability.FiniteProductReplacement
import Thesis.Probability.FiniteRationalProductMean

namespace Thesis.Probability.FiniteProduct

open Distros

/-!
# Rational readouts are linear in the replaced source

Use the original product law as a background. Overwrite one coordinate
with a new draw, independently of that background. The old coordinate
is ignored by the readout, and the resulting record has exactly the
product law of the updated factors. Its mean is the integral, over the
new factor alone, of the readout with each of its values installed in
turn. These coefficients also exist for values with zero original mass.
-/

private theorem mean_of_same_events [DecidableEq A] (left right : FiniteProbRecord A)
    (cells : List A) (distinct : cells.Nodup) (complete : ∀ a, a ∈ cells)
    (events : ∀ event, QProb.Equiv (left.probVal event) (right.probVal event))
    (readout : A → SignedRatio) :
    SignedRatio.Equiv (left.rationalMean readout) (right.rationalMean readout) := by
  let l : Distro A := ⟨left⟩
  let r : Distro A := ⟨right⟩
  have lMean := l.rationalExpectation_grid_pmf cells distinct
    (fun atom _ _ => complete atom.1) readout
  have rMean := r.rationalExpectation_grid_pmf cells distinct
    (fun atom _ _ => complete atom.1) readout
  refine SignedRatio.equiv_trans lMean (SignedRatio.equiv_trans ?_ (SignedRatio.equiv_symm rMean))
  apply SignedRatio.listSum_map_congr
  intro value
  exact SignedRatio.mul_congr (QProb.toSignedRatio_congr (events (FiniteProbRecord.singletonEvent value)))
    (SignedRatio.equiv_refl _)

/-- The coefficient of a candidate value is its mean readout over the
unchanged background, evaluated by overwriting the selected coordinate. -/
def IndependentLaw.coordinateReadout {Value : Fin n → Type u} (original : IndependentLaw Value)
    (chosen : Fin n) (readout : Assignment n Value → SignedRatio) (value : Value chosen) : SignedRatio :=
  original.prior.rationalMean (fun background => readout (replaceCoordinate chosen value background))

/-- The canonical product after a replacement integrates exactly as a
one-factor mean with fixed rational coefficients. -/
theorem IndependentLaw.canonical_replace_mean {Value : Fin n → Type u}
    (original : IndependentLaw Value) (values : (i : Fin n) → List (Value i))
    (complete : ∀ i value, value ∈ values i) (decEq : (i : Fin n) → DecidableEq (Value i))
    (chosen : Fin n) (replacement : FiniteProbRecord (Value chosen))
    (readout : Assignment n Value → SignedRatio) :
    SignedRatio.Equiv ((original.replace chosen replacement).canonical.prior.rationalMean readout)
      (replacement.rationalMean (original.coordinateReadout chosen readout)) := by
  letI : DecidableEq (Assignment n Value) := assignmentDecidableEq n Value decEq
  let installed := original.replace chosen replacement
  let cells := deduplicate (enumeration n Value values)
  have cellsComplete (unit : Assignment n Value) : unit ∈ cells :=
    (mem_deduplicate _ _).mpr (enumeration_complete n Value values complete unit)
  refine SignedRatio.equiv_trans
    (mean_of_same_events installed.canonical.prior installed.prior cells (deduplicate_nodup _) cellsComplete
      (canonical_probVal installed values complete decEq) readout) ?_
  change SignedRatio.Equiv
    (((replacement.product original.prior).map (fun pair => replaceCoordinate chosen pair.1 pair.2)).rationalMean readout) _
  rw [FiniteProbRecord.rationalMean_map]
  exact FiniteProbRecord.rationalMean_product_iterated replacement original.prior _

end Thesis.Probability.FiniteProduct
