import Thesis.Probability.Distros.IndependentConditionalRanges

namespace Thesis.Probability.Examples.IndependentConditionalRanges

open Distros FiniteProduct

/-!
# Interpolation across a null intermediate product

Both coordinates are independent unrestricted bits. Evidence is agreement
of the bits, and the query asks whether the first bit is true. The two
constant products, false/false and true/true, are supported and attain zero
and one. Replacing just the first factor of the lower product by the upper
factor makes evidence null. The coordinatewise mixture path nevertheless
returns supported products attaining one third and two thirds, testing
each route to the common midpoint.
-/

private def bitProblem : PartialMomentProblem Bool :=
  ⟨[false, true], false, by decide, by decide, []⟩

private def freeBits : IndependentMomentProblem (fun _ : Fin 2 => Bool) where
  localProblem := fun _ => bitProblem
  exactMoments := by
    intro index row member
    exact False.elim (List.not_mem_nil member)
  alphabet := fun _ => [false, true]
  complete := fun _ bit => by cases bit <;> decide
  decEq := fun _ => inferInstance

private def constantFactors (bit : Bool) : IndependentMomentProblem.Factors (fun _ : Fin 2 => Bool) :=
  fun _ => ⟨[(bit, 1)], 1, Nat.zero_lt_one, rfl⟩

private def agreement : Event (Fin 2 → Bool) := fun unit => unit 0 == unit 1

private def firstTrue : Event (Fin 2 → Bool) := fun unit => unit 0

private def endpoint (bit : Bool) : IndependentMomentProblem.SupportedFactors agreement :=
  ⟨constantFactors bit, by cases bit <;> decide +kernel⟩

private theorem endpoint_fits (bit : Bool) : freeBits.Fits (endpoint bit).val := by
  intro index
  constructor
  · intro atom _ _
    exact freeBits.complete index atom.1
  · intro constraint member
    exact False.elim (List.not_mem_nil member)

theorem direct_factor_change_loses_evidence :
    ¬ (record 2 (fun _ => Bool)
      (replaceFactor (constantFactors false) 0 (constantFactors true 0))).EventPositive agreement := by
  decide +kernel

private def oneThird : QProb := ⟨1, 3, by decide⟩

private def attained :=
  freeBits.pointBetween agreement (endpoint false) (endpoint true)
    (endpoint_fits false) (endpoint_fits true) firstTrue oneThird (by decide +kernel) (by decide +kernel)

theorem computes_intermediate_probability :
    QProb.Equiv (attained.val.conditionalValue firstTrue) oneThird := by
  decide +kernel

private def twoThirds : QProb := ⟨2, 3, by decide⟩

private def attainedFromUpper :=
  freeBits.pointBetween agreement (endpoint false) (endpoint true)
    (endpoint_fits false) (endpoint_fits true) firstTrue twoThirds (by decide +kernel) (by decide +kernel)

theorem computes_intermediate_probability_from_upper :
    QProb.Equiv (attainedFromUpper.val.conditionalValue firstTrue) twoThirds := by
  decide +kernel

end Thesis.Probability.Examples.IndependentConditionalRanges
