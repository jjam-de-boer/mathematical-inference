import Thesis.Probability.Distros.IndependentConditionalBounds

namespace Thesis.Probability.Examples.IndependentMomentBounds

open Distros

/-!
# Attained bounds for a genuinely joint signed readout

The first bit is unrestricted and the second has mass 2/3 at true.
The readout is zero at a false second bit. At a true second bit it
returns -1 or 2 according to the first bit. Optimizing over independent
fitted laws must attain -2/3 and 4/3, each at a deterministic first bit.
-/

private def localProblem (index : Fin 2) : PartialMomentProblem Bool :=
  ⟨[false, true], false, by decide, by decide,
    if index.val = 0 then []
    else [MomentInterval.exact (fun bit => if bit then 1 else 0) ⟨2, 3, by decide⟩]⟩

private def fittedBits : IndependentMomentProblem (fun _ : Fin 2 => Bool) where
  localProblem := localProblem
  exactMoments := by
    intro index constraint member
    change constraint ∈ (if index.val = 0 then [] else [_]) at member
    by_cases first : index.val = 0
    · rw [if_pos first] at member
      exact False.elim (List.not_mem_nil member)
    · rw [if_neg first] at member
      have same := List.mem_singleton.mp member
      cases same
      exact SignedRatio.equiv_refl _
  alphabet := fun _ => [false, true]
  complete := fun _ bit => by cases bit <;> decide
  decEq := fun _ => inferInstance

private def readout (unit : Fin 2 → Bool) : SignedRatio :=
  if unit 1 then ⟨if unit 0 then 2 else -1, 1, Nat.zero_lt_one⟩ else SignedRatio.zero

private def correctEndpoints : Bool :=
  match fittedBits.solveBounds readout with
  | .incompatible _ => false
  | .bounded sharp =>
      decide (SignedRatio.Equiv (IndependentMomentProblem.mean sharp.lowerFactors readout) ⟨-2, 3, by decide⟩) &&
        decide (SignedRatio.Equiv (IndependentMomentProblem.mean sharp.upperFactors readout) ⟨4, 3, by decide⟩)

theorem attains_signed_product_endpoints : correctEndpoints = true := by
  decide +kernel

/-- Conditioning on the second bit being true leaves the first bit free.
The evidence has exact probability 2/3 throughout the fitted class. -/
private def correctConditionalEndpoints : Bool :=
  let event := fun (unit : Fin 2 → Bool) => unit 0
  match fittedBits.solveConditionalBounds (fun unit => unit 1) event with
  | .unsupported _ => false
  | .bounded sharp =>
      decide (QProb.Equiv (sharp.lower.conditionalValue event) QProb.zero) &&
        decide (QProb.Equiv (sharp.upper.conditionalValue event) QProb.one)

theorem attains_proper_evidence_endpoints : correctConditionalEndpoints = true := by
  decide +kernel

end Thesis.Probability.Examples.IndependentMomentBounds
