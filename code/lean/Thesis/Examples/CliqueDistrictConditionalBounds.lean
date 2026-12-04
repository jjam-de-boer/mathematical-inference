import Thesis.CausalTransport.CliqueDistrictConditionalBounds

namespace Thesis.Causality.Examples.CliqueDistrictConditionalBounds

open Probability

/-!
# Sharp conditional bounds with mixed evidence support

The first bit is a parent of the second, and each has its own district.
Both bits are observationally false. Setting the first bit to true
can leave the second bit false or make it true. Conditioning on the
second bit being true therefore has mixed support and identifies its
own probability as one among supported models.
-/

private def signature : ObservedSignature where
  count := 2
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := fun _ value => by cases value <;> decide
  value_nodup := fun _ => by decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun first second => decide (first.val < second.val)
  directed_earlier := by
    intro _ _ edge
    exact of_decide_eq_true edge

private def graph : ObservedGraph signature where
  bidirected := fun _ _ => false
  bidirected_symmetric := id
  bidirected_irreflexive := fun _ => rfl

private def districts : CliqueDistrictPartition graph :=
  ⟨2, id, fun _ _ => ⟨Bool.noConfusion, fun pair => False.elim (pair.1 pair.2)⟩⟩

private def observed : FiniteProbRecord signature.Assignment :=
  ⟨[(fun _ => false, 1)], 1, Nat.zero_lt_one, rfl⟩

private def forceFirst : HardIntervention signature :=
  (HardIntervention.empty signature).set ⟨0, by decide⟩ true

private def evidence : Event signature.Assignment := fun values => values ⟨1, by decide⟩

private def checkMixedEndpoints : Bool :=
  match districts.solveConditionalBounds observed forceFirst evidence evidence with
  | .bounded sharp (.mixed ..) =>
      decide (QProb.Equiv (sharp.lower.conditionalValue evidence) QProb.one) &&
        decide (QProb.Equiv (sharp.upper.conditionalValue evidence) QProb.one)
  | _ => false

theorem identifies_supported_value_with_null_models : checkMixedEndpoints = true := by
  decide +kernel

private def outcomeGrid : Distros.EntropyGrid Bool := ⟨[false, true], by decide⟩

private theorem outcomeComplete (outcome : Bool) : outcome ∈ outcomeGrid.cells := by
  cases outcome <;> decide

private def checkMixedEntropyMinimum : Bool :=
  match districts.solveConditionalEntropyMinimum observed forceFirst evidence evidence outcomeGrid outcomeComplete with
  | .minimum sharp (.mixed ..) =>
      decide (ExactLog.Equiv (sharp.minimizer.readoutEntropy evidence outcomeGrid outcomeComplete) ExactLog.zero)
  | _ => false

private def checkUnsupportedEntropyMinimum : Bool :=
  match districts.solveConditionalEntropyMinimum observed (HardIntervention.empty signature)
      evidence evidence outcomeGrid outcomeComplete with
  | .unsupported .. => true
  | _ => false

-- The supported models make the evidence bit constant. The same
-- recorded data have no entropy conditional on this bit at observation.
#guard checkMixedEntropyMinimum
#guard checkUnsupportedEntropyMinimum

private def upperTolerance : QProb := ⟨1, 4, by decide⟩

private def checkMixedEntropyUpper : Bool :=
  match districts.solveConditionalEntropyUpper observed forceFirst evidence evidence outcomeGrid outcomeComplete
      upperTolerance (by decide) with
  | .bounded sharp (.mixed ..) =>
      decide (ExactLog.Equiv (sharp.witness.readoutEntropy evidence outcomeGrid outcomeComplete) ExactLog.zero) &&
      decide (SignedRatio.LE (SignedRatio.sub sharp.upper sharp.lower) upperTolerance.toSignedRatio)
  | _ => false

private def checkUnsupportedEntropyUpper : Bool :=
  match districts.solveConditionalEntropyUpper observed (HardIntervention.empty signature)
      evidence evidence outcomeGrid outcomeComplete upperTolerance (by decide) with
  | .unsupported .. => true
  | _ => false

-- These cases run the native entry point, including reconstruction
-- of a supported mixed-class witness and the always-null branch.
#guard checkMixedEntropyUpper
#guard checkUnsupportedEntropyUpper


end Thesis.Causality.Examples.CliqueDistrictConditionalBounds
