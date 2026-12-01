import Thesis.CausalTransport.CliqueDistrictEventBounds

namespace Thesis.Causality.Examples.CliqueDistrictEventBounds

open Probability

/-!
# Sharp bounds at an observationally null action across districts

Two singleton districts share a directed edge from the first bit to the
second bit. Observationally both bits are always false. The action
setting the first bit to true exercises an unseen mechanism row of the
second district. The native solver must return fitted models attaining
both zero and one for the probability that the second bit is true.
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

private def secondTrue : Event signature.Assignment := fun values => values ⟨1, by decide⟩

private def checkEndpoints : Bool :=
  match districts.solveEventBounds observed forceFirst secondTrue with
  | .incompatible _ => false
  | .bounded sharp =>
      decide (QProb.Equiv (sharp.lowerModel.model.interventionalValue forceFirst secondTrue) QProb.zero) &&
        decide (QProb.Equiv (sharp.upperModel.model.interventionalValue forceFirst secondTrue) QProb.one)

theorem attains_null_action_endpoints : checkEndpoints = true := by
  decide +kernel

end Thesis.Causality.Examples.CliqueDistrictEventBounds
