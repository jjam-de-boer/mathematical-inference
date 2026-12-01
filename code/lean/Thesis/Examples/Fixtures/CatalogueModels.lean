import Thesis.Causality.BinaryBowEndpoints
import Thesis.Causality.HardIntervention
import Thesis.Probability.Construction

/-!
# Finite model fixtures for the binary causal catalogue

All clients use the same copy-chain, independent fair pair and lower-endpoint
bow. The matched observational law has null off-diagonal cells. The explicit
intervention sets X to true and leaves Y's equation intact. This module owns
the shared model data and query used by the catalogue, sampling and agreement
examples.
-/

namespace Thesis.Causality.Examples.CatalogueInference

open Probability Probability.FiniteProduct BinaryBow

/-- Construct a binary assignment in the signature's fixed node order. -/
def xy (xv yv : Bool) : signature.Assignment :=
  fun i => if i.val = 0 then xv else yv

/-- The exact observational law puts equal mass on the two diagonal assignments and zero
mass off the diagonal. -/
def correlated : FiniteProbRecord signature.Assignment where
  atoms := [(xy false false, 1), (xy true true, 1)]
  den := 2
  den_pos := by decide
  total_mass := rfl

/-- The host arrow with no declared common cause. This is graph data, not a fully
parameterized SCM. -/
def chainGraph : ObservedGraph signature where
  bidirected := fun _ _ => false
  bidirected_symmetric := by intro _ _ h; cases h
  bidirected_irreflexive := fun _ => rfl

/-- Ask for the Y singleton risk under intervention on X, with disjoint action and
outcome sets checked explicitly. -/
def query : JointKernelQuery signature where
  outcome := NodeSet.singleton y
  action := NodeSet.singleton x
  action_outcome_disjoint := by
    intro i hx
    have : i = x := (NodeSet.singleton_eq_true_iff x i).mp hx
    subst this
    simp [NodeSet.singleton, x, y]

/-- Choose the queried action value and outcome value simultaneously as true. -/
def reference : signature.Assignment := xy true true

def fairBit : FiniteProbRecord Bool where
  atoms := [(false, 1), (true, 1)]
  den := 2
  den_pos := by decide
  total_mass := rfl

/-- One fair latent bit feeds X only; Y receives X through the directed mechanism. -/
def chainLatent : LatentExtension signature where
  count := 1
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> simp
  valueDecidableEq := fun _ => inferInstance
  incident := fun _ child => decide (child.val = 0)

/-- The actual unconfounded copy-chain has equations X = its fair source and Y = X. Hard
interventions override exactly their targeted equations. -/
def chainModel : ExactModel signature where
  latent := chainLatent
  factor := fun _ => fairBit
  prior := record 1 (fun _ => Bool) (fun _ => fairBit)
  product_law := record_rectangular_probVal 1 (fun _ => Bool) (fun _ => fairBit)
  mechanism := fun child parents inputs =>
    if hx : child = x then
      inputs ⟨0, by decide⟩ (by simp [chainLatent, hx, x])
    else
      parents x (by
        rcases node_cases child with same | same
        · exact (hx same).elim
        · simp [signature, x, y, same])

/-- Two private source coordinates, one incident to each observed node. -/
def indepLatent : LatentExtension signature where
  count := 2
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> simp
  valueDecidableEq := fun _ => inferInstance
  incident := fun l child => decide (l.val = child.val)

/-- The actual independent fair pair ignores the allowed directed edge. Its product
source law is proved explicitly. -/
def independenceModel : ExactModel signature where
  latent := indepLatent
  factor := fun _ => fairBit
  prior := record 2 (fun _ => Bool) (fun _ => fairBit)
  product_law := record_rectangular_probVal 2 (fun _ => Bool) (fun _ => fairBit)
  mechanism := fun child _parents inputs =>
    inputs ⟨child.val, child.isLt⟩ (by simp [indepLatent])

/-- Choose the actual lower-endpoint bow SCM, rather than treating its graph as a predictive law. -/
def bowLowerModelGen : ExactModel signature :=
  BinaryBow.model correlated false

/-- Set X to true while leaving Y's mechanism unchanged. -/
def doX : HardIntervention signature :=
  (HardIntervention.empty signature).set x true

/-- Chain interventional law under `do(X = true)`: point mass on `(true, true)`. -/
def chainDoLaw : FiniteProbRecord signature.Assignment :=
  chainModel.interventionalDist doX.value

end Thesis.Causality.Examples.CatalogueInference
