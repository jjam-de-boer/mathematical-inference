import Thesis.CausalTransport.CliqueParityFixedLawIdentification
import Thesis.Examples.FourCycleRationalFit

namespace Thesis.Causality.Examples.CliqueParityExactChecker

open Probability FourCycleRationalFit

/-!
# Exact fitting and rejection on the bidirected four-cycle

The incompatible law has arbitrarily accurate support-preserving
approximations. The second law has two fair edges. Contracting them
creates two parallel edges between the parts, with product mean (1/6).
The resulting (7/48) and (5/48) cells test rational reconstruction with
vanishing intermediate cut moments.
-/

private theorem triangleFree : graph.TriangleFree := by
  unfold ObservedGraph.TriangleFree
  decide +kernel

private theorem noDirected : ∀ first second : Fin 4, signature.directed first second = false :=
  fun _ _ => rfl

private def bits (a b c d : Bool) : Fin 4 → Bool := fun i => [a,b,c,d].get i

private def twoFairEdges : FiniteProbRecord signature.Assignment where
  atoms := [
    (bits false false false false, 7), (bits true true false false, 7),
    (bits false false true true, 7), (bits true true true true, 7),
    (bits false true true false, 5), (bits true false false true, 5),
    (bits true false true false, 5), (bits false true false true, 5)]
  den := 48
  den_pos := by decide
  total_mass := rfl

private def check (observed : FiniteProbRecord signature.Assignment)
    (even : (observed.probVal (parityMismatch (fun _ => id) false)).num = 0) :
    graph.ParityFitResult observed :=
  graph.solveParityFit triangleFree noDirected (fun _ => id) (fun _ => id) (fun _ _ => rfl) observed false even

theorem twoFairEdges_fit : (check twoFairEdges (by decide +kernel)).isFeasible = true := by
  decide +kernel

theorem irrationalCycle_refuted : (check observed (by decide +kernel)).isFeasible = false := by
  decide +kernel

private def factual : HardIntervention signature := HardIntervention.empty signature

private def forceFirst : HardIntervention signature := factual.set 0 true

private def crossWorldQuery : CounterfactualQuery signature where
  outcome := .atom ⟨forceFirst.value, 1, true⟩
  condition := .conj (.atom ⟨factual.value, 0, false⟩) (.atom ⟨forceFirst.value, 2, false⟩)

private def nullWorldQuery : CounterfactualQuery signature where
  outcome := crossWorldQuery.outcome
  condition := .conj crossWorldQuery.condition (.atom ⟨forceFirst.value, 0, false⟩)

private def classify (query : CounterfactualQuery signature) : graph.ParityQueryResult twoFairEdges query :=
  graph.solveParityQuery triangleFree noDirected (fun _ => id) (fun _ => id)
    (fun _ _ => rfl) twoFairEdges false (by decide +kernel) query

/-- Two readings in the condition select twelve of forty-eight tickets.
Five of those also satisfy the outcome in the forced world. -/
theorem crossWorldQuery_identified :
    (match classify crossWorldQuery with
     | .identified value .. => decide (value.Equiv ⟨5, 12, by decide⟩)
     | _ => false) = true := by
  decide +kernel

/-- Adding a claim contrary to the hard setting makes the evidence null.
The classifier still returns a witness to the observational compatibility. -/
theorem nullWorldQuery_undefined :
    (match classify nullWorldQuery with
     | .undefined .. => true
     | _ => false) = true := by
  decide +kernel

end Thesis.Causality.Examples.CliqueParityExactChecker
