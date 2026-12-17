import Thesis.CausalTransport.CliqueParityExactChecker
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

end Thesis.Causality.Examples.CliqueParityExactChecker
