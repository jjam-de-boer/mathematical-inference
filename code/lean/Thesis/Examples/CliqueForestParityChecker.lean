import Thesis.CausalTransport.CliqueForestParityChecker

namespace Thesis.Causality.Examples.CliqueForestParityChecker

open Probability

/-!
Two bidirected triangles meet at a single articulation vertex. A
response on either triangle can change that vertex. The cut test must
recover both responses from their own changes, even when the changes at
the articulation cancel.
-/

private abbrev signature : ObservedSignature where
  count := 5
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  value_nodup := by intro _; decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by intro _ _ impossible; cases impossible

private def incident (clique : Fin 2) (vertex : Fin 5) : Bool :=
  if clique = 0 then decide (vertex.val ≤ 2) else decide (2 ≤ vertex.val)

private def graph : ObservedGraph signature where
  bidirected left right :=
    decide (left ≠ right) && ((incident 0 left && incident 0 right) ||
      (incident 1 left && incident 1 right))
  bidirected_symmetric := by decide +kernel
  bidirected_irreflexive := by decide +kernel

private def owner (root : Fin graph.cliqueRootCount) : Fin 2 :=
  if NodeSet.subsetBool (graph.cliqueRootMask root) (incident 0) then 0 else 1

private def side (clique : Fin 2) (pivot vertex : Fin 5) : Bool :=
  if pivot = 2 then incident (if clique = 0 then 1 else 0) vertex else decide (vertex = pivot)

private theorem sideOther :
    ∀ (clique : Fin 2) (pivot : Fin 5), incident clique pivot = true →
      ∀ other : Fin 2, other ≠ clique → ∀ vertex : Fin 5, incident other vertex = true →
        side clique pivot vertex = decide (pivot = 2) := by
  decide +kernel

private def forest : CliqueForest graph where
  count := 2
  incident := incident
  valid := by
    unfold ObservedGraph.IsClique
    decide +kernel
  owner := owner
  covers := by decide +kernel
  side := side
  ownSide := by decide +kernel
  otherSide clique pivot present other different :=
    ⟨decide (pivot = 2), sideOther clique pivot present other different⟩

private def emit (left right : Bool) : signature.Assignment := fun vertex =>
  if vertex = 0 then left else
    if vertex = 2 then Bool.xor left right else
      if vertex = 3 then right else false

private def independent : FiniteProbRecord signature.Assignment where
  atoms := [(emit false false, 2), (emit false false, 4), (emit true false, 3),
    (emit false true, 2), (emit true true, 1), (fun v => decide (v = 0), 0)]
  den := 12
  den_pos := by decide
  total_mass := by decide +kernel

private def correlated : FiniteProbRecord signature.Assignment where
  atoms := [(emit false false, 1), (emit true true, 1)]
  den := 2
  den_pos := by decide
  total_mass := by decide +kernel

private def check (observed : FiniteProbRecord signature.Assignment)
    (even : (observed.probVal (parityMismatch (fun _ => id) false)).num = 0) :
    graph.ParityFitResult observed :=
  forest.solveParityFit (fun _ _ => rfl) (fun _ => id) (fun _ => id)
    (fun _ _ => rfl) observed false even

/-- Independent biased responses fit, including a repeated cell and an
off-parity row carrying zero mass. -/
theorem independent_fits : (check independent (by decide +kernel)).isFeasible = true := by
  decide +kernel

/-- Here every supported row still has even parity, but the left and
right responses both equal the same fair bit. The product test rejects. -/
theorem correlated_refuted : (check correlated (by decide +kernel)).isFeasible = false := by
  decide +kernel

namespace Path

private abbrev pathSignature : ObservedSignature where
  count := 4
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  value_nodup := by intro _; decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by intro _ _ impossible; cases impossible

private def pathGraph : ObservedGraph pathSignature where
  bidirected left right := decide (left.val + 1 = right.val ∨ right.val + 1 = left.val)
  bidirected_symmetric := fun edge => decide_eq_true (Or.symm (of_decide_eq_true edge))
  bidirected_irreflexive := by decide +kernel

private def endpoints (edge : Fin 3) (vertex : Fin 4) : Bool :=
  decide (vertex.val = edge.val ∨ vertex.val = edge.val + 1)

private def edgeFor (root : Fin pathGraph.cliqueRootCount) : Fin 3 :=
  ((List.finRange 3).find? fun edge => NodeSet.subsetBool (pathGraph.cliqueRootMask root) (endpoints edge)).getD 0

private def branch (edge : Fin 3) (pivot vertex : Fin 4) : Bool :=
  if pivot.val = edge.val then decide (vertex.val ≤ edge.val) else decide (edge.val < vertex.val)

private theorem branchOther :
    ∀ (edge : Fin 3) (pivot : Fin 4), endpoints edge pivot = true →
      ∀ other : Fin 3, other ≠ edge → ∀ vertex : Fin 4, endpoints other vertex = true →
        branch edge pivot vertex = branch edge pivot ⟨other.val, by omega⟩ := by
  decide +kernel

private def pathForest : CliqueForest pathGraph where
  count := 3
  incident := endpoints
  valid := by
    unfold ObservedGraph.IsClique
    decide +kernel
  owner := edgeFor
  covers := by decide +kernel
  side := branch
  ownSide := by decide +kernel
  otherSide edge pivot present other different :=
    ⟨branch edge pivot ⟨other.val, by omega⟩, branchOther edge pivot present other different⟩

private def alternate (a c : Bool) : pathSignature.Assignment := fun vertex =>
  if vertex.val % 2 = 0 then a else c

private def pairwiseIndependent : FiniteProbRecord pathSignature.Assignment where
  atoms := [(alternate false false, 1), (alternate false true, 1),
    (alternate true false, 1), (alternate true true, 1)]
  den := 4
  den_pos := by decide
  total_mass := by decide +kernel

/-- The extracted edge bits are a, a xor c, and c, with a and c
independent and fair. Each pair is independent. The joint law is not
a product, and exact replay detects the missing cells. -/
theorem pairwise_independence_insufficient :
    (pathForest.solveParityFit (fun _ _ => rfl) (fun _ => id) (fun _ => id)
      (fun _ _ => rfl) pairwiseIndependent false (by decide +kernel)).isFeasible = false := by
  decide +kernel

end Path

end Thesis.Causality.Examples.CliqueForestParityChecker
