import Thesis.CausalTransport.CliqueDistrictFeasibility

namespace Thesis.Causality.Examples.CliqueDistrictFeasibility

open Probability

/-!
# Exact compatibility at a graph with two singleton districts

With no directed or bidirected edges, the two recorded bits are
independent. A law with a deterministic first bit and a biased second
bit fits, even though two cells are null. The perfectly correlated
fair-bit law fails: its next-bit probability at the two positive
prefixes would force incompatible constraints on the second factor.
Both regressions evaluate the actual certified feasibility solver.
-/

private def signature : ObservedSignature where
  count := 2
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := fun _ value => by cases value <;> decide
  value_nodup := fun _ => by decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by
    intro _ _ present
    exact Bool.noConfusion present

private def graph : ObservedGraph signature where
  bidirected := fun _ _ => false
  bidirected_symmetric := id
  bidirected_irreflexive := fun _ => rfl

private def districts : CliqueDistrictPartition graph where
  count := 2
  owner := id
  bidirected_iff := by
    intro first second
    constructor
    · exact Bool.noConfusion
    · rintro ⟨different, equal⟩
      exact False.elim (different equal)

private def assignment (first second : Bool) : signature.Assignment :=
  fun node => if node.val = 0 then first else second

private def biased : FiniteProbRecord signature.Assignment :=
  ⟨[(assignment false false, 1), (assignment false true, 2)], 3, by decide, rfl⟩

private def correlated : FiniteProbRecord signature.Assignment :=
  ⟨[(assignment false false, 1), (assignment true true, 1)], 2, by decide, rfl⟩

theorem biased_feasible : (districts.solveFit biased).isFeasible = true := by
  decide +kernel

theorem correlated_infeasible : (districts.solveFit correlated).isFeasible = false := by
  decide +kernel

/-- The failure concerns the whole original hidden-DAG class at this
projection, even if the hidden DAG has unused or private latent nodes. -/
theorem correlated_no_model :
    ¬ ∃ model : ProjectedHiddenDAGModel graph, CliqueDistrictPartition.NativeFits correlated model := by
  intro fitted
  have accepted := (districts.solveFit_feasible_iff correlated).mpr fitted
  rw [correlated_infeasible] at accepted
  exact Bool.noConfusion accepted

end Thesis.Causality.Examples.CliqueDistrictFeasibility
