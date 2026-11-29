import Thesis.Causality.QualitativeTiesToSparse
import Thesis.Causality.SparsePolynomialToTies

namespace Thesis.Causality.QualitativeTies
open Probability LocalTies

/-!
# The realizability boundary for qualitative causal ties

The graph class and intervention language are identical on both sides of
the boundary. The local restriction is on the two endpoints of each tie.
Local comparisons can be solved independently by component. In the full
language a tie can transmit a value between independent components, which
lets selector edges implement the gates of an arbitrary arithmetic circuit.

The bit budgets refer to the explicit finite-list encodings and the
sequential bit accounting specified in the three compiler modules. A
normalized local kernel has a finite input alphabet. The value of its
constant tariff can be taken from any total implementation of that kernel.
-/

def ExplicitInstance.isLocal (problem : ExplicitInstance) : Bool :=
  problem.ties.all fun tie => decide
    (problem.toInstance.graph.component tie.left.node = problem.toInstance.graph.component tie.right.node)

theorem ExplicitInstance.isLocal_iff (problem : ExplicitInstance) :
    problem.isLocal = true ↔ ∀ tie ∈ problem.toInstance.ties, tie.IsLocal problem.toInstance.graph := by
  simp [isLocal, List.all_eq_true, Tie.IsLocal, toInstance] <;> rfl

/-- `none` means that the local solver is outside its stated domain. For
a local instance the two results retain either realizing rates or a proof
of impossibility. Cross-component input is never reported as infeasible
solely for falling outside the local domain. -/
def ExplicitInstance.decideLocal (problem : ExplicitInstance) : Option (LocalResult problem.toInstance) :=
  if checked : problem.isLocal = true then
    some (problem.toInstance.solveLocal (problem.isLocal_iff.mp checked))
  else none

theorem ExplicitInstance.decideLocal_feasible_iff (problem : ExplicitInstance) :
    (match problem.decideLocal with | some (.feasible _ _) => True | _ => False) ↔
      problem.isLocal = true ∧ problem.toInstance.Realizable := by
  by_cases checked : problem.isLocal = true
  · rw [decideLocal, dif_pos checked]
    have both : (problem.isLocal = true ∧ problem.toInstance.Realizable) ↔ problem.toInstance.Realizable :=
      ⟨And.right, fun realized => ⟨checked, realized⟩⟩
    rw [both]
    have correct := problem.toInstance.solveLocal_success_iff (problem.isLocal_iff.mp checked)
    cases result : problem.toInstance.solveLocal (problem.isLocal_iff.mp checked) <;>
      simpa only [result] using correct
  · rw [decideLocal, dif_neg checked]
    exact ⟨False.elim, fun both => checked both.1⟩

/-- Exact local testing and the two polynomial-budget reductions for the
unrestricted language. The second and third conjuncts use one explicit
instance as output and preserve feasibility in both directions. -/
theorem locality_boundary (componentBitCost : List Judgment → Nat) :
    (∃ coefficient, ∀ problem : ExplicitInstance,
      problem.localBitBudget componentBitCost ≤ coefficient * (problem.encode.length + 2) ^ 5 ∧
      ((match problem.decideLocal with | some (.feasible _ _) => True | _ => False) ↔
        problem.isLocal = true ∧ problem.toInstance.Realizable)) ∧
    (∀ problem : ExplicitInstance, TiesToSparse.bitBudget problem ≤ 300000000 * (problem.encode.length + 2) ^ 4 ∧
      ((TiesToSparse.compileExplicit problem).Solvable ↔ problem.toInstance.Realizable)) ∧
    (∀ polynomial : SparseZeroProblem,
      SparsePolynomialToTies.bitBudget polynomial ≤ ((25 + 128 * 802 ^ 2 + 1000000) * 803 ^ 2) *
        (polynomial.encode.length + 2) ^ 4 ∧
      ((SparsePolynomialToTies.compile polynomial).toInstance.Realizable ↔ polynomial.Solvable)) := by
  obtain ⟨coefficient, bound⟩ := ExplicitInstance.localBitBudget_polynomial componentBitCost
  exact ⟨⟨coefficient, fun problem => ⟨bound problem, problem.decideLocal_feasible_iff⟩⟩,
    fun problem => ⟨TiesToSparse.bitBudget_polynomial problem, TiesToSparse.compileExplicit_correct problem⟩,
    fun problem => ⟨SparsePolynomialToTies.bitBudget_polynomial problem, SparsePolynomialToTies.compile_correct problem⟩⟩

end Thesis.Causality.QualitativeTies
