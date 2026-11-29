import Thesis.Causality.QualitativeTieLocalLinear

namespace Thesis.Causality.QualitativeTies
open Probability LocalTies

/-!
# Constructive testing of component-local comparisons

The input may repeat a comparison arbitrarily often. Before eliminating
any linear rows, a component keeps at most one representative of each
of the eighty possible local judgments. Thus the rational solver receives
only constant-size data on each call, including constant-size coefficients.
The graph and original list are used only to sort judgments into components.
The accepted output retains compact rational rates. Producing tickets is
justified by the existing game constructor and is a separate operation.
-/

private def localReadings : List Reading :=
  [⟨.root, false⟩, ⟨.root, true⟩, ⟨.child, false⟩, ⟨.child, true⟩]

private def localRegimes : List Regime :=
  [.observe, .set .root false, .set .root true, .set .child false, .set .child true]

def LocalTies.Judgment.alphabet : List Judgment :=
  localRegimes.flatMap fun regime =>
    localReadings.flatMap fun left => localReadings.map fun right => ⟨regime, left, right⟩

theorem LocalTies.Judgment.mem_alphabet (judgment : Judgment) : judgment ∈ Judgment.alphabet := by
  obtain ⟨regime, left, right⟩ := judgment
  have readingMember (value : Reading) : value ∈ localReadings := by
    obtain ⟨position, bit⟩ := value
    cases position <;> cases bit <;> decide
  have regimeMember : regime ∈ localRegimes := by
    cases regime with
    | observe => decide
    | set position bit => cases position <;> cases bit <;> decide
  exact List.mem_flatMap.mpr ⟨regime, regimeMember,
    List.mem_flatMap.mpr ⟨left, readingMember left, List.mem_map.mpr ⟨right, readingMember right, rfl⟩⟩⟩

theorem LocalTies.Judgment.alphabet_length : Judgment.alphabet.length = 80 := by decide

def LocalTies.normalize (judgments : List Judgment) : List Judgment :=
  Judgment.alphabet.filter fun judgment => decide (judgment ∈ judgments)

theorem LocalTies.mem_normalize (judgment : Judgment) (judgments : List Judgment) :
    judgment ∈ LocalTies.normalize judgments ↔ judgment ∈ judgments := by
  simp [LocalTies.normalize, Judgment.mem_alphabet judgment]

private def solveNormalized (judgments : List Judgment) : ComponentResult judgments :=
  match solveComponent (LocalTies.normalize judgments) with
  | .feasible recipe valid => .feasible recipe (fun j member => valid j ((LocalTies.mem_normalize j _).mpr member))
  | .infeasible refutes => .infeasible (fun recipe valid =>
      refutes recipe (fun j member => valid j ((LocalTies.mem_normalize j _).mp member)))

private inductive ComponentsResult (problem : Instance) (roots : List (Fin problem.count)) where
  | feasible (recipes : Fin problem.count → Recipe)
      (valid : ∀ root ∈ roots, ∀ judgment ∈ problem.componentJudgments root, judgment.Holds (recipes root))
  | infeasible (root : Fin problem.count) (present : root ∈ roots)
      (refutes : ∀ recipe : Recipe, ¬ ∀ judgment ∈ problem.componentJudgments root, judgment.Holds recipe)

private def solveComponents (problem : Instance) : (roots : List (Fin problem.count)) → ComponentsResult problem roots
  | [] => .feasible (fun _ => ⟨.zero, fun _ => .zero⟩) (by simp)
  | root :: rest =>
    match solveNormalized (problem.componentJudgments root) with
    | .infeasible refutes => .infeasible root List.mem_cons_self refutes
    | .feasible current satisfies => match solveComponents problem rest with
      | .infeasible failed member refutes => .infeasible failed (List.mem_cons_of_mem _ member) refutes
      | .feasible recipes valid =>
        .feasible (fun index => if index = root then current else recipes index) (by
          intro index member judgment appears
          by_cases same : index = root
          · subst index
            simpa using satisfies judgment appears
          · have later : index ∈ rest := (List.mem_cons.mp member).resolve_left same
            simpa only [if_neg same] using valid index later judgment appears)

private theorem component_solutions (problem : Instance) (solved : ∀ root,
      ∃ recipe : Recipe, ∀ judgment ∈ problem.componentJudgments root, judgment.Holds recipe) :
    ∃ recipes : Fin problem.count → Recipe,
      ∀ root, ∀ judgment ∈ problem.componentJudgments root, judgment.Holds (recipes root) := by
  cases solveComponents problem (List.finRange problem.count) with
  | feasible recipes valid => exact ⟨recipes, fun root => valid root (List.mem_finRange root)⟩
  | infeasible root _ refutes =>
    obtain ⟨recipe, satisfied⟩ := solved root
    exact False.elim (refutes recipe satisfied)

/-- Local comparisons are jointly realizable exactly when every component
has a recipe for its own comparisons. The constructive assembly preserves
a single joint urn game even when some rows are never visited observationally. -/
theorem Instance.realizable_iff_components (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    problem.Realizable ↔ ∀ root, ∃ recipe : Recipe,
      ∀ judgment ∈ problem.componentJudgments root, judgment.Holds recipe := by
  rw [problem.realizable_iff_componentRecipes locality]
  exact ⟨fun ⟨recipes, valid⟩ root => ⟨recipes root, valid root⟩, component_solutions problem⟩

inductive LocalResult (problem : Instance) where
  | feasible (rates : Rates problem.count)
      (valid : ∀ tie ∈ problem.ties,
        QProb.Equiv (tie.left.massFromRows problem.graph rates.rowMass tie.experiment)
          (tie.right.massFromRows problem.graph rates.rowMass tie.experiment))
  | infeasible (refutes : ¬ problem.Realizable)

/-- Decide a local instance and retain the rates on success. The locality
proof is erased. It can be checked separately by comparing the roots of
the two endpoint variables in each supplied comparison. -/
def Instance.solveLocal (problem : Instance) (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    LocalResult problem := by
  match solveComponents problem (List.finRange problem.count) with
  | .feasible recipes valid =>
    refine .feasible (problem.graph.ratesFromComponents recipes) ?_
    intro tie member
    exact (tie.local_iff problem.graph (locality tie member) recipes).mpr
      (valid _ (List.mem_finRange _) _ (problem.mem_componentJudgments.mpr ⟨tie, member, rfl, rfl⟩))
  | .infeasible root _ refutes =>
    refine .infeasible (fun realized => ?_)
    obtain ⟨recipe, holds⟩ := (problem.realizable_iff_components locality).mp realized root
    exact refutes recipe holds

theorem Instance.solveLocal_success_iff (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    (match problem.solveLocal locality with | .feasible _ _ => True | .infeasible _ => False) ↔ problem.Realizable := by
  cases problem.solveLocal locality with
  | feasible rates valid => exact ⟨fun _ => problem.realizable_iff_rates.mpr ⟨rates, valid⟩, fun _ => trivial⟩
  | infeasible refutes => exact ⟨False.elim, refutes⟩

end Thesis.Causality.QualitativeTies
