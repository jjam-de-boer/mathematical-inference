import Thesis.Probability.CountedList
import Thesis.Causality.QualitativeTieLocalLinear

namespace Thesis.Causality.QualitativeTies
open Probability LocalTies BitStream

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

def LocalTies.restoreNormalized (judgments : List Judgment)
    (result : ComponentResult (normalize judgments)) : ComponentResult judgments :=
  match result with
  | .feasible recipe valid => .feasible recipe (fun j member => valid j ((mem_normalize j _).mpr member))
  | .infeasible refutes => .infeasible (fun recipe valid =>
      refutes recipe (fun j member => valid j ((mem_normalize j _).mp member)))

private def solveNormalized (judgments : List Judgment) : ComponentResult judgments :=
  restoreNormalized judgments (solveComponent (normalize judgments))

private inductive ComponentsResult (problem : Instance) (roots : List (Fin problem.count)) where
  | feasible (recipes : Fin problem.count → Recipe)
      (valid : ∀ root ∈ roots, ∀ judgment ∈ problem.componentJudgments root, judgment.Holds (recipes root))
  | infeasible (root : Fin problem.count) (present : root ∈ roots)
      (refutes : ∀ recipe : Recipe, ¬ ∀ judgment ∈ problem.componentJudgments root, judgment.Holds recipe)

private def solveComponentsUsing (problem : Instance)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root))) :
    (roots : List (Fin problem.count)) → Counted (ComponentsResult problem roots)
  | [] => ⟨.feasible (fun _ => ⟨.zero, fun _ => .zero⟩) (by simp), 1⟩
  | root :: rest =>
    let here := run root
    match here.value with
    | .infeasible refutes => ⟨.infeasible root List.mem_cons_self refutes, here.visits + 2⟩
    | .feasible current satisfies =>
      let later := solveComponentsUsing problem run rest
      let result := match later.value with
        | .infeasible failed member refutes => .infeasible failed (List.mem_cons_of_mem _ member) refutes
        | .feasible recipes valid =>
          .feasible (fun index => if index = root then current else recipes index) (by
            intro index member judgment appears
            by_cases same : index = root
            · subst index
              simpa using satisfies judgment appears
            · have later := (List.mem_cons.mp member).resolve_left same
              simpa only [if_neg same] using valid index later judgment appears)
      ⟨result, here.visits + later.visits + 5⟩

private def defaultComponentRun (problem : Instance) (root : Fin problem.count) :
    Counted (ComponentResult (problem.componentJudgments root)) :=
  ⟨solveNormalized (problem.componentJudgments root), 0⟩

private def solveComponents (problem : Instance) (roots : List (Fin problem.count)) : ComponentsResult problem roots :=
  (solveComponentsUsing problem (defaultComponentRun problem) roots).value

private theorem solveComponentsUsing_value (problem : Instance)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (agrees : ∀ root, (run root).value = (defaultComponentRun problem root).value)
    (roots : List (Fin problem.count)) :
    (solveComponentsUsing problem run roots).value = solveComponents problem roots := by
  induction roots with
  | nil => rfl
  | cons root rest ih =>
    unfold solveComponents at ih ⊢
    simp only [solveComponentsUsing, agrees, ih]
    cases (defaultComponentRun problem root).value <;> rfl

private theorem solveComponentsUsing_visits (problem : Instance)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (roots : List (Fin problem.count)) (cap : Nat) (runs : ∀ root ∈ roots, (run root).visits ≤ cap) :
    (solveComponentsUsing problem run roots).visits ≤ 1 + roots.length * (cap + 5) := by
  induction roots with
  | nil => simp [solveComponentsUsing]
  | cons root rest ih =>
    have here := runs root List.mem_cons_self
    have tail := ih (fun node member => runs node (List.mem_cons_of_mem _ member))
    cases outcome : (run root).value <;>
      simp only [solveComponentsUsing, outcome, List.length_cons, Nat.add_mul, Nat.one_mul] <;> omega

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

private theorem solveComponents_transport (problem : Instance) {source target : List (Fin problem.count)}
    (same : source = target) : same ▸ solveComponents problem source = solveComponents problem target := by
  cases same
  rfl

private def localFromComponents (problem : Instance) (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (solved : ComponentsResult problem (List.finRange problem.count)) : LocalResult problem := by
  match solved with
  | .feasible recipes valid =>
    refine .feasible (problem.graph.ratesFromComponents recipes) ?_
    intro tie member
    exact (tie.local_iff problem.graph (locality tie member) recipes).mpr
      (valid _ (List.mem_finRange _) _ (problem.mem_componentJudgments.mpr ⟨tie, member, rfl, rfl⟩))
  | .infeasible root _ refutes =>
    refine .infeasible (fun realized => ?_)
    obtain ⟨recipe, holds⟩ := (problem.realizable_iff_components locality).mp realized root
    exact refutes recipe holds

/-- Decide a local instance and retain both parent-row rates on success. -/
def Instance.solveLocal (problem : Instance) (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    LocalResult problem :=
  localFromComponents problem locality (solveComponents problem (List.finRange problem.count))

/-- Run the supplied checked component executions in vertex order. This
executor charges the short-circuiting component loop independently of
the calculation of each component. The returned rates still refer to
the recipes; the rate-table writer charges accessing those references. -/
def Instance.solveLocalCounted (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root))) :
    Counted (LocalResult problem) :=
  let roots := Counted.finRange problem.count
  let solved := solveComponentsUsing problem run roots.value
  let ready := (Counted.finRange_value problem.count) ▸ solved.value
  ⟨localFromComponents problem locality ready, roots.visits + solved.visits + 4⟩

theorem Instance.solveLocalCounted_value (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (agrees : ∀ root, (run root).value = restoreNormalized (problem.componentJudgments root)
      (solveComponent (normalize (problem.componentJudgments root)))) :
    (problem.solveLocalCounted locality run).value = problem.solveLocal locality := by
  unfold solveLocalCounted solveLocal
  dsimp only
  have all := solveComponentsUsing_value problem run agrees (Counted.finRange problem.count).value
  rw [all, solveComponents_transport]

theorem Instance.solveLocalCounted_visits (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (cap : Nat) (runs : ∀ root, (run root).visits ≤ cap) :
    (problem.solveLocalCounted locality run).visits ≤ problem.count * (cap + 9) + 6 := by
  have count := solveComponentsUsing_visits problem run (Counted.finRange problem.count).value cap (fun i _ => runs i)
  have size : (Counted.finRange problem.count).value.length = problem.count := by
    rw [Counted.finRange_value, List.length_finRange]
  rw [size] at count
  simp only [solveLocalCounted, Counted.finRange_visits, Nat.mul_add] at count ⊢
  rw [Nat.mul_comm problem.count 9]
  omega

theorem Instance.solveLocal_success_iff (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    (match problem.solveLocal locality with | .feasible _ _ => True | .infeasible _ => False) ↔ problem.Realizable := by
  cases problem.solveLocal locality with
  | feasible rates valid => exact ⟨fun _ => problem.realizable_iff_rates.mpr ⟨rates, valid⟩, fun _ => trivial⟩
  | infeasible refutes => exact ⟨False.elim, refutes⟩

end Thesis.Causality.QualitativeTies
