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
  | feasible (recipes : Fin problem.count → Counted Recipe)
      (valid : ∀ root ∈ roots, ∀ judgment ∈ problem.componentJudgments root, judgment.Holds (recipes root).value)
  | infeasible (root : Fin problem.count) (present : root ∈ roots)
      (refutes : ∀ recipe : Recipe, ¬ ∀ judgment ∈ problem.componentJudgments root, judgment.Holds recipe)

private def solveComponentsUsing (problem : Instance)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root))) :
    (roots : List (Fin problem.count)) → Counted (ComponentsResult problem roots)
  | [] => ⟨.feasible (fun _ => ⟨⟨.zero, fun _ => .zero⟩, 1⟩) (by simp), 1⟩
  | root :: rest =>
    let here := run root
    match here.value with
    | .infeasible refutes => ⟨.infeasible root List.mem_cons_self refutes, here.visits + 2⟩
    | .feasible current satisfies =>
      let later := solveComponentsUsing problem run rest
      let result := match later.value with
        | .infeasible failed member refutes => .infeasible failed (List.mem_cons_of_mem _ member) refutes
        | .feasible recipes valid =>
          .feasible (fun index =>
            if index = root then ⟨current, 3⟩ else
              let checked := recipes index
              ⟨checked.value, checked.visits + 3⟩) (by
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
  | feasible recipes valid => exact ⟨fun root => (recipes root).value, fun root => valid root (List.mem_finRange root)⟩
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
    let values := fun i => (recipes i).value
    refine .feasible (problem.graph.ratesFromComponents values) ?_
    intro tie member
    exact (tie.local_iff problem.graph (locality tie member) values).mpr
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

/-- A local result paired with the exact reads used by compact
serialization. On a refutation the zero row is unused. -/
structure LocalWitnessRun (problem : Instance) where
  result : LocalResult problem
  row : Fin problem.count → Bool → Counted UnitRate
  rowAgreement : match result with
    | .feasible rates _ => ∀ node bit, (row node bit).value = rates node bit
    | .infeasible _ => True

private def witnessFromComponents (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (solved : ComponentsResult problem (List.finRange problem.count))
    (parent : Fin problem.count → Counted (Option (Fin problem.count)))
    (parentValue : ∀ node, (parent node).value = problem.graph.parent node) : LocalWitnessRun problem := by
  cases solved with
  | infeasible root listed denied =>
    exact ⟨localFromComponents problem locality (.infeasible root listed denied),
      fun _ _ => ⟨.zero, 1⟩, trivial⟩
  | feasible recipes valid =>
    let get (node : Fin problem.count) (bit : Bool) : Counted UnitRate :=
      let edge := parent node
      match edge.value with
      | none =>
        let data := recipes node
        ⟨data.value.root, edge.visits + data.visits + 4⟩
      | some root =>
        let data := recipes root
        ⟨data.value.row bit, edge.visits + data.visits + 4⟩
    refine ⟨localFromComponents problem locality (.feasible recipes valid), get, ?_⟩
    intro node bit
    unfold get Matching.ratesFromComponents Matching.component Matching.position
    dsimp only
    rw [parentValue]
    cases problem.graph.parent node <;> rfl

private theorem witnessFromComponents_result (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (solved : ComponentsResult problem (List.finRange problem.count))
    (parent : Fin problem.count → Counted (Option (Fin problem.count))) (parentValue) :
    (witnessFromComponents problem locality solved parent parentValue).result =
      localFromComponents problem locality solved := by
  cases solved <;> rfl

def Instance.solveLocalWitnessCounted (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (parent : Fin problem.count → Counted (Option (Fin problem.count)))
    (parentValue : ∀ node, (parent node).value = problem.graph.parent node) :
    Counted (LocalWitnessRun problem) :=
  let roots := Counted.finRange problem.count
  let solved := solveComponentsUsing problem run roots.value
  let ready := (Counted.finRange_value problem.count) ▸ solved.value
  ⟨witnessFromComponents problem locality ready parent parentValue, roots.visits + solved.visits + 4⟩

theorem Instance.solveLocalWitnessCounted_result (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (parent : Fin problem.count → Counted (Option (Fin problem.count))) (parentValue) :
    (problem.solveLocalWitnessCounted locality run parent parentValue).value.result =
      (problem.solveLocalCounted locality run).value := by
  simp only [solveLocalWitnessCounted, witnessFromComponents_result, solveLocalCounted]

theorem Instance.solveLocalWitnessCounted_visits (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (parent : Fin problem.count → Counted (Option (Fin problem.count))) (parentValue) :
    (problem.solveLocalWitnessCounted locality run parent parentValue).visits =
      (problem.solveLocalCounted locality run).visits := rfl

private def LocalTies.Recipe.AllRates (property : UnitRate → Prop) (recipe : Recipe) : Prop :=
  property recipe.root ∧ ∀ bit, property (recipe.row bit)

private def ComponentsResult.BoundedRates (property : UnitRate → Prop)
    (result : ComponentsResult problem roots) : Prop :=
  match result with
  | .feasible recipes _ => ∀ node, (recipes node).visits ≤ 3 * roots.length + 1 ∧ (recipes node).value.AllRates property
  | .infeasible _ _ _ => True

private theorem solveComponentsUsing_bounds (problem : Instance)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (property : UnitRate → Prop) (zero : property UnitRate.zero)
    (output : ∀ root, match (run root).value with
      | .feasible recipe _ => recipe.AllRates property
      | .infeasible _ => True) (roots : List (Fin problem.count)) :
    (solveComponentsUsing problem run roots).value.BoundedRates property := by
  induction roots with
  | nil =>
    intro node
    exact ⟨Nat.le_refl _, zero, fun _ => zero⟩
  | cons root rest ih =>
    simp only [solveComponentsUsing]
    cases seen : (run root).value with
    | infeasible refutes => trivial
    | feasible current holds =>
      have bound := output root
      rw [seen] at bound
      cases later : (solveComponentsUsing problem run rest).value with
      | infeasible root present denies => trivial
      | feasible recipes valid =>
        have anyNode : ∀ node, (recipes node).visits ≤ 3 * rest.length + 1 ∧
            (recipes node).value.AllRates property := by
          exact (by simpa only [later, ComponentsResult.BoundedRates] using ih)
        simp only [ComponentsResult.BoundedRates]
        intro node
        by_cases selected : node = root
        · simp only [if_pos selected, List.length_cons]
          exact ⟨by omega, bound⟩
        · simp only [if_neg selected, List.length_cons]
          exact ⟨by have earlier := (anyNode node).1; omega, (anyNode node).2⟩

private theorem componentsBounds_transport (property : UnitRate → Prop)
    {source target : List (Fin problem.count)} (same : source = target)
    (known : ComponentsResult problem source) (bounded : known.BoundedRates property) :
    ((same ▸ known : ComponentsResult problem target)).BoundedRates property := by
  cases same
  exact bounded

theorem Instance.solveLocalWitnessCounted_rows (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph)
    (run : (root : Fin problem.count) → Counted (ComponentResult (problem.componentJudgments root)))
    (parent : Fin problem.count → Counted (Option (Fin problem.count))) (parentValue)
    (parentCap : Nat) (parentBound : ∀ i, (parent i).visits ≤ parentCap)
    (property : UnitRate → Prop) (zero : property UnitRate.zero)
    (output : ∀ root, match (run root).value with
      | .feasible recipe _ => property recipe.root ∧ ∀ bit, property (recipe.row bit)
      | .infeasible _ => True) (node : Fin problem.count) (bit : Bool) :
    let row := (problem.solveLocalWitnessCounted locality run parent parentValue).value.row node bit
    row.visits ≤ parentCap + 3 * problem.count + 5 ∧ property row.value := by
  let sites := Counted.finRange problem.count
  let gathered := (solveComponentsUsing problem run sites.value).value
  let checked := (Counted.finRange_value problem.count) ▸ gathered
  have metered := componentsBounds_transport (problem := problem) property (Counted.finRange_value problem.count)
    gathered (solveComponentsUsing_bounds problem run property zero output sites.value)
  change let row := (witnessFromComponents problem locality checked parent parentValue).row node bit
    row.visits ≤ parentCap + 3 * problem.count + 5 ∧ property row.value
  have edge := parentBound node
  cases runResult : checked with
  | infeasible root listed denied =>
    change 1 ≤ parentCap + 3 * problem.count + 5 ∧ property UnitRate.zero
    exact ⟨by omega, zero⟩
  | feasible recipes valid =>
    have rows (i : Fin problem.count) :
        (recipes i).visits ≤ 3 * problem.count + 1 ∧ (recipes i).value.AllRates property := by
      have bounded := metered
      rw [show (Counted.finRange_value problem.count ▸ gathered : ComponentsResult problem (List.finRange problem.count)) =
        checked from rfl, runResult] at bounded
      simpa only [ComponentsResult.BoundedRates, List.length_finRange] using bounded i
    unfold witnessFromComponents
    dsimp only
    split
    · have entry := rows node
      exact ⟨by change (parent node).visits + (recipes node).visits + 4 ≤ _; omega, entry.2.1⟩
    · rename_i root _
      have entry := rows root
      exact ⟨by change (parent node).visits + (recipes root).visits + 4 ≤ _; omega, entry.2.2 bit⟩

theorem Instance.solveLocal_success_iff (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    (match problem.solveLocal locality with | .feasible _ _ => True | .infeasible _ => False) ↔ problem.Realizable := by
  cases problem.solveLocal locality with
  | feasible rates valid => exact ⟨fun _ => problem.realizable_iff_rates.mpr ⟨rates, valid⟩, fun _ => trivial⟩
  | infeasible refutes => exact ⟨False.elim, refutes⟩

end Thesis.Causality.QualitativeTies
