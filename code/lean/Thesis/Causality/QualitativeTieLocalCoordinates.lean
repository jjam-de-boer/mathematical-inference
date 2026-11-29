import Thesis.Causality.QualitativeTieMasses

namespace Thesis.Causality.QualitativeTies
open Probability

/-!
# Component coordinates for local ties

Each matching component has a canonical root. Its other position, when
occupied, is the root's unique child. A local comparison needs only the
positions of its two events and the local setting. A setting in any other
component reads as observation here. This reduction follows from the literal
mass formula for the original game, so it also covers settings that reach
an observationally impossible parent value.
-/

abbrev UnitRate := {rate : QProb // QProb.LE rate QProb.one}

namespace UnitRate

def zero : UnitRate := ⟨QProb.zero, by change 0 ≤ 1; decide⟩
def one : UnitRate := ⟨QProb.one, by change 1 ≤ 1; decide⟩
def half : UnitRate := ⟨⟨1, 2, by decide⟩, by change 1 ≤ 2; decide⟩

def mass (rate : UnitRate) (value : Bool) : QProb :=
  if value then rate.val else opposite rate.val

end UnitRate

namespace LocalTies

inductive Position where
  | root
  | child
  deriving DecidableEq

structure Reading where
  position : Position
  value : Bool
  deriving DecidableEq

inductive Regime where
  | observe
  | set (position : Position) (value : Bool)
  deriving DecidableEq

structure Judgment where
  regime : Regime
  left : Reading
  right : Reading
  deriving DecidableEq

/-- An isolated component uses just `root`. Keeping two dummy child rows
lets the same interpreter cover both kinds of component. -/
structure Recipe where
  root : UnitRate
  row : Bool → UnitRate

def Recipe.read (recipe : Recipe) (regime : Regime) (reading : Reading) : QProb :=
  match regime, reading.position with
  | .set .root bit, .root | .set .child bit, .child => bitMass bit reading.value
  | .observe, .root | .set .child _, .root => recipe.root.mass reading.value
  | .set .root bit, .child => (recipe.row bit).mass reading.value
  | .observe, .child =>
    QProb.add (QProb.mul (recipe.root.mass false) ((recipe.row false).mass reading.value))
      (QProb.mul (recipe.root.mass true) ((recipe.row true).mass reading.value))

def Judgment.Holds (judgment : Judgment) (recipe : Recipe) : Prop :=
  QProb.Equiv (recipe.read judgment.regime judgment.left) (recipe.read judgment.regime judgment.right)

end LocalTies

open LocalTies

variable {n : Nat}

def Matching.component (graph : Matching n) (node : Fin n) : Fin n :=
  (graph.parent node).getD node

def Matching.position (graph : Matching n) (node : Fin n) : Position :=
  match graph.parent node with
  | none => .root
  | some _ => .child

theorem Matching.component_root (graph : Matching n) (node : Fin n) :
    graph.parent (graph.component node) = none := by
  unfold component
  cases found : graph.parent node with
  | none => exact found
  | some source => exact graph.parentRoot found

theorem Matching.component_position_injective (graph : Matching n) {left right : Fin n}
    (same : graph.component left = graph.component right)
    (position : graph.position left = graph.position right) : left = right := by
  cases h₁ : graph.parent left <;> cases h₂ : graph.parent right
  · simpa [component, h₁, h₂] using same
  · simp [Matching.position, h₁, h₂] at position
  · simp [Matching.position, h₁, h₂] at position
  · rename_i a b
    have eq : a = b := by simpa [component, h₁, h₂] using same
    exact graph.uniqueChild h₁ (eq.symm ▸ h₂)

def Experiment.onComponent (experiment : Experiment n) (graph : Matching n) (root : Fin n) : Regime :=
  match experiment with
  | .observe => .observe
  | .set target bit =>
    if graph.component target = root then .set (graph.position target) bit else .observe

def Literal.localReading (literal : Literal n) (graph : Matching n) : Reading :=
  ⟨graph.position literal.node, literal.value⟩

def Tie.IsLocal (tie : Tie n) (graph : Matching n) : Prop :=
  graph.component tie.left.node = graph.component tie.right.node

def Tie.localJudgment (tie : Tie n) (graph : Matching n) : Judgment :=
  ⟨tie.experiment.onComponent graph (graph.component tie.left.node),
    tie.left.localReading graph, tie.right.localReading graph⟩

/-- Reassemble recipes by the canonical root. The two positions use exactly
the same component recipe even when their records came from different
vertex indices in the comparison list. -/
def Matching.ratesFromComponents (graph : Matching n) (recipes : Fin n → Recipe) : Rates n :=
  fun node input =>
    let recipe := recipes (graph.component node)
    match graph.position node with
    | .root => recipe.root
    | .child => recipe.row input

private theorem Literal.local_mass (literal : Literal n) (graph : Matching n)
    (recipes : Fin n → Recipe) (experiment : Experiment n) :
    QProb.Equiv (literal.massFromRows graph (graph.ratesFromComponents recipes).rowMass experiment)
      ((recipes (graph.component literal.node)).read (experiment.onComponent graph (graph.component literal.node))
        (literal.localReading graph)) := by
  obtain ⟨node, value⟩ := literal
  cases experiment with
  | observe =>
    cases parent : graph.parent node with
    | none =>
      simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
        Matching.ratesFromComponents, Matching.position, parent, Recipe.read, Rates.rowMass, UnitRate.mass,
        QProb.equiv_refl]
    | some root =>
      have rootParent := graph.parentRoot parent
      simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
        Matching.ratesFromComponents, Matching.position, Matching.component, parent, rootParent,
        Recipe.read, Rates.rowMass, UnitRate.mass, rootMass, QProb.equiv_refl]
  | set target bit =>
    by_cases selected : node = target
    · subst target
      cases parent : graph.parent node <;>
        simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
          Matching.position, parent, Recipe.read, bitMass, QProb.equiv_refl]
    · cases parent : graph.parent node with
      | none =>
        by_cases linked : graph.component target = graph.component node
        · cases targetParent : graph.parent target with
          | none => exact False.elim (selected (by
              simpa [Matching.component, parent, targetParent] using linked.symm))
          | some _ =>
            simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
              Matching.ratesFromComponents, Matching.position, selected, parent, linked, targetParent,
              Recipe.read, Rates.rowMass, UnitRate.mass, QProb.equiv_refl]
        · simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
            Matching.ratesFromComponents, Matching.position, selected, parent, linked,
            Recipe.read, Rates.rowMass, UnitRate.mass, QProb.equiv_refl]
      | some root =>
        have rootParent := graph.parentRoot parent
        by_cases rootSelected : root = target
        · subst target
          cases bit <;> cases value <;>
            simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
              Matching.ratesFromComponents, Matching.position, Matching.component, selected, parent, rootParent,
              Recipe.read, Rates.rowMass, UnitRate.mass, rootMass, bitMass, QProb.add, QProb.mul, QProb.one,
              QProb.zero, QProb.Equiv, Nat.zero_add, Nat.add_zero, Nat.one_mul] <;> ac_rfl
        · have outside : graph.component target ≠ graph.component node := by
            intro linked
            cases targetParent : graph.parent target with
            | none => exact rootSelected (by simpa [Matching.component, targetParent, parent] using linked.symm)
            | some other =>
              have eq : other = root := by simpa [Matching.component, targetParent, parent] using linked
              exact selected (graph.uniqueChild parent (eq ▸ targetParent))
          simp [Literal.massFromRows, Experiment.forced, Experiment.onComponent, Literal.localReading,
            Matching.ratesFromComponents, Matching.position, Matching.component, selected, parent, rootParent,
            show (graph.parent target).getD target ≠ root from by simpa [Matching.component, parent] using outside,
            Recipe.read, Rates.rowMass, UnitRate.mass, rootMass, rootSelected, QProb.equiv_refl]

private def Matching.childOf (graph : Matching n) (root : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun child => decide (graph.parent child = some root)

private theorem Matching.childOf_eq (graph : Matching n) {root child : Fin n}
    (parent : graph.parent child = some root) : graph.childOf root = some child := by
  unfold childOf
  cases found : (List.finRange n).find? (fun child => decide (graph.parent child = some root)) with
  | none =>
    have missing := List.find?_eq_none.mp found child (List.mem_finRange child)
    simp [parent] at missing
  | some candidate =>
    have tested := List.find?_some (p := fun node => decide (graph.parent node = some root)) found
    have foundParent : graph.parent candidate = some root := of_decide_eq_true tested
    rw [graph.uniqueChild foundParent parent]

private def Matching.componentsFromRates (graph : Matching n) (rates : Rates n) (root : Fin n) : Recipe where
  root := rates root false
  row := fun bit => match graph.childOf root with
    | some child => rates child bit
    | none => UnitRate.zero

private theorem Matching.component_roundtrip (graph : Matching n) (rates : Rates n)
    (node : Fin n) (input output : Bool) (used : input = false ∨ (graph.parent node).isSome = true) :
    QProb.Equiv ((graph.ratesFromComponents (graph.componentsFromRates rates)).rowMass node input output)
      (rates.rowMass node input output) := by
  cases parent : graph.parent node with
  | none =>
    have inputFalse : input = false := used.elim id (fun impossible => by simp [parent] at impossible)
    subst input
    simp [Matching.ratesFromComponents, Matching.componentsFromRates, Matching.position, Matching.component,
      parent, Rates.rowMass, QProb.equiv_refl]
  | some source =>
    simp [Matching.ratesFromComponents, Matching.componentsFromRates, Matching.position, Matching.component,
      parent, graph.childOf_eq parent, Rates.rowMass, QProb.equiv_refl]

/-- A normalized tie has the same truth value as the original comparison
whenever both endpoints have the same component root. -/
theorem Tie.local_iff (tie : Tie n) (graph : Matching n) (locality : tie.IsLocal graph)
    (recipes : Fin n → Recipe) :
    QProb.Equiv (tie.left.massFromRows graph (graph.ratesFromComponents recipes).rowMass tie.experiment)
      (tie.right.massFromRows graph (graph.ratesFromComponents recipes).rowMass tie.experiment) ↔
        (tie.localJudgment graph).Holds (recipes (graph.component tie.left.node)) := by
  have left := tie.left.local_mass graph recipes tie.experiment
  have right := tie.right.local_mass graph recipes tie.experiment
  unfold IsLocal at locality
  rw [← locality] at right
  exact ⟨fun h => QProb.equiv_trans (QProb.equiv_symm left) (QProb.equiv_trans h right),
    fun h => QProb.equiv_trans left (QProb.equiv_trans h (QProb.equiv_symm right))⟩

/-- Retain each tie at the canonical root of its left event. When the
instance is local this is also the root of its right event. Unoccupied
positions and roots carrying no comparisons need no special input. -/
def Instance.componentJudgments (problem : Instance) (root : Fin problem.count) : List Judgment :=
  problem.ties.filterMap fun tie =>
    if problem.graph.component tie.left.node = root then some (tie.localJudgment problem.graph) else none

theorem Instance.mem_componentJudgments {problem : Instance} {root : Fin problem.count}
    {judgment : Judgment} : judgment ∈ problem.componentJudgments root ↔
      ∃ tie ∈ problem.ties, problem.graph.component tie.left.node = root ∧
        tie.localJudgment problem.graph = judgment := by
  rw [componentJudgments, List.mem_filterMap]
  constructor
  · rintro ⟨tie, member, same⟩
    by_cases atRoot : problem.graph.component tie.left.node = root
    · exact ⟨tie, member, atRoot, Option.some.inj (by simpa only [if_pos atRoot] using same)⟩
    · simp [atRoot] at same
  · rintro ⟨tie, member, atRoot, same⟩
    exact ⟨tie, member, by simp [atRoot, same]⟩

/-- The operational realization predicate is exactly the existence of
one recipe per component satisfying its own local judgments. The forward
direction retains the rows of the supplied game. The reverse direction
assembles all components into one game once, before any experiment is run. -/
theorem Instance.realizable_iff_componentRecipes (problem : Instance)
    (locality : ∀ tie ∈ problem.ties, tie.IsLocal problem.graph) :
    problem.Realizable ↔ ∃ recipes : Fin problem.count → Recipe,
      ∀ root, ∀ judgment ∈ problem.componentJudgments root, judgment.Holds (recipes root) := by
  rw [problem.realizable_iff_rates]
  constructor
  · rintro ⟨rates, obeys⟩
    let recipes := problem.graph.componentsFromRates rates
    refine ⟨recipes, fun root judgment member => ?_⟩
    obtain ⟨tie, mem, atRoot, rfl⟩ := problem.mem_componentJudgments.mp member
    subst root
    apply (tie.local_iff problem.graph (locality tie mem) recipes).mp
    have compare (literal : Literal problem.count) := literal.rows_congr problem.graph _ _ tie.experiment
      (problem.graph.component_roundtrip rates)
    exact QProb.equiv_trans (compare tie.left) (QProb.equiv_trans (obeys tie mem) (QProb.equiv_symm (compare tie.right)))
  · rintro ⟨recipes, obeys⟩
    refine ⟨problem.graph.ratesFromComponents recipes, fun tie mem => ?_⟩
    apply (tie.local_iff problem.graph (locality tie mem) recipes).mpr
    exact obeys _ _ (problem.mem_componentJudgments.mpr ⟨tie, mem, rfl, rfl⟩)

end Thesis.Causality.QualitativeTies
