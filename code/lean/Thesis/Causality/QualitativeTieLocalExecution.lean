import Thesis.Causality.QualitativeTieComplexity

namespace Thesis.Causality.QualitativeTies
open Probability BitStream LocalTies

/-!
# Measured local grouping on the explicit parent list

Each query of a vertex's component and its position shares a single
parent lookup. A tie is normalized with respect to the left endpoint's
component. The regime compares only the setting target's component with
that endpoint; a setting elsewhere reduces to observation locally.
-/

private def positionOf (problem : ExplicitInstance) (node : Fin problem.count) :
    Counted (Fin problem.count × Position) :=
  let found := problem.readParent node
  match found.value with
  | none => ⟨(node, .root), found.visits + 3⟩
  | some parent => ⟨(parent, .child), found.visits + 3⟩

private theorem positionOf_value (problem : ExplicitInstance) (node : Fin problem.count) :
    (positionOf problem node).value =
      (problem.toInstance.graph.component node, problem.toInstance.graph.position node) := by
  simp only [positionOf, Matching.component, Matching.position, ExplicitInstance.readParent_value]
  cases problem.toInstance.graph.parent node <;> rfl

private theorem positionOf_visits (problem : ExplicitInstance) (node : Fin problem.count) :
    (positionOf problem node).visits ≤ problem.count + 3 := by
  have work := problem.readParent_visits node
  simp only [positionOf]
  split <;> dsimp only <;> omega

private def sameComponent (problem : ExplicitInstance) (tie : Tie problem.count) : Counted Bool :=
  let left := positionOf problem tie.left.node
  let right := positionOf problem tie.right.node
  ⟨decide (left.value.1 = right.value.1), left.visits + right.visits + 3⟩

private theorem sameComponent_value (problem : ExplicitInstance) (tie : Tie problem.count) :
    (sameComponent problem tie).value = decide
      (problem.toInstance.graph.component tie.left.node = problem.toInstance.graph.component tie.right.node) := by
  let compare (a b : Fin problem.count × Position) := decide (a.1 = b.1)
  change compare (positionOf problem tie.left.node).value (positionOf problem tie.right.node).value = _
  rw [positionOf_value, positionOf_value]
  rfl

def ExplicitInstance.localCheckCounted (problem : ExplicitInstance) : Counted Bool :=
  Counted.all (sameComponent problem) problem.ties

theorem ExplicitInstance.localCheckCounted_value (problem : ExplicitInstance) :
    problem.localCheckCounted.value = problem.isLocal := by
  simp only [localCheckCounted, Counted.all_value, sameComponent_value, isLocal]

theorem ExplicitInstance.localCheckCounted_visits (problem : ExplicitInstance) :
    problem.localCheckCounted.visits ≤ 1 + problem.ties.length * (2 * problem.count + 11) := by
  have bound := Counted.all_visits (sameComponent problem) problem.ties (2 * problem.count + 9)
    (fun tie _ => by
      have left := positionOf_visits problem tie.left.node
      have right := positionOf_visits problem tie.right.node
      simp only [sameComponent]
      omega)
  exact bound

private def regimeOf (problem : ExplicitInstance) (root : Fin problem.count) :
    Experiment problem.count → Counted Regime
  | .observe => ⟨.observe, 1⟩
  | .set target bit =>
    let read := positionOf problem target
    ⟨if read.value.1 = root then .set read.value.2 bit else .observe, read.visits + 4⟩

private theorem regimeOf_value (problem : ExplicitInstance) (root : Fin problem.count)
    (exp : Experiment problem.count) :
    (regimeOf problem root exp).value = exp.onComponent problem.toInstance.graph root := by
  cases exp with
  | observe => rfl
  | set target bit =>
    let ret (read : Fin problem.count × Position) : Regime :=
      if read.1 = root then .set read.2 bit else .observe
    exact congrArg ret (positionOf_value problem target)

private theorem regimeOf_visits (problem : ExplicitInstance) (root : Fin problem.count)
    (exp : Experiment problem.count) :
    (regimeOf problem root exp).visits ≤ problem.count + 7 := by
  cases exp with
  | observe => change 1 ≤ _; omega
  | set target bit =>
    have paid := positionOf_visits problem target
    simp only [regimeOf]
    omega

private def queryInComponent (problem : ExplicitInstance) (root : Fin problem.count)
    (tie : Tie problem.count) : Counted (Option Judgment) :=
  let left := positionOf problem tie.left.node
  if left.value.1 = root then
    let right := positionOf problem tie.right.node
    let regime := regimeOf problem root tie.experiment
    ⟨some ⟨regime.value, ⟨left.value.2, tie.left.value⟩, ⟨right.value.2, tie.right.value⟩⟩,
      left.visits + right.visits + regime.visits + 5⟩
  else ⟨none, left.visits + 2⟩

private theorem queryInComponent_value (problem : ExplicitInstance) (root : Fin problem.count)
    (tie : Tie problem.count) :
    (queryInComponent problem root tie).value =
      if problem.toInstance.graph.component tie.left.node = root then
        some (tie.localJudgment problem.toInstance.graph) else none := by
  unfold queryInComponent
  dsimp only
  rw [positionOf_value]
  dsimp only
  split
  · rename_i there
    rw [if_pos (show problem.toInstance.graph.component tie.left.node = root from there)]
    simp only [positionOf_value, regimeOf_value, Tie.localJudgment, Literal.localReading]
    exact congrArg (fun atRoot : Fin problem.count =>
      some (Judgment.mk (tie.experiment.onComponent problem.toInstance.graph atRoot)
        ⟨problem.toInstance.graph.position tie.left.node, tie.left.value⟩
        ⟨problem.toInstance.graph.position tie.right.node, tie.right.value⟩)) there.symm
  · rename_i absent
    rw [if_neg (show ¬ problem.toInstance.graph.component tie.left.node = root from absent)]

private theorem queryInComponent_visits (problem : ExplicitInstance) (root : Fin problem.count)
    (tie : Tie problem.count) :
    (queryInComponent problem root tie).visits ≤ 3 * problem.count + 18 := by
  have left := positionOf_visits problem tie.left.node
  have right := positionOf_visits problem tie.right.node
  have regime := regimeOf_visits problem root tie.experiment
  unfold queryInComponent
  dsimp only
  split <;> dsimp only <;> omega

def ExplicitInstance.componentJudgmentsCounted (problem : ExplicitInstance) (root : Fin problem.count) :
    Counted (List Judgment) := Counted.filterMap (queryInComponent problem root) problem.ties

theorem ExplicitInstance.componentJudgmentsCounted_value (problem : ExplicitInstance) (root : Fin problem.count) :
    (problem.componentJudgmentsCounted root).value = problem.toInstance.componentJudgments root := by
  simp only [componentJudgmentsCounted, Instance.componentJudgments, Counted.filterMap_value,
    queryInComponent_value, ExplicitInstance.toInstance]

theorem ExplicitInstance.componentJudgmentsCounted_visits (problem : ExplicitInstance) (root : Fin problem.count) :
    (problem.componentJudgmentsCounted root).visits ≤ 1 + problem.ties.length * (3 * problem.count + 21) :=
  Counted.filterMap_visits _ _ _ (fun item _ => queryInComponent_visits problem root item)

private def containsJudgment (wanted : Judgment) : List Judgment → Counted Bool
  | [] => ⟨false, 1⟩
  | head :: rest =>
    if wanted = head then ⟨true, 11⟩ else
      let next := containsJudgment wanted rest
      ⟨next.value, next.visits + 11⟩

private theorem containsJudgment_value (wanted : Judgment) (items : List Judgment) :
    (containsJudgment wanted items).value = decide (wanted ∈ items) := by
  induction items with
  | nil => rfl
  | cons head rest ih =>
    by_cases same : wanted = head
    · simp [containsJudgment, same]
    · simp [containsJudgment, same, ih, List.mem_cons]

private theorem containsJudgment_visits (wanted : Judgment) (items : List Judgment) :
    (containsJudgment wanted items).visits ≤ 1 + 11 * items.length := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons head rest ih =>
    by_cases same : wanted = head <;>
      simp only [containsJudgment, same, if_true, if_false, List.length_cons, Nat.mul_add] <;> omega

/-- Normalize by iterating over the fixed alphabet, with short-circuiting
membership in the bucket just constructed. Its size can grow with the
input ties, but the result retains at most eighty representatives. -/
def normalizeCounted (items : List Judgment) : Counted (List Judgment) :=
  Counted.filterMap (fun candidate =>
    let member := containsJudgment candidate items
    ⟨if member.value then some candidate else none, member.visits + 2⟩) Judgment.alphabet

theorem normalizeCounted_value (items : List Judgment) :
    (normalizeCounted items).value = normalize items := by
  simp only [normalizeCounted, normalize, Counted.filterMap_value, containsJudgment_value]
  change Judgment.alphabet.filterMap (Option.guard fun j => decide (j ∈ items)) = _
  rw [List.filterMap_eq_filter]

theorem normalizeCounted_visits (items : List Judgment) :
    (normalizeCounted items).visits ≤ 1 + 80 * (11 * items.length + 6) := by
  have valid := Counted.filterMap_visits (fun candidate =>
    let member := containsJudgment candidate items
    ⟨if member.value then some candidate else none, member.visits + 2⟩)
    Judgment.alphabet (11 * items.length + 3) (by
      intro item _
      have compared := containsJudgment_visits item items
      change (containsJudgment item items).visits + 2 ≤ _
      omega)
  rw [Judgment.alphabet_length] at valid
  exact valid

private theorem componentJudgmentsCounted_length (problem : ExplicitInstance) (root : Fin problem.count) :
    (problem.componentJudgmentsCounted root).value.length ≤ problem.ties.length := by
  rw [ExplicitInstance.componentJudgmentsCounted_value, Instance.componentJudgments]
  exact List.length_filterMap_le ..

private def normalizedInput (problem : ExplicitInstance) (root : Fin problem.count) : Counted (List Judgment) :=
  let grouped := problem.componentJudgmentsCounted root
  let reduced := normalizeCounted grouped.value
  ⟨reduced.value, grouped.visits + reduced.visits + 2⟩

private theorem normalizedInput_value (problem : ExplicitInstance) (root : Fin problem.count) :
    (normalizedInput problem root).value = normalize (problem.toInstance.componentJudgments root) := by
  simp only [normalizedInput, normalizeCounted_value, ExplicitInstance.componentJudgmentsCounted_value]

private def countedComponent
    (kernel : (judgments : List Judgment) → Counted (ComponentResult judgments))
    (problem : ExplicitInstance) (root : Fin problem.count) :
    Counted (ComponentResult (problem.toInstance.componentJudgments root)) :=
  let normalized := normalizedInput problem root
  let result := kernel normalized.value
  ⟨restoreNormalized _ ((normalizedInput_value problem root) ▸ result.value),
    normalized.visits + result.visits + 3⟩

private theorem countedComponent_value
    (kernel : (judgments : List Judgment) → Counted (ComponentResult judgments))
    (agrees : ∀ js, (kernel js).value = solveComponent js)
    (problem : ExplicitInstance) (root : Fin problem.count) :
    (countedComponent kernel problem root).value = restoreNormalized _
      (solveComponent (normalize (problem.toInstance.componentJudgments root))) := by
  unfold countedComponent
  dsimp only
  rw [agrees]
  have transported {first last : List Judgment} (path : first = last) :
      path ▸ solveComponent first = solveComponent last := by cases path; rfl
  exact congrArg (restoreNormalized _) (transported (normalizedInput_value problem root))

private theorem countedComponent_visits
    (kernel : (judgments : List Judgment) → Counted (ComponentResult judgments))
    (problem : ExplicitInstance) (root : Fin problem.count)
    (fixedBound : Nat) (normalized : ∀ js, (kernel (normalize js)).visits ≤ fixedBound) :
    (countedComponent kernel problem root).visits ≤
      problem.ties.length * (3 * problem.count + 901) + fixedBound + 487 := by
  have grouping := problem.componentJudgmentsCounted_visits root
  have reduction := normalizeCounted_visits (problem.componentJudgmentsCounted root).value
  have length := componentJudgmentsCounted_length problem root
  have ground := normalized (problem.toInstance.componentJudgments root)
  unfold countedComponent normalizedInput
  dsimp only
  have same := normalizedInput_value problem root
  change (normalizeCounted (problem.componentJudgmentsCounted root).value).value = _ at same
  -- Rewrite the arithmetic projection without transporting the returned proof.
  have kernelTime := congrArg (fun js => (kernel js).visits) same
  change (kernel (normalizeCounted (problem.componentJudgmentsCounted root).value).value).visits =
    (kernel (normalize (problem.toInstance.componentJudgments root))).visits at kernelTime
  rw [kernelTime]
  simp only [Nat.mul_add] at grouping reduction ⊢
  omega

/-- The list work surrounding a checked component kernel. Its result
agrees with the existing local decision whenever the kernel returns the
same checked result as the component solver. -/
def ExplicitInstance.decideLocalCounted
    (kernel : (judgments : List Judgment) → Counted (ComponentResult judgments)) (problem : ExplicitInstance) :
    Counted (Option (LocalResult problem.toInstance)) :=
  let localCheck := problem.localCheckCounted
  if holds : localCheck.value = true then
    let locality := problem.isLocal_iff.mp ((problem.localCheckCounted_value).symm.trans holds)
    let result := problem.toInstance.solveLocalCounted locality (countedComponent kernel problem)
    ⟨some result.value, localCheck.visits + result.visits + 4⟩
  else ⟨none, localCheck.visits + 3⟩

theorem ExplicitInstance.decideLocalCounted_value
    (kernel : (judgments : List Judgment) → Counted (ComponentResult judgments))
    (agrees : ∀ js, (kernel js).value = solveComponent js) (problem : ExplicitInstance) :
    (problem.decideLocalCounted kernel).value = problem.decideLocal := by
  by_cases locality : problem.localCheckCounted.value = true
  · have valid := problem.localCheckCounted_value.symm.trans locality
    simp only [decideLocalCounted, decideLocal, dif_pos locality, dif_pos valid]
    exact congrArg some (problem.toInstance.solveLocalCounted_value _ _ (countedComponent_value kernel agrees problem))
  · have invalid : ¬ problem.isLocal = true := fun h => locality (problem.localCheckCounted_value.trans h)
    simp only [decideLocalCounted, decideLocal, dif_neg locality, dif_neg invalid]

theorem ExplicitInstance.decideLocalCounted_visits
    (kernel : (judgments : List Judgment) → Counted (ComponentResult judgments))
    (problem : ExplicitInstance) (fixedBound : Nat) (normalized : ∀ js, (kernel (normalize js)).visits ≤ fixedBound) :
    (problem.decideLocalCounted kernel).visits ≤
      11 + problem.ties.length * (2 * problem.count + 11) +
        problem.count * (problem.ties.length * (3 * problem.count + 901) + fixedBound + 496) := by
  have check := problem.localCheckCounted_visits
  unfold decideLocalCounted
  dsimp only
  by_cases locality : problem.localCheckCounted.value = true
  · rw [dif_pos locality]
    let legal := problem.isLocal_iff.mp (problem.localCheckCounted_value.symm.trans locality)
    have compute := problem.toInstance.solveLocalCounted_visits legal (countedComponent kernel problem)
      (problem.ties.length * (3 * problem.count + 901) + fixedBound + 487)
      (fun i => countedComponent_visits kernel problem i fixedBound normalized)
    change problem.localCheckCounted.visits +
      (problem.toInstance.solveLocalCounted legal (countedComponent kernel problem)).visits + 4 ≤ _
    change (problem.toInstance.solveLocalCounted legal (countedComponent kernel problem)).visits ≤
      problem.count * (problem.ties.length * (3 * problem.count + 901) + fixedBound + 496) + 6 at compute
    omega
  · rw [dif_neg locality]
    change problem.localCheckCounted.visits + 3 ≤ _
    omega


def resultRateSize (size : UnitRate → Nat) {judgments : List Judgment} (result : ComponentResult judgments) : Nat :=
  match result with
  | .feasible recipe _ => max (size recipe.root) (max (size (recipe.row false)) (size (recipe.row true)))
  | .infeasible _ => 0

/-- The kernel and all three rates it can return have a common bound on
normalized inputs. The multiplier depends only on the fixed Boolean
comparison alphabet, not on the declared graph or number of input ties. -/
theorem component_execution_bound (size : UnitRate → Nat) :
    ∃ cap, size UnitRate.zero ≤ cap ∧ ∀ original,
      let result := solveComponentCounted (normalize original)
      result.visits ≤ cap ∧ resultRateSize size result.value ≤ cap := by
  obtain ⟨cost, covers⟩ := exists_normalized_visit_bound (fun judgments =>
    let completed := solveComponentCounted judgments
    max completed.visits (resultRateSize size completed.value))
  refine ⟨max cost (size UnitRate.zero), Nat.le_max_right .., fun original => ?_⟩
  have both := Nat.le_trans (covers original) (Nat.le_max_left cost (size UnitRate.zero))
  exact ⟨Nat.le_trans (Nat.le_max_left ..) both, Nat.le_trans (Nat.le_max_right ..) both⟩

/-- The local check either leaves the component-solver domain or supplies
the measured witness readout. Empty buckets are legal, and their rows
include both hard-setting outcomes. -/
def ExplicitInstance.decideLocalWitness (problem : ExplicitInstance) :
    Counted (Option (LocalWitnessRun problem.toInstance)) :=
  let checked := problem.localCheckCounted
  if holds : checked.value = true then
    let locality := problem.isLocal_iff.mp (problem.localCheckCounted_value.symm.trans holds)
    let witness := problem.toInstance.solveLocalWitnessCounted locality (countedComponent solveComponentCounted problem)
      problem.readParent problem.readParent_value
    ⟨some witness.value, checked.visits + witness.visits + 4⟩
  else ⟨none, checked.visits + 3⟩

theorem ExplicitInstance.decideLocalWitness_result (problem : ExplicitInstance) :
    problem.decideLocalWitness.value.map LocalWitnessRun.result = problem.decideLocal := by
  rw [← problem.decideLocalCounted_value solveComponentCounted solveComponentCounted_value]
  by_cases has : problem.localCheckCounted.value = true
  · simp only [decideLocalWitness, decideLocalCounted, dif_pos has,
      Option.map_some, Instance.solveLocalWitnessCounted_result]
  · simp only [decideLocalWitness, decideLocalCounted, dif_neg has, Option.map_none]

theorem ExplicitInstance.decideLocalWitness_visits (problem : ExplicitInstance) (cap : Nat)
    (normalized : ∀ js, (solveComponentCounted (normalize js)).visits ≤ cap) :
    problem.decideLocalWitness.visits ≤ 11 + problem.ties.length * (2 * problem.count + 11) +
      problem.count * (problem.ties.length * (3 * problem.count + 901) + cap + 496) := by
  have measured := problem.decideLocalCounted_visits solveComponentCounted cap normalized
  by_cases has : problem.localCheckCounted.value = true
  · simpa only [decideLocalCounted, decideLocalWitness, dif_pos has,
      Instance.solveLocalWitnessCounted_visits] using measured
  · simpa only [decideLocalCounted, decideLocalWitness, dif_neg has] using measured

theorem ExplicitInstance.decideLocalWitness_rows (problem : ExplicitInstance)
    (size : UnitRate → Nat) (cap : Nat) (zeroSize : size UnitRate.zero ≤ cap)
    (normalized : ∀ js, resultRateSize size (solveComponentCounted (normalize js)).value ≤ cap)
    (witness : LocalWitnessRun problem.toInstance) (found : problem.decideLocalWitness.value = some witness)
    (node : Fin problem.count) (bit : Bool) :
    (witness.row node bit).visits ≤ 4 * problem.count + 5 ∧ size (witness.row node bit).value ≤ cap := by
  by_cases has : problem.localCheckCounted.value = true
  · unfold decideLocalWitness at found
    dsimp only at found
    rw [dif_pos has] at found
    cases found
    let locality := problem.isLocal_iff.mp (problem.localCheckCounted_value.symm.trans has)
    have work := problem.toInstance.solveLocalWitnessCounted_rows locality (countedComponent solveComponentCounted problem)
      problem.readParent problem.readParent_value problem.count problem.readParent_visits
      (fun rate => size rate ≤ cap) zeroSize (by
        intro root
        rw [countedComponent_value solveComponentCounted solveComponentCounted_value]
        rw [← solveComponentCounted_value]
        have sizes := normalized (problem.toInstance.componentJudgments root)
        cases verdict : (solveComponentCounted (normalize (problem.toInstance.componentJudgments root))).value with
        | infeasible _ => exact trivial
        | feasible recipe valid =>
          rw [verdict] at sizes
          have first : size recipe.root ≤ cap := Nat.le_trans (Nat.le_max_left ..) sizes
          have low : size (recipe.row false) ≤ cap :=
            Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) sizes
          have high : size (recipe.row true) ≤ cap :=
            Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) sizes
          exact ⟨first, fun bit => by cases bit <;> assumption⟩) node bit
    refine ⟨?_, work.2⟩
    have first := work.1
    change _ ≤ problem.count + 3 * problem.count + 5 at first
    omega
  · unfold decideLocalWitness at found
    dsimp only at found
    rw [dif_neg has] at found
    cases found

end Thesis.Causality.QualitativeTies
