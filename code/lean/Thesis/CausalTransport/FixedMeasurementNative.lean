import Thesis.Causality.FixedMeasurementIdentification
import Thesis.CausalTransport.ProjectedHiddenDAGModels
import Thesis.CausalTransport.HiddenDAGProbability

namespace Thesis.Causality.FixedMeasurementArithmetic

open Probability QualitativeTies

/-!
# Native realization of fixed-mechanism measurements

There are two recorded nodes: a factual-false action and a pair
containing the measurement label and its output. The only arrow goes
from the action to the pair. One private root supplies the whole
finite noise ticket, whose law is the product specified by the
measurement program. This module connects the exact observed law and
intervention risk to actual native SCM semantics.

The reduction quantifies over that supplied mechanism family. The
same directed graph also admits other native mechanisms.
-/

local infix:50 " ≈ " => QProb.Equiv

private def pairs (left : List A) (right : List B) : List (A × B) :=
  left.flatMap (fun x => right.map (fun y => (x, y)))

private theorem mem_pairs {left : List A} {right : List B} {x : A} {y : B}
    (l : x ∈ left) (r : y ∈ right) : (x, y) ∈ pairs left right :=
  List.mem_flatMap.mpr ⟨x, l, List.mem_map.mpr ⟨y, r, rfl⟩⟩

private theorem bool_complete (b : Bool) : b ∈ [false, true] := by
  cases b <;> decide

private def bankEnumeration (n : Nat) : List (Draw n) :=
  FiniteProduct.enumeration n (fun _ => Bool) (fun _ => [false, true])

private theorem bankEnumeration_complete (draw : Draw n) : draw ∈ bankEnumeration n :=
  FiniteProduct.enumeration_complete n (fun _ => Bool) _ (fun _ => bool_complete) draw

private def noiseEnumeration (program : List (BoundedConstraint n)) : List (Noise program) :=
  pairs (List.finRange (rowCount program)) (pairs [false, true] (pairs [false, true]
    (pairs [false, true] (pairs (bankEnumeration n) (bankEnumeration n)))))

private theorem noise_complete (program : List (BoundedConstraint n)) (unit : Noise program) :
    unit ∈ noiseEnumeration program := by
  obtain ⟨label, enabled, outer, inner, first, second⟩ := unit
  exact mem_pairs (List.mem_finRange label) (mem_pairs (bool_complete enabled)
    (mem_pairs (bool_complete outer) (mem_pairs (bool_complete inner)
      (mem_pairs (bankEnumeration_complete first) (bankEnumeration_complete second)))))

private def noiseDecidableEq (program : List (BoundedConstraint n)) : DecidableEq (Noise program) := by
  letI : DecidableEq (Draw n) := FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)
  change DecidableEq (Fin (rowCount program) × (Bool × (Bool × (Bool × (Draw n × Draw n)))))
  infer_instance

abbrev Output (program : List (BoundedConstraint n)) := Fin (rowCount program) × Bool

private abbrev Value (program : List (BoundedConstraint n)) : Fin 2 → Type :=
  Fin.cases Bool (fun _ => Output program)

private def outputValues (program : List (BoundedConstraint n)) : List (Output program) :=
  deduplicate (pairs (List.finRange (rowCount program)) [false, true])

private theorem output_complete (row : Output program) : row ∈ outputValues program :=
  (mem_deduplicate ..).mpr (mem_pairs (List.mem_finRange row.1) (bool_complete row.2))

private theorem nodes : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

/-- The measured label and bit are one declared finite output domain. -/
abbrev signature (program : List (BoundedConstraint n)) : ObservedSignature where
  count := 2
  Value := Value program
  valueEnumeration := Fin.cases [false, true] (fun _ => outputValues program)
  value_complete := by
    intro i value
    rcases nodes i with rfl | rfl
    · exact bool_complete value
    · exact output_complete value
  value_nodup := by
    intro i
    rcases nodes i with rfl | rfl
    · change ([false, true] : List Bool).Nodup
      decide
    · change (outputValues program).Nodup
      exact deduplicate_nodup _
  defaultValue := Fin.cases false (fun _ => (⟨0, Nat.succ_pos _⟩, false))
  valueDecidableEq := Fin.cases (inferInstance : DecidableEq Bool)
    (fun _ => (inferInstance : DecidableEq (Output program)))
  directed := fun parent child => decide (parent = 0 ∧ child = 1)
  directed_earlier := by
    intro _ _ edge
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true edge
    decide

def graph (program : List (BoundedConstraint n)) : ObservedGraph (signature program) where
  bidirected := fun _ _ => false
  bidirected_symmetric := by intro _ _ impossible; cases impossible
  bidirected_irreflexive := fun _ => rfl

private abbrev latent (program : List (BoundedConstraint n)) : LatentExtension (signature program) where
  count := 1
  Value := fun _ => Noise program
  valueEnumeration := fun _ => noiseEnumeration program
  value_complete := fun _ => noise_complete program
  valueDecidableEq := fun _ => noiseDecidableEq program
  incident := fun _ child => decide (child = 1)

private def mechanism (program : List (BoundedConstraint n))
    (read : Bool → Noise program → Output program) :
    (child : Fin 2) → (signature program).ParentValues child → (latent program).Inputs child → (signature program).Value child :=
  Fin.cases (fun _ _ => false) (Fin.cases
    (fun parents inputs => read (parents 0 rfl) (inputs 0 rfl))
    (fun impossible => Fin.elim0 impossible))

private def rootModel (program : List (BoundedConstraint n)) (model : Model n)
    (read : Bool → Noise program → Output program) : ExactModel (signature program) where
  latent := latent program
  factor := fun _ => model.noise program
  prior := FiniteProduct.record 1 (fun _ => Noise program) (fun _ => model.noise program)
  product_law := FiniteProduct.record_rectangular_probVal 1 _ _
  mechanism := mechanism program read

private theorem compatible (program : List (BoundedConstraint n)) (model : Model n)
    (read : Bool → Noise program → Output program) :
    Compatible (rootModel program model read) (graph program).cliqueRootProjection.observedGraph := by
  let root := rootModel program model read
  have privateSource : root.latent.Markovian := by
    intro source left right atLeft atRight
    have leftEq : left = 1 := of_decide_eq_true atLeft
    have rightEq : right = 1 := of_decide_eq_true atRight
    exact leftEq.trans rightEq.symm
  exact ⟨root.markovian_isCanonicalSemiMarkovian privateSource,
    fun left right => root.latent.markovian_has_no_bidirected privateSource left right⟩

private def nativeOfReadout (program : List (BoundedConstraint n)) (model : Model n)
    (read : Bool → Noise program → Output program) : ProjectedHiddenDAGModel (graph program) :=
  .onCliqueGraph ((rootModel program model read).toHiddenDAGSCM (compatible program model read))

/-- A native member of the supplied mechanism family. -/
def native (program : List (BoundedConstraint n)) (model : Model n) : ProjectedHiddenDAGModel (graph program) :=
  nativeOfReadout program model (readout program)

private def setting (program : List (BoundedConstraint n)) (forced : Bool) :
    HardIntervention (signature program) :=
  ⟨Fin.cases (if forced then some true else none) (fun _ => none)⟩

private theorem setting_false (program : List (BoundedConstraint n)) :
    setting program false = HardIntervention.empty (signature program) := by
  have equal : (setting program false).value = (HardIntervention.empty (signature program)).value := by
    funext i
    rcases nodes i with rfl | rfl <;> rfl
  exact congrArg (HardIntervention.mk (S := signature program)) equal

def force (program : List (BoundedConstraint n)) : HardIntervention (signature program) :=
  setting program true

private def assignment (program : List (BoundedConstraint n)) (action : Bool) (output : Output program) :
    (signature program).Assignment := Fin.cases action (fun _ => output)

private theorem evaluator (program : List (BoundedConstraint n)) (model : Model n)
    (read : Bool → Noise program → Output program) (forced : Bool) (draw : (latent program).Assignment) :
    (rootModel program model read).evalUnder (setting program forced).value draw =
      assignment program forced (read forced (draw 0)) := by
  let M := rootModel program model read
  let target := setting program forced
  have action : M.evalUnder target.value draw 0 = forced := by
    cases forced
    · change M.evalNodeUnder (setting program false).value draw 0 = false
      rw [M.evalNodeUnder_unforced _ _ _ rfl]
      rfl
    · exact M.evalUnder_effectiveness (setting program true).value draw 0 true rfl
  funext child
  rcases nodes child with rfl | rfl
  · exact action
  · change M.evalNodeUnder target.value draw 1 = read forced (draw 0)
    rw [M.evalNodeUnder_unforced _ _ _ rfl]
    change read (M.evalUnder target.value draw 0) (draw 0) = _
    rw [action]

private theorem native_value_of_readout (program : List (BoundedConstraint n)) (model : Model n)
    (read : Bool → Noise program → Output program) (forced : Bool)
    (event : Event (signature program).Assignment) :
    (nativeOfReadout program model read).model.interventionalValue (setting program forced) event ≈
      ((model.noise program).map (read forced)).probVal (fun output => event (assignment program forced output)) := by
  let M := rootModel program model read
  let target := setting program forced
  refine QProb.equiv_trans (M.toHiddenDAGSCM_interventionalValue (compatible program model read) target event)
    (QProb.equiv_trans (M.interventionalValue_eq target.value event) ?_)
  refine QProb.equiv_trans
    (M.prior.probVal_congr _ _ (fun draw => congrArg event (evaluator program model read forced draw))) ?_
  refine QProb.equiv_trans (FiniteProduct.record_coordinate_probVal 1 (Noise program)
    (fun _ => model.noise program) 0 (fun unit => event (assignment program forced (read forced unit)))) ?_
  exact QProb.equiv_symm ((model.noise program).map_probVal (read forced)
    (fun output => event (assignment program forced output)))

private theorem native_value (program : List (BoundedConstraint n)) (model : Model n) (forced : Bool)
    (event : Event (signature program).Assignment) :
    (native program model).model.interventionalValue (setting program forced) event ≈
      (model.experiment program forced).probVal (fun output => event (assignment program forced output)) :=
  native_value_of_readout program model (readout program) forced event

/-- The exact observational law fixes the action at false and retains
the entire label/output law, including every zero cell. -/
def nativeReference (program : List (BoundedConstraint n)) : FiniteProbRecord (signature program).Assignment :=
  (reference program).map (assignment program false)

theorem native_fits_iff (program : List (BoundedConstraint n)) (model : Model n) :
    (∀ event, (native program model).model.observationalValue event ≈ (nativeReference program).probVal event) ↔
      model.Fits program := by
  have factual (event : Event (signature program).Assignment) :
      (native program model).model.observationalValue event ≈
        (model.experiment program false).probVal (fun output => event (assignment program false output)) :=
    by
      have evaluated := native_value program model false event
      rw [setting_false] at evaluated
      exact evaluated
  constructor
  · intro nativeFits event
    let reading : Event (signature program).Assignment := fun sample => event (sample 1)
    exact QProb.equiv_trans (QProb.equiv_symm (factual reading))
      (QProb.equiv_trans (nativeFits reading) ((reference program).map_probVal (assignment program false) reading))
  · intro fitted event
    exact QProb.equiv_trans (factual event) (QProb.equiv_trans (fitted _)
      (QProb.equiv_symm ((reference program).map_probVal (assignment program false) event)))

/-- The target reads the Boolean part of the output after forcing the action. -/
def nativeRisk (program : List (BoundedConstraint n)) (model : Model n) : QProb :=
  (native program model).model.interventionalValue (force program) (fun sample => (sample 1).2)

theorem nativeRisk_eq (program : List (BoundedConstraint n)) (model : Model n) :
    nativeRisk program model ≈ model.risk program :=
  native_value program model true (fun sample => (sample 1).2)

/-- The reverse reduction has an exact native interpretation on the
same supplied mechanism family and one complete observational law. -/
theorem polynomial_solvable_iff_native_disagreement (problem : RationalZeroProblem) :
    let program := compilePolynomial problem
    problem.Solvable ↔
      ∃ left right : Model program.count,
        (∀ event, (native program.tests left).model.observationalValue event ≈ (nativeReference program.tests).probVal event) ∧
        (∀ event, (native program.tests right).model.observationalValue event ≈ (nativeReference program.tests).probVal event) ∧
        ¬ nativeRisk program.tests left ≈ nativeRisk program.tests right := by
  let program := compilePolynomial problem
  refine (polynomial_solvable_iff_disagreement problem).trans ?_
  constructor
  · rintro ⟨left, right, lFits, rFits, differs⟩
    exact ⟨left, right, (native_fits_iff program.tests left).mpr lFits, (native_fits_iff program.tests right).mpr rFits,
      fun same => differs (QProb.equiv_trans (QProb.equiv_symm (nativeRisk_eq program.tests left))
        (QProb.equiv_trans same (nativeRisk_eq program.tests right)))⟩
  · rintro ⟨left, right, lFits, rFits, differs⟩
    exact ⟨left, right, (native_fits_iff program.tests left).mp lFits, (native_fits_iff program.tests right).mp rFits,
      fun same => differs (QProb.equiv_trans (nativeRisk_eq program.tests left)
        (QProb.equiv_trans same (QProb.equiv_symm (nativeRisk_eq program.tests right))))⟩

/-- The constant observational formula zero has its full applicability
domain exactly at the polynomial instances without rational zeros,
within the supplied native mechanism family. -/
theorem polynomial_unsolvable_iff_zero_formula (problem : RationalZeroProblem) :
    let program := compilePolynomial problem
    (¬ problem.Solvable) ↔
      ∀ model : Model program.count,
        (∀ event, (native program.tests model).model.observationalValue event ≈ (nativeReference program.tests).probVal event) →
          nativeRisk program.tests model ≈ QProb.zero := by
  let program := compilePolynomial problem
  constructor
  · intro refuted model observed
    have fits := (native_fits_iff program.tests model).mp observed
    have risk := model.risk_eq program.tests
    have attainable := (fitted_risk_iff program.tests model.enabled).mp ⟨model, fits, risk⟩
    rcases attainable with zero | solves
    · exact QProb.equiv_trans (nativeRisk_eq program.tests model) (QProb.equiv_trans risk zero)
    · exact False.elim (refuted ((compilePolynomial_correct problem).mp solves))
  · intro applies solved
    obtain ⟨left, right, lFits, rFits, differs⟩ := (polynomial_solvable_iff_native_disagreement problem).mp solved
    exact differs (QProb.equiv_trans (applies left lFits) (QProb.equiv_symm (applies right rFits)))

private def inactiveModel : Model n :=
  ⟨⟨fun _ => ⟨half, half_bounded⟩, fun _ => ⟨half, half_bounded⟩⟩,
    ⟨QProb.zero, QProb.zero_le _⟩⟩

private def freeReadout (program : List (BoundedConstraint n)) (answer : Bool)
    (action : Bool) (unit : Noise program) : Output program :=
  if action then (unit.1, answer) else readout program false unit

private def freeModel (program : List (BoundedConstraint n)) (answer : Bool) :
    ProjectedHiddenDAGModel (graph program) :=
  nativeOfReadout program inactiveModel (freeReadout program answer)

private theorem freeModel_fits (program : List (BoundedConstraint n)) (answer : Bool)
    (event : Event (signature program).Assignment) :
    (freeModel program answer).model.observationalValue event ≈ (nativeReference program).probVal event := by
  have observed := native_value_of_readout program inactiveModel (freeReadout program answer) false event
  have original := native_value program inactiveModel false event
  rw [setting_false] at observed original
  have same : (freeModel program answer).model.observationalValue event ≈
      (native program inactiveModel).model.observationalValue event :=
    QProb.equiv_trans observed (QProb.equiv_symm original)
  exact QProb.equiv_trans same
    ((native_fits_iff program inactiveModel).mpr ((inactiveModel.fits_iff program).mpr (Or.inl rfl)) event)

private theorem freeModel_risk (program : List (BoundedConstraint n)) (answer : Bool) :
    (freeModel program answer).model.interventionalValue (force program) (fun sample => (sample 1).2) ≈
      if answer then QProb.one else QProb.zero := by
  have actual := native_value_of_readout program inactiveModel (freeReadout program answer) true
    (fun sample => (sample 1).2)
  refine QProb.equiv_trans actual (QProb.equiv_trans
    ((inactiveModel.noise program).map_probVal (freeReadout program answer true) Prod.snd) ?_)
  change (inactiveModel.noise program).probVal (fun _ => answer) ≈ _
  cases answer
  · exact (inactiveModel.noise program).probVal_false
  · exact (inactiveModel.noise program).normalization

/-- Dropping the supplied measurement rule destroys the reverse
reduction. An unrestricted mechanism can return either constant at
the observationally null action while retaining the entire fixed law. -/
theorem graph_only_disagreement (program : List (BoundedConstraint n)) :
    ∃ left right : ProjectedHiddenDAGModel (graph program),
      (∀ event, left.model.observationalValue event ≈ (nativeReference program).probVal event) ∧
      (∀ event, right.model.observationalValue event ≈ (nativeReference program).probVal event) ∧
      ¬ left.model.interventionalValue (force program) (fun sample => (sample 1).2) ≈
        right.model.interventionalValue (force program) (fun sample => (sample 1).2) := by
  refine ⟨freeModel program false, freeModel program true, freeModel_fits program false,
    freeModel_fits program true, ?_⟩
  intro agrees
  exact (by decide : ¬ QProb.Equiv QProb.zero QProb.one)
    (QProb.equiv_trans (QProb.equiv_symm (freeModel_risk program false))
      (QProb.equiv_trans agrees (freeModel_risk program true)))

end Thesis.Causality.FixedMeasurementArithmetic
