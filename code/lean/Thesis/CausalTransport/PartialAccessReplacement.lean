import Thesis.Causality.PartialAccessSCM
import Thesis.Probability.Distros.LawEquivalence

/-!
# Exactly what a host can distinguish

For each permitted open-loop plan, retain the joint law of the visible
signal and the transcript. The outside can route its plan by that signal,
but cannot select hidden states in one signal fibre. These finite laws
characterize the permitted host tests. Their singleton entries also give
a finite search for a distinguishing host.
-/

namespace Thesis.Causality.PartialAccessSCM

open Probability Probability.Distros FeedForwardSCM

def Component.boundary (component : Component I O V) (plan : Plan I worlds) :
    Distro (V × Transcript O worlds) :=
  component.law.map fun unit => (component.signal unit, component.transcript unit plan)

def BoundaryEquivalent (left right : Component I O V) (worlds : Nat) : Prop :=
  ∀ plan : Plan I worlds, (left.boundary plan).SameLaw (right.boundary plan)

private def inSignals [DecidableEq V] (labels : List V) (signal : U → V) (event : Event U) :
    Event U := fun unit => decide (signal unit ∈ labels) && event unit

private theorem inSignals_cons [DecidableEq V] (head : V) (tail : List V)
    (signal : U → V) (event : Event U) :
    inSignals (head :: tail) signal event =
      union (fun unit => decide (signal unit = head) && event unit)
        (inSignals tail signal event) := by
  funext unit
  by_cases atHead : signal unit = head <;> by_cases inTail : signal unit ∈ tail <;>
    simp [inSignals, union, atHead, inTail]

private theorem inSignals_disjoint [DecidableEq V] {head : V} {tail : List V}
    (fresh : head ∉ tail) (signal : U → V) (event : Event U) :
    disjoint (fun unit => decide (signal unit = head) && event unit)
      (inSignals tail signal event) := by
  intro unit first rest
  have atHead := of_decide_eq_true (Bool.and_eq_true_iff.mp first).1
  have inTail := of_decide_eq_true (Bool.and_eq_true_iff.mp rest).1
  exact fresh (atHead ▸ inTail)

private theorem signal_partition [DecidableEq V] (labels : List V) (distinct : labels.Nodup)
    (left : FiniteProbRecord U) (right : FiniteProbRecord U')
    (s : U → V) (s' : U' → V) (event : Event U) (event' : Event U')
    (slices : ∀ v ∈ labels,
      QProb.Equiv (left.probVal (fun unit => decide (s unit = v) && event unit))
        (right.probVal (fun unit => decide (s' unit = v) && event' unit))) :
    QProb.Equiv (left.probVal (inSignals labels s event))
      (right.probVal (inSignals labels s' event')) := by
  induction labels with
  | nil =>
    exact QProb.equiv_trans (left.probVal_false) (QProb.equiv_symm right.probVal_false)
  | cons head tail ih =>
    have parts := List.nodup_cons.mp distinct
    rw [inSignals_cons, inSignals_cons]
    exact QProb.equiv_trans (left.probVal_union_disjoint _ _ (inSignals_disjoint parts.1 s event))
      (QProb.equiv_trans (QProb.add_congr (slices head (List.mem_cons_self ..))
        (ih parts.2 (fun v listed => slices v (List.mem_cons_of_mem _ listed))))
        (QProb.equiv_symm
          (right.probVal_union_disjoint _ _ (inSignals_disjoint parts.1 s' event'))))

/-- Route by the visible signal before inspecting a joint transcript.
Splitting into signal fibres permits a different plan in each fibre. -/
theorem routing_preserved (signals : FiniteWitness V) {left right : Component I O V}
    {worlds : Nat} (same : BoundaryEquivalent left right worlds)
    (route : V → Plan I worlds) (test : V → Event (Transcript O worlds)) :
    QProb.Equiv (left.law.record.probVal (fun unit =>
      test (left.signal unit) (left.transcript unit (route (left.signal unit)))))
      (right.law.record.probVal (fun unit =>
        test (right.signal unit) (right.transcript unit (route (right.signal unit))))) := by
  letI : DecidableEq V := signals.decidableEq
  let labels := deduplicate signals.enumeration
  have complete (v : V) : v ∈ labels :=
    (mem_deduplicate _ _).mpr (signals.enumeration_complete v)
  let observe (component : Component I O V) (unit : component.UnitState) :=
    test (component.signal unit)
      (component.transcript unit (route (component.signal unit)))
  have allSignals (component : Component I O V) :
      inSignals labels component.signal (observe component) = observe component := by
    funext unit
    simp only [inSignals, decide_eq_true (complete _), Bool.true_and]
  change QProb.Equiv (left.law.record.probVal (observe left))
    (right.law.record.probVal (observe right))
  rw [← allSignals left, ← allSignals right]
  apply signal_partition labels (deduplicate_nodup _)
  intro v _
  let plan := route v
  let event : Event (V × Transcript O worlds) :=
    fun reading => decide (reading.1 = v) && test v reading.2
  have slice (component : Component I O V) :
      QProb.Equiv (component.law.record.probVal
        (fun unit => decide (component.signal unit = v) && observe component unit))
        ((component.boundary plan).record.probVal event) := by
    apply QProb.equiv_symm
    refine QProb.equiv_trans (component.law.map_probVal _ _) ?_
    apply component.law.record.probVal_congr
    intro unit
    by_cases visible : component.signal unit = v <;> simp [event, observe, plan, visible]
  exact QProb.equiv_trans (slice left) (QProb.equiv_trans (same plan event)
    (QProb.equiv_symm (slice right)))

/-- Two actual host tests agree when their visible signal and fixed-plan
transcript laws agree, including with independent outside randomness. -/
theorem Interface.risk_preserved (face : Interface I O V E)
    {left right : Component I O V} {worlds : Nat}
    (same : BoundaryEquivalent left right worlds) (context : Context I O V E worlds) :
    QProb.Equiv (face.risk left context) (face.risk right context) := by
  refine QProb.equiv_trans (face.risk_eq_boundary left context) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (face.risk_eq_boundary right context))
  apply face.outside.record.product_probVal_equiv_of_slices
  intro outside
  exact routing_preserved face.signals same
    (fun signal => context.route signal outside) (fun signal => context.test signal outside)

/-- A legal context can set a fixed plan and report any test of the
visible signal and its joint transcript. Its outside draw is ignored. -/
def boundaryTest (plan : Plan I worlds) (event : Event (V × Transcript O worlds)) :
    Context I O V E worlds :=
  ⟨fun _ _ => plan, fun visible _ transcript => event (visible, transcript)⟩

theorem Interface.boundaryTest_risk (face : Interface I O V E) (component : Component I O V)
    (plan : Plan I worlds) (event : Event (V × Transcript O worlds)) :
    QProb.Equiv (face.risk component (boundaryTest plan event))
      ((component.boundary plan).record.probVal event) := by
  refine QProb.equiv_trans (face.risk_eq_boundary component _) ?_
  refine QProb.equiv_trans (face.outside.record.product_probVal_right component.law.record
    (fun unit => event (component.signal unit, component.transcript unit plan))) ?_
  exact QProb.equiv_symm (component.law.map_probVal _ _)

theorem Interface.contextual_equivalence_iff (face : Interface I O V E) (left right : Component I O V)
    (worlds : Nat) :
    (∀ context : Context I O V E worlds, QProb.Equiv (face.risk left context) (face.risk right context)) ↔
      BoundaryEquivalent left right worlds := by
  constructor
  · intro equal plan event
    exact QProb.equiv_trans (QProb.equiv_symm (face.boundaryTest_risk left plan event))
      (QProb.equiv_trans (equal (boundaryTest plan event)) (face.boundaryTest_risk right plan event))
  · exact face.risk_preserved

/-- Test the evidence and joint numerator in the same host route. A
zero-probability condition has no conditional answer. -/
def Interface.conditional? (face : Interface I O V E) (component : Component I O V)
    (context : Context I O V E worlds) (condition : V → E → Event (Transcript O worlds)) :
    Option QProb :=
  let denominator := face.risk component { context with test := condition }
  let numerator := face.risk component { context with test := fun v e t => condition v e t && context.test v e t }
  if positive : 0 < denominator.num then some (QProb.div numerator denominator positive) else none

def ConditionalAgreement : Option QProb → Option QProb → Prop
  | none, none => True
  | some left, some right => QProb.Equiv left right
  | _, _ => False

theorem Interface.conditional_preserved (face : Interface I O V E)
    {left right : Component I O V} (same : BoundaryEquivalent left right worlds)
    (context : Context I O V E worlds) (condition : V → E → Event (Transcript O worlds)) :
    ConditionalAgreement (face.conditional? left context condition) (face.conditional? right context condition) := by
  have denominator := face.risk_preserved same { context with test := condition }
  have numerator := face.risk_preserved same
    { context with test := fun v e t => condition v e t && context.test v e t }
  have support := QProb.equiv_num_pos_iff denominator
  by_cases positive : 0 < (face.risk left { context with test := condition }).num
  · have other := support.mp positive
    simp only [Interface.conditional?, dif_pos positive, dif_pos other, ConditionalAgreement]
    exact QProb.div_congr numerator denominator positive other
  · have other := fun supported => positive (support.mpr supported)
    simp only [Interface.conditional?, dif_neg positive, dif_neg other, ConditionalAgreement]

private def readings (face : Interface I O V E) (worlds : Nat) :
    FiniteWitness (V × Transcript O worlds) :=
  face.signals.product (face.outputs.vector worlds).labels

private def boundaryCells (face : Interface I O V E) (worlds : Nat) :
    FiniteWitness (Plan I worlds × (V × Transcript O worlds)) :=
  (face.settings.vector worlds).labels.product (readings face worlds)

private def readingEvent (face : Interface I O V E) (worlds : Nat)
    (reading : V × Transcript O worlds) : Event (V × Transcript O worlds) :=
  @FiniteProbRecord.singletonEvent _ (readings face worlds).decidableEq reading

inductive ReplacementCheck (face : Interface I O V E) (left right : Component I O V) (worlds : Nat) where
  | equivalent (proved : BoundaryEquivalent left right worlds)
  | distinguished (test : Context I O V E worlds)
      (different : ¬ QProb.Equiv (face.risk left test) (face.risk right test))

/-- Check the finite laws and synthesize a concrete permitted host test at
the first disagreement. Only registered plans and accessible readings
enter this search. -/
def Interface.checkReplacement (face : Interface I O V E) (left right : Component I O V)
    (worlds : Nat) : ReplacementCheck face left right worlds := by
  let cells := boundaryCells face worlds
  let different := fun (cell : Plan I worlds × (V × Transcript O worlds)) =>
    decide (¬ QProb.Equiv ((left.boundary cell.1).record.probVal (readingEvent face worlds cell.2))
      ((right.boundary cell.1).record.probVal (readingEvent face worlds cell.2)))
  cases found : cells.enumeration.find? different with
  | none =>
    apply ReplacementCheck.equivalent
    intro plan event
    let labels := readings face worlds
    letI : DecidableEq (V × Transcript O worlds) := labels.decidableEq
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ (deduplicate labels.enumeration)
      (deduplicate_nodup _) (fun reading =>
        (mem_deduplicate _ _).mpr (labels.enumeration_complete reading))
    intro reading
    have noDifference := List.find?_eq_none.mp found (plan, reading)
      (cells.enumeration_complete (plan, reading))
    by_cases same : QProb.Equiv ((left.boundary plan).record.probVal (readingEvent face worlds reading))
        ((right.boundary plan).record.probVal (readingEvent face worlds reading))
    · exact same
    · exact False.elim (noDifference (decide_eq_true same))
  | some cell =>
    let event := readingEvent face worlds cell.2
    refine ReplacementCheck.distinguished (boundaryTest cell.1 event) ?_
    have differs : ¬ QProb.Equiv ((left.boundary cell.1).record.probVal event)
        ((right.boundary cell.1).record.probVal event) :=
      of_decide_eq_true (List.find?_some (p := different) found)
    intro same
    apply differs
    exact QProb.equiv_trans (QProb.equiv_symm (face.boundaryTest_risk left cell.1 event))
      (QProb.equiv_trans same (face.boundaryTest_risk right cell.1 event))

end Thesis.Causality.PartialAccessSCM
