import Thesis.CausalTransport.PartialAccessReplacement
import Thesis.Probability.FiniteProductReindex

/-!
# Adjacent replacement inside a native host

The upstream and downstream components have independent latent units, and
the common outside draw is independent of both. Both routing mechanisms
can read the two declared signals and the outside draw. The downstream
route can also use the upstream transcript, with the output alphabet of
that transcript part of the typing of the connection. There is no feedback.

Each boundary certificate uses the world's declared count for its own
component. An outside mechanism may adapt the second plan to the entire
first transcript. Each component still uses one unit for all settings of
its plan, and neither route can inspect the hidden part of either unit.
-/

namespace Thesis.Causality.PartialAccessSCM

open Probability Probability.Distros FeedForwardSCM

/-- The first interface supplies the common outside law. The second
component declares its own allowed settings, outputs and visible signal. -/
structure SerialInterface (I O V J P W E : Type) where
  first : Interface I O V E
  nextSettings : Alphabet J
  nextOutputs : Alphabet P
  nextSignals : FiniteWitness W

structure SerialContext (I O V J P W E : Type) (firstWorlds nextWorlds : Nat) where
  firstRoute : V → W → E → Plan I firstWorlds
  nextRoute : V → W → E → Transcript O firstWorlds → Plan J nextWorlds
  test : V → W → E → Transcript O firstWorlds → Event (Transcript P nextWorlds)

private def atFour {motive : Fin 4 → Sort u}
    (first : motive 0) (second : motive 1) (third : motive 2) (fourth : motive 3) :
    (i : Fin 4) → motive i
  | ⟨0, _⟩ => first
  | ⟨1, _⟩ => second
  | ⟨2, _⟩ => third
  | ⟨3, _⟩ => fourth
  | ⟨i + 4, impossible⟩ => False.elim (by omega)

private def SerialValues (I O P : Type) (firstWorlds nextWorlds : Nat) : Fin 4 → Type :=
  atFour (motive := fun _ => Type) (Plan I firstWorlds) (Transcript O firstWorlds) (Transcript P nextWorlds) Bool

/-- Values in topological order are the first plan, the first transcript,
the second transcript, and the host's Boolean verdict. -/
def SerialInterface.signature (face : SerialInterface I O V J P W E)
    (firstWorlds nextWorlds : Nat) : ObservedSignature :=
  FeedForwardSCM.signature (SerialValues I O P firstWorlds nextWorlds)
    (atFour (motive := fun i => Alphabet (SerialValues I O P firstWorlds nextWorlds i))
      (face.first.settings.vector firstWorlds) (face.first.outputs.vector firstWorlds)
      (face.nextOutputs.vector nextWorlds) Alphabet.bool)

def SerialContext.verdict (context : SerialContext I O V J P W E firstWorlds nextWorlds)
    (left : Component I O V) (right : Component J P W)
    (outside : E) (leftUnit : left.UnitState) (rightUnit : right.UnitState) : Bool :=
  let v := left.signal leftUnit
  let w := right.signal rightUnit
  let first := left.transcript leftUnit (context.firstRoute v w outside)
  let next := right.transcript rightUnit (context.nextRoute v w outside first)
  context.test v w outside first next

private def SerialInterface.mechanisms (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds) :
    Mechanisms (face.signature firstWorlds nextWorlds) (E × (left.UnitState × right.UnitState)) :=
  fun (outside, leftUnit, rightUnit) =>
    let v := left.signal leftUnit
    let w := right.signal rightUnit
    atFour (motive := fun i => (face.signature firstWorlds nextWorlds).ParentValues i →
        (face.signature firstWorlds nextWorlds).Value i)
      (fun _ => context.firstRoute v w outside)
      (fun parents => left.transcript leftUnit (parents (0 : Fin 4) rfl))
      (fun parents =>
        right.transcript rightUnit (context.nextRoute v w outside (parents (1 : Fin 4) rfl)))
      (fun parents => context.test v w outside (parents (1 : Fin 4) rfl) (parents (2 : Fin 4) rfl))

/-- Compile one unit into the response table of the actual native host. -/
def SerialInterface.table (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds)
    (unit : E × (left.UnitState × right.UnitState)) :
    SharedResponse.Table (face.signature firstWorlds nextWorlds) :=
  (face.mechanisms left right context).table unit

private def SerialInterface.execution (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds) :
    E × (left.UnitState × right.UnitState) → (face.signature firstWorlds nextWorlds).Assignment :=
  fun (outside, leftUnit, rightUnit) =>
    let v := left.signal leftUnit
    let w := right.signal rightUnit
    let firstPlan := context.firstRoute v w outside
    let first := left.transcript leftUnit firstPlan
    let next := right.transcript rightUnit (context.nextRoute v w outside first)
    atFour (motive := (face.signature firstWorlds nextWorlds).Value)
      firstPlan first next (context.test v w outside first next)

/-- A fixed unit gives the same verdict in the native response table and
the staged execution. This pointwise fact can also be used in paired
tests before any joint law on the latent units has been chosen. -/
theorem SerialInterface.evalTable_verdict (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds)
    (unit : E × (left.UnitState × right.UnitState)) :
    SharedResponse.evalNode (face.signature firstWorlds nextWorlds)
      (HardIntervention.empty (face.signature firstWorlds nextWorlds)).value
      (face.table left right context unit) (3 : Fin 4) =
      context.verdict left right unit.1 unit.2.1 unit.2.2 := by
  apply (face.mechanisms left right context).eval_eq unit
    (HardIntervention.empty (face.signature firstWorlds nextWorlds))
    (face.execution left right context unit) _ (3 : Fin 4)
  intro child
  have possibilities : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases possibilities child with rfl | rfl | rfl | rfl <;> rfl

def SerialInterface.host (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds) :
    ExactModel (face.signature firstWorlds nextWorlds) :=
  (face.mechanisms left right context).model
    (face.first.outside.record.product (left.law.record.product right.law.record))

def SerialInterface.risk (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds) : QProb :=
  (face.host left right context).interventionalValue
    (HardIntervention.empty (face.signature firstWorlds nextWorlds)).value
    (fun assignment => assignment (3 : Fin 4))

/-- The serial boundary evaluation calculates the verdict of the native
host under the stated product law. -/
theorem SerialInterface.risk_eq_boundary (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds) :
    QProb.Equiv (face.risk left right context)
      ((face.first.outside.record.product (left.law.record.product right.law.record)).probVal
        (fun (outside, leftUnit, rightUnit) => context.verdict left right outside leftUnit rightUnit)) := by
  refine QProb.equiv_trans (SharedResponse.model_interventionalValue _ _ _ _) ?_
  refine QProb.equiv_trans (FiniteProbRecord.map_probVal _ _ _) ?_
  apply FiniteProbRecord.probVal_congr
  intro unit
  exact face.evalTable_verdict left right context unit

/-- Two adjacent replacements preserve the native host's verdict. Fixing
one unit and the outside draw leaves a legal signal-routed query of the
other component. The product law legitimizes that argument in both orders. -/
theorem SerialInterface.risk_preserved (face : SerialInterface I O V J P W E)
    {left left' : Component I O V} {right right' : Component J P W}
    (context : SerialContext I O V J P W E firstWorlds nextWorlds)
    (firstSame : BoundaryEquivalent left left' firstWorlds)
    (nextSame : BoundaryEquivalent right right' nextWorlds) :
    QProb.Equiv (face.risk left right context) (face.risk left' right' context) := by
  refine QProb.equiv_trans (face.risk_eq_boundary left right context) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (face.risk_eq_boundary left' right' context))
  apply face.first.outside.record.product_probVal_equiv_of_slices
  intro outside
  -- Hold the first unit fixed while replacing the second. Given its
  -- visible signal we can already compute the first transcript.
  have nextPreserved := left.law.record.product_probVal_equiv_of_slices
    right.law.record right'.law.record
    (fun pair => context.verdict left right outside pair.1 pair.2)
    (fun pair => context.verdict left right' outside pair.1 pair.2) (by
      intro leftUnit
      let v := left.signal leftUnit
      let first w := left.transcript leftUnit (context.firstRoute v w outside)
      exact routing_preserved face.nextSignals nextSame
        (fun w => context.nextRoute v w outside (first w))
        (fun w => context.test v w outside (first w)))
  refine QProb.equiv_trans nextPreserved ?_
  -- Hold the new second unit fixed. Its reaction to any output of the
  -- first component is now a permitted test of the first transcript.
  refine QProb.equiv_trans (left.law.record.product_swap_probVal right'.law.record _) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm
    (left'.law.record.product_swap_probVal right'.law.record _))
  apply right'.law.record.product_probVal_equiv_of_slices
  intro rightUnit
  let w := right'.signal rightUnit
  exact routing_preserved face.first.signals firstSame (fun v => context.firstRoute v w outside)
    (fun v first => context.test v w outside first
      (right'.transcript rightUnit (context.nextRoute v w outside first)))

/-- Conditioning on a host observation uses one and the same execution
for evidence and verdict. An impossible observation yields no value. -/
def SerialInterface.conditional? (face : SerialInterface I O V J P W E)
    (left : Component I O V) (right : Component J P W)
    (context : SerialContext I O V J P W E firstWorlds nextWorlds)
    (condition : V → W → E → Transcript O firstWorlds → Event (Transcript P nextWorlds)) :
    Option QProb :=
  let denominator := face.risk left right { context with test := condition }
  let numerator := face.risk left right
    { context with test := fun v w e first next => condition v w e first next &&
        context.test v w e first next }
  if positive : 0 < denominator.num then some (QProb.div numerator denominator positive) else none

theorem SerialInterface.conditional_preserved (face : SerialInterface I O V J P W E)
    {left left' : Component I O V} {right right' : Component J P W}
    (context : SerialContext I O V J P W E firstWorlds nextWorlds)
    (condition : V → W → E → Transcript O firstWorlds → Event (Transcript P nextWorlds))
    (firstSame : BoundaryEquivalent left left' firstWorlds)
    (nextSame : BoundaryEquivalent right right' nextWorlds) :
    ConditionalAgreement (face.conditional? left right context condition)
      (face.conditional? left' right' context condition) := by
  have denominator := face.risk_preserved { context with test := condition } firstSame nextSame
  have numerator := face.risk_preserved
    { context with test := fun v w e first next => condition v w e first next &&
        context.test v w e first next } firstSame nextSame
  have support := QProb.equiv_num_pos_iff denominator
  by_cases positive : 0 < (face.risk left right { context with test := condition }).num
  · have other := support.mp positive
    simp only [SerialInterface.conditional?, dif_pos positive, dif_pos other, ConditionalAgreement]
    exact QProb.div_congr numerator denominator positive other
  · have other := fun supported => positive (support.mpr supported)
    simp only [SerialInterface.conditional?, dif_neg positive, dif_neg other, ConditionalAgreement]

end Thesis.Causality.PartialAccessSCM
