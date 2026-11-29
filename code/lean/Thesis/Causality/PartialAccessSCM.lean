import Thesis.Causality.FeedForwardSCM
import Thesis.Probability.Distros.Record

/-!
# A component inside a host with restricted access

A component can inspect its entire latent unit. Its surroundings can
inspect only the declared signal and their own independent draw. A
setting describes an allowed boundary input and local intervention. A
plan evaluates several settings on the same unit. The resulting host
SCM has three stages: an upstream plan, the joint component transcript,
and a downstream Boolean test.
-/

namespace Thesis.Causality.PartialAccessSCM

open Probability Probability.Distros FeedForwardSCM

/-- `I` is the alphabet of allowed boundary settings, including any
local surgeries. `V` is the signal readable by the outside. -/
structure Component (I O V : Type) where
  UnitState : Type
  law : Distro UnitState
  signal : UnitState → V
  evaluate : UnitState → I → O

/-- Obtain the local evaluator by running an actual SCM at the registered
hard settings. The outside receives only the supplied signal of its unit. -/
def Component.ofModel (model : ExactModel S) (signal : model.latent.Assignment → V)
    (setting : I → HardIntervention S) (readout : S.Assignment → O) : Component I O V :=
  ⟨model.latent.Assignment, ⟨model.prior⟩, signal,
    fun unit input => readout (model.evalUnder (setting input).value unit)⟩

structure Interface (I O V E : Type) where
  settings : Alphabet I
  outputs : Alphabet O
  signals : FiniteWitness V
  outsideLabels : FiniteWitness E
  outside : Distro E

abbrev Plan (I : Type) (worlds : Nat) := Fin worlds → I
abbrev Transcript (O : Type) (worlds : Nat) := Fin worlds → O

structure Context (I O V E : Type) (worlds : Nat) where
  route : V → E → Plan I worlds
  test : V → E → Event (Transcript O worlds)

def Component.transcript (component : Component I O V) (unit : component.UnitState)
    (plan : Plan I worlds) : Transcript O worlds :=
  fun world => component.evaluate unit (plan world)

private def HostValues (I O : Type) (worlds : Nat) : Fin 3 → Type :=
  Fin.cases (Plan I worlds) (fun rest => Fin.cases (Transcript O worlds) (fun _ => Bool) rest)

private def Interface.hostAlphabet (face : Interface I O V E) (worlds : Nat) :
    (i : Fin 3) → Alphabet (HostValues I O worlds i) :=
  Fin.cases (motive := fun i => Alphabet (HostValues I O worlds i))
    (face.settings.vector worlds)
    (fun rest => Fin.cases (motive := fun j => Alphabet (HostValues I O worlds j.succ))
      (face.outputs.vector worlds) (fun _ => Alphabet.bool) rest)

def Interface.hostSignature (face : Interface I O V E) (worlds : Nat) : ObservedSignature :=
  FeedForwardSCM.signature (HostValues I O worlds) (face.hostAlphabet worlds)

/-- The outside actions see the signal and a private draw from the fixed
product law. Only the middle equation can read the rest of the unit. -/
private def Interface.hostMechanisms (face : Interface I O V E) (component : Component I O V)
    (context : Context I O V E worlds) :
    Mechanisms (face.hostSignature worlds) (E × component.UnitState) :=
  fun unit =>
    Fin.cases (motive := fun i => (face.hostSignature worlds).ParentValues i →
      (face.hostSignature worlds).Value i)
      (fun _ => context.route (component.signal unit.2) unit.1)
      (fun rest => Fin.cases
        (motive := fun j => (face.hostSignature worlds).ParentValues j.succ →
          (face.hostSignature worlds).Value j.succ)
        (fun parents => component.transcript unit.2 (parents (0 : Fin 3) rfl))
        (fun final parents =>
          context.test (component.signal unit.2) unit.1
            (parents (1 : Fin 3) (by exact decide_eq_true (by change 1 < final.val + 1 + 1; omega)))) rest)

def Interface.host (face : Interface I O V E) (component : Component I O V)
    (context : Context I O V E worlds) : ExactModel (face.hostSignature worlds) :=
  (face.hostMechanisms component context).model (face.outside.record.product component.law.record)

def Interface.risk (face : Interface I O V E) (component : Component I O V)
    (context : Context I O V E worlds) : QProb :=
  (face.host component context).interventionalValue (HardIntervention.empty (face.hostSignature worlds)).value
    (fun assignment => assignment (2 : Fin 3))

/-- The host's output is the boundary calculation evaluated once on an
independent outside draw and one actual component unit. In particular
the transcript uses that same unit for every setting in the plan. -/
theorem Interface.risk_eq_boundary (face : Interface I O V E) (component : Component I O V)
    (context : Context I O V E worlds) :
    QProb.Equiv (face.risk component context)
      ((face.outside.record.product component.law.record).probVal (fun pair =>
        let visible := component.signal pair.2
        context.test visible pair.1
          (component.transcript pair.2 (context.route visible pair.1)))) := by
  let execution (unit : E × component.UnitState) : (face.hostSignature worlds).Assignment :=
    let visible := component.signal unit.2
    let plan := context.route visible unit.1
    let output := component.transcript unit.2 plan
    Fin.cases (motive := (face.hostSignature worlds).Value) plan
      (fun rest => Fin.cases (motive := fun j => (face.hostSignature worlds).Value j.succ)
        output (fun _ => context.test visible unit.1 output) rest)
  apply (face.hostMechanisms component context).interventionalValue
    (face.outside.record.product component.law.record) (HardIntervention.empty (face.hostSignature worlds))
    execution _ (fun assignment => assignment (2 : Fin 3))
  intro unit child
  have possibilities : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases possibilities child with rfl | rfl | rfl <;> rfl

end Thesis.Causality.PartialAccessSCM
