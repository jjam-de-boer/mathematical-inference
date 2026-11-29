import Thesis.CausalTransport.PartialAccessReplacement

/-!
# Shared information and same-unit tests

Keeping or flipping a fair hidden bit yields the same joint transcript
when the signal hides the bit. A readable bit instead lets the host
compare the component's output against that bit. In a separate pair,
setting-dependent flipping preserves every single-setting law but
changes a same-unit comparison between two settings.
-/

namespace Thesis.Examples.PartialAccessReplacement

open Probability Probability.Distros Causality Causality.FeedForwardSCM Causality.PartialAccessSCM

def fairBit : Distro Bool :=
  ⟨⟨[(false, 1), (true, 1)], 2, by decide, rfl⟩⟩

def noOutside : Distro Unit := ⟨⟨[((), 1)], 1, by decide, rfl⟩⟩

def face : Interface Bool Bool Bool Unit where
  settings := Alphabet.bool
  outputs := Alphabet.bool
  signals := Alphabet.bool.labels
  outsideLabels := FiniteWitness.ofList [()] (by intro sample; cases sample; simp) (by decide)
  outside := noOutside

/-- With access disabled the signal is constant, but the component
itself still sees the hidden bit. -/
def component (visible flip : Bool) : Component Bool Bool Bool where
  UnitState := Bool
  law := fairBit
  signal bit := visible && bit
  evaluate bit _ := Bool.xor bit flip

def hiddenAgrees : Bool :=
  match face.checkReplacement (component false false) (component false true) 2 with
  | .equivalent _ => true
  | .distinguished .. => false

#guard hiddenAgrees

/-- Evaluate the distinguishing context returned by the checker on
both actual hosts. -/
def visibleWitnessRisks : Option (QProb × QProb) :=
  let left := component true false
  let right := component true true
  match face.checkReplacement left right 1 with
  | .distinguished test _ => some (face.risk left test, face.risk right test)
  | _ => none

private def exhibitsDifference : Option (QProb × QProb) → Bool
  | some (left, right) => decide (¬ QProb.Equiv left right)
  | none => false

#guard exhibitsDifference visibleWitnessRisks

def keep : Component Bool Bool Bool := component false false

private def settingOutput : ObservedSignature :=
  FeedForwardSCM.signature (fun _ : Fin 2 => Bool) (fun _ => Alphabet.bool)

private def inputNode : Fin settingOutput.count := ⟨0, by decide⟩

private def outputNode : Fin settingOutput.count := ⟨1, by decide⟩

private def changeAtTrueMechanisms : Mechanisms settingOutput Bool :=
  fun bit child parents =>
    if atInput : child = inputNode then false
    else Bool.xor bit (parents inputNode (by
      apply decide_eq_true
      change 0 < child.val
      have nonzero : child.val ≠ 0 := fun zero => atInput (Fin.ext zero)
      omega))

/-- View a two-node SCM as the local component. The legal setting is a
hard intervention on its input. The readout is its other node. -/
def changeAtTrue : Component Bool Bool Bool :=
  let model := changeAtTrueMechanisms.model fairBit.record
  Component.ofModel model (fun _ => false)
    (fun setting => (HardIntervention.empty settingOutput).set inputNode setting)
    (fun assignment => assignment outputNode)

def oneWorldAgrees : Bool :=
  match face.checkReplacement keep changeAtTrue 1 with
  | .equivalent _ => true
  | _ => false

def twoWorldWitnessRisks : Option (QProb × QProb) :=
  match face.checkReplacement keep changeAtTrue 2 with
  | .distinguished test _ => some (face.risk keep test, face.risk changeAtTrue test)
  | _ => none

#guard oneWorldAgrees && exhibitsDifference twoWorldWitnessRisks

private def testTrue : Context Bool Bool Bool Unit 1 :=
  ⟨fun _ _ _ => false, fun _ _ transcript => transcript 0⟩

def unsupportedCondition : Option QProb :=
  face.conditional? keep testTrue (fun signal _ _ => signal)

#guard unsupportedCondition.isNone

end Thesis.Examples.PartialAccessReplacement
