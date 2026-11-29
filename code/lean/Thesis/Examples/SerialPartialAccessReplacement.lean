import Thesis.CausalTransport.SerialPartialAccessReplacement
import Thesis.Examples.PartialAccessReplacement

/-!
# An output-dependent adjacent replacement

The first component supplies a fair bit. When that bit is true, the
surrounding mechanism sets the next component to read its own private fair
bit. Otherwise the downstream output is false. Flipping both private
bits changes neither boundary law, and the host still has risk 1/4.
-/

namespace Thesis.Examples.SerialPartialAccessReplacement

open Probability Causality.FeedForwardSCM Causality.PartialAccessSCM
open Thesis.Examples.PartialAccessReplacement

def face : SerialInterface Bool Bool Bool Bool Bool Bool Unit :=
  ⟨PartialAccessReplacement.face, Alphabet.bool, Alphabet.bool, Alphabet.bool.labels⟩

def downstream (flip : Bool) : Component Bool Bool Bool :=
  { keep with evaluate := fun bit setting => setting && Bool.xor bit flip }

def wired : SerialContext Bool Bool Bool Bool Bool Bool Unit 1 1 where
  firstRoute _ _ _ _ := false
  nextRoute _ _ _ transcript _ := transcript 0
  test _ _ _ _ result := result 0

private def accepted (check : ReplacementCheck PartialAccessReplacement.face left right worlds) : Bool :=
  match check with
  | .equivalent _ => true
  | .distinguished .. => false

private theorem accepted_certificate (check : ReplacementCheck PartialAccessReplacement.face left right worlds)
    (success : accepted check = true) : BoundaryEquivalent left right worlds := by
  cases check with
  | equivalent proof => exact proof
  | distinguished test different => cases success

private def firstCheck := PartialAccessReplacement.face.checkReplacement keep (component false true) 1

private def nextCheck := PartialAccessReplacement.face.checkReplacement (downstream false) (downstream true) 1

private theorem firstSame : BoundaryEquivalent keep (component false true) 1 :=
  accepted_certificate firstCheck (by decide +kernel)

private theorem nextSame : BoundaryEquivalent (downstream false) (downstream true) 1 :=
  accepted_certificate nextCheck (by decide +kernel)

/-- Apply the adjacent theorem to certificates obtained by the finite
component checker and a route that uses the preceding output. -/
theorem hostAgreement : QProb.Equiv (face.risk keep (downstream false) wired)
    (face.risk (component false true) (downstream true) wired) :=
  face.risk_preserved wired firstSame nextSame

def quarter : QProb := ⟨1, 4, by decide⟩

def beforeRisk : QProb := face.risk keep (downstream false) wired

def afterRisk : QProb := face.risk (component false true) (downstream true) wired

#guard decide (QProb.Equiv beforeRisk quarter) && decide (QProb.Equiv afterRisk quarter)

private def firstOutput (_ _ : Bool) (_ : Unit) (first : Transcript Bool 1) : Event (Transcript Bool 1) :=
  fun _ => first 0

def beforeConditional : Option QProb := face.conditional? keep (downstream false) wired firstOutput

def afterConditional : Option QProb :=
  face.conditional? (component false true) (downstream true) wired firstOutput

theorem conditionalAgreement : ConditionalAgreement beforeConditional afterConditional :=
  face.conditional_preserved wired firstOutput firstSame nextSame

#guard match beforeConditional, afterConditional with
  | some left, some right => decide (QProb.Equiv left ⟨1, 2, by decide⟩) &&
      decide (QProb.Equiv right ⟨1, 2, by decide⟩)
  | _, _ => false

end Thesis.Examples.SerialPartialAccessReplacement
