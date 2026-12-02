import Thesis.CausalTransport.IntervalReplacementVerdict
import Thesis.Examples.CoupledReplacement

/-!
The replacement flips a fair upstream bit. Agreement with the downstream
bit changes by `1 - 2a`, where `a` is prior agreement. The margins alone
permit all prior agreement rates, while one interval can certify a
decision. The lower endpoint `a = 1/4` is exactly safe at tolerance
`1/2`.
-/

namespace Thesis.Examples.IntervalReplacementVerdict

open Probability Probability.Distros
open Causality.CoupledSerialHost
open Thesis.Examples.CoupledReplacement (setup marginals agreement readFirst readNext)
open Thesis.Examples.PartialAccessReplacement (fairBit)

abbrev RunType := Run Bool Bool Bool Bool Bool Bool Unit 1 1

def tolerance : QProb := ⟨1, 2, by decide⟩

private def anyProbability : ProbabilityBand := ⟨.zero, .one, by decide⟩

private def agreementEntry (id : Nat) (estimate : ProbabilityBand) : IntervalEntry RunType :=
  ⟨id, .single (.before, agreement), fun bit => if (show Bool from bit) then estimate else anyProbability⟩

private def withBands (entries : List (IntervalEntry RunType))
    (fresh : (entries.map IntervalEntry.id).Nodup) : IntervalLedger setup 1 1 :=
  ⟨marginals, entries, fresh⟩

def wide : IntervalLedger setup 1 1 :=
  withBands [agreementEntry 81 anyProbability] (by decide)

def tightened : IntervalEntry RunType :=
  agreementEntry 82 ⟨⟨1, 4, by decide⟩, ⟨1, 2, by decide⟩, by decide⟩

def low : IntervalEntry RunType :=
  agreementEntry 83 ⟨.zero, ⟨1, 8, by decide⟩, by decide⟩

def narrow : IntervalLedger setup 1 1 := withBands [tightened] (by decide)

def inconsistent : IntervalLedger setup 1 1 := withBands [tightened, low] (by decide)

def lowAgreement : IntervalLedger setup 1 1 := withBands [low] (by decide)

private def exactHalf : Ledger setup 1 1 :=
  ⟨[⟨84, .single (.before, agreement), fairBit.record⟩], by decide⟩

def uncertainChanges : Option (SignedRatio × SignedRatio) :=
  match wide.check tolerance [agreement] with
  | .unresolved safe _ _ bad => some (safe.change agreement, bad.host.change bad.test)
  | _ => none

def narrowSafe : Bool :=
  match narrow.check tolerance [agreement] with
  | .safe .. => true
  | _ => false

def lowAlwaysViolates : Bool :=
  match lowAgreement.check tolerance [agreement] with
  | .violation .. => true
  | _ => false

def inconsistentRejected : Bool :=
  match inconsistent.check tolerance [agreement] with
  | .inconsistent _ => true
  | _ => false

def exactAgrees : Bool :=
  match exactHalf.checkReplacement .zero [agreement], (IntervalLedger.ofExact exactHalf).check .zero [agreement] with
  | .safe .., .safe .. => true
  | _, _ => false

/-- An explicit joint law with agreement mass 1/4 sits at the upper
tolerance. Both component margins are still fair. -/
def boundaryHost : Host setup :=
  Host.ofLaw ⟨⟨[(((), (false, false)), 1), (((), (false, true)), 3),
    (((), (true, false)), 3), (((), (true, true)), 1)], 8, by decide, rfl⟩⟩

#guard match uncertainChanges with
  | some (safe, bad) => decide (Within tolerance safe ∧ ¬ Within tolerance bad)
  | none => false

#guard narrowSafe
#guard lowAlwaysViolates
#guard inconsistentRejected
#guard exactAgrees

theorem boundaryChange : SignedRatio.Equiv (boundaryHost.change agreement) tolerance.toSignedRatio := by
  decide +kernel

theorem boundaryIncluded : Within tolerance (boundaryHost.change agreement) := by
  decide +kernel

end Thesis.Examples.IntervalReplacementVerdict
