import Thesis.CausalTransport.CoupledReplacementBounds
import Thesis.Examples.SerialPartialAccessReplacement

/-!
# Fair marginals leave the replacement effect undetermined

Both components use fair bits. The first replacement flips its bit
on the original unit and the host reports whether the outputs agree.
A paired observation of the two original outputs identifies their
agreement probability, which neither marginal determines.
-/

namespace Thesis.Examples.CoupledReplacement

open Probability Probability.Distros Causality
open Causality.FeedForwardSCM Causality.CoupledSerialHost
open Thesis.Examples.PartialAccessReplacement (component face fairBit)

def serialFace := Thesis.Examples.SerialPartialAccessReplacement.face

def setup : Setup Bool Bool Bool Bool Bool Bool Unit where
  face := serialFace
  original := component false false
  replacement := component false true
  downstream := component false false
  Link := Bool
  links := Alphabet.bool
  originalUnit := id
  replacementUnit := id
  originalUnits := Alphabet.bool.labels
  replacementUnits := Alphabet.bool.labels
  downstreamUnits := Alphabet.bool
  outsideDefault := ()

def agreement : Test Bool Bool Bool Bool Bool Bool Unit 1 1 where
  firstRoute _ _ _ _ := false
  nextRoute _ _ _ _ _ := false
  test _ _ _ first next := first 0 == next 0

def readFirst : Test Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  { agreement with test := fun _ _ _ first _ => first 0 }

def readNext : Test Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  { agreement with test := fun _ _ _ _ next => next 0 }

def marginals : Ledger setup 1 1 := ⟨[], by decide⟩

def paired : Ledger setup 1 1 where
  entries :=
    [⟨30, .paired (.before, readFirst) (.before, readNext),
      ⟨[((false, false), 1), ((true, true), 1)], 2, by decide, rfl⟩⟩]
  uniqueIds := by decide

def inconsistent : Ledger setup 1 1 where
  entries := [⟨31, .single (.before, readFirst), ⟨[(false, 1)], 1, by decide, rfl⟩⟩]
  uniqueIds := by decide

def risks (ledger : Ledger setup 1 1) : Option (SignedRatio × SignedRatio) :=
  match ledger.solveChange agreement with
  | .infeasible _ => none
  | .bounded sharp => some (sharp.lower, sharp.upper)

private def hasEndpoints (value : Option (SignedRatio × SignedRatio)) (lower upper : SignedRatio) : Bool :=
  match value with
  | some (lo, hi) => decide (SignedRatio.Equiv lo lower ∧ SignedRatio.Equiv hi upper)
  | none => false

#guard hasEndpoints (risks marginals) (.neg .one) .one

#guard hasEndpoints (risks paired) (.neg .one) (.neg .one)

/-- Inspect the rejecting witness using its compiled native host, as
opposed to merely reading the bound that triggered the rejection. -/
def counterexampleChange : Option SignedRatio :=
  match marginals.checkReplacement .zero [agreement] with
  | .counterexample test _ witness _ _ _ => some (witness.change test)
  | _ => none

#guard match counterexampleChange with
  | some gap => decide (SignedRatio.Equiv gap (.neg .one))
  | none => false

def pairedSafe : Bool :=
  match paired.checkReplacement .zero [readNext] with
  | .safe .. => true
  | _ => false

#guard pairedSafe

def inconsistentExcluded : Bool :=
  match inconsistent.checkReplacement .zero [] with
  | .infeasible _ => true
  | _ => false

#guard inconsistentExcluded

def independent : Host setup :=
  Host.ofLaw ⟨serialFace.first.outside.record.product (fairBit.record.product fairBit.record)⟩

/-- On the product law the newly fitted native host is literally the
existing serial host in each phase. -/
theorem independent_same_native_host (phase : Phase) :
    independent.risk (phase, agreement) =
      serialFace.risk (match phase with
        | .before => setup.original
        | .after => setup.replacement) setup.downstream agreement := by
  cases phase <;> rfl

private def firstCheck :=
  face.checkReplacement (component false false) (component false true) 1

private def accepted (check : PartialAccessSCM.ReplacementCheck face
    (component false false) (component false true) 1) : Bool :=
  match check with
  | .equivalent _ => true
  | .distinguished .. => false

private theorem accepted_certificate (check : PartialAccessSCM.ReplacementCheck face
    (component false false) (component false true) 1) (success : accepted check = true) :
    PartialAccessSCM.BoundaryEquivalent setup.original setup.replacement 1 := by
  cases check with
  | equivalent agrees => exact agrees
  | distinguished test different =>
    change false = true at success
    exact False.elim (Bool.noConfusion success)

private theorem firstSame : PartialAccessSCM.BoundaryEquivalent setup.original setup.replacement 1 :=
  accepted_certificate firstCheck (by decide +kernel)

/-- The existing serial replacement theorem applies on the product
coupling and gives equality for the same native risk. -/
theorem independentAgreement :
    QProb.Equiv (independent.risk (.before, agreement)) (independent.risk (.after, agreement)) := by
  rw [independent_same_native_host, independent_same_native_host]
  exact serialFace.risk_preserved agreement firstSame (fun _ _ => QProb.equiv_refl _)

#guard decide (SignedRatio.Equiv (independent.change agreement) .zero)

end Thesis.Examples.CoupledReplacement
