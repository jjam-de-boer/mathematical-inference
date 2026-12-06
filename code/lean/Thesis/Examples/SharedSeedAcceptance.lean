import Thesis.Probability.Distros.SharedSeedTwoBit

/-!
The endpoint and interior comparisons run on the literal finite mixture
records. In the interior example, the accepted mass `3/4` is split
into two cells of mass `3/8`. The cost comes from the original seed
probabilities `2/3, 1/3`, before any evidence is observed.
-/

namespace Thesis.Examples.SharedSeedAcceptance

open Probability Probability.Distros.SharedSeedAcceptance

local instance sampleWordDecEq (n : Nat) : DecidableEq (Word n) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def quarter : QProb := ⟨1, 4, by decide⟩
private def threeQuarters : QProb := ⟨3, 4, by decide⟩

private def halfExample : Protocol Bool 2 :=
  twoBitWitness half (by decide) (by decide) (by decide)

private def middleExample : Protocol Bool 2 :=
  twoBitWitness threeQuarters (by decide) (by decide) (by decide)

private def certainExample : Protocol Bool 2 :=
  twoBitWitness QProb.one (by decide) (by decide) (by decide)

example : QProb.LE quarter (halfExample.acceptance weightOne) := by decide
example : QProb.Equiv (halfExample.acceptance weightOne) half := by decide
example : ExactLog.Equiv halfExample.cost ExactLog.zero := by decide

example : QProb.Equiv (middleExample.acceptance weightOne) threeQuarters := by decide
example : QProb.Equiv (middleExample.proposal.probVal
    (FiniteProbRecord.singletonEvent (bitWord false true))) ⟨3, 8, by decide⟩ := by decide
example : QProb.Equiv (middleExample.proposal.probVal
    (FiniteProbRecord.singletonEvent (bitWord true false))) ⟨3, 8, by decide⟩ := by decide
example : ExactLog.Equiv middleExample.cost (binaryEntropy ⟨2, 3, by decide⟩) := by decide

example : QProb.Equiv (certainExample.acceptance weightOne) QProb.one := by decide
example : ExactLog.Equiv certainExample.cost (ExactLog.log (PositiveRatio.ofNat 2 (by decide))) := by decide

end Thesis.Examples.SharedSeedAcceptance
