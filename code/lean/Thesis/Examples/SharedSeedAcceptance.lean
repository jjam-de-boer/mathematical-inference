import Thesis.Probability.Distros.SharedSeedTwoBit
import Thesis.Probability.Distros.SharedSeedZeroCost
import Thesis.Probability.Distros.SharedSeedOneFlip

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

-- A non-binary slice: the best one-product proposal draws each
-- bit with probability 1/3 and accepts exactly one success.
private def threeBitWitness : Protocol Unit 3 :=
  iidWitness 3 (sliceFraction 3 1 (by decide)) (by decide)

example : QProb.Equiv (threeBitWitness.acceptance 1) ⟨4, 9, by decide⟩ := by decide
example : ExactLog.Equiv threeBitWitness.cost ExactLog.zero := by decide
example : QProb.Equiv ((certainWitness 3 1).acceptance 1) QProb.one := by decide
example : ExactLog.Equiv (certainWitness 3 1).cost (sliceLog 3 1) := by decide

-- At rate 3/4 the weight-one slice with three words uses seed masses
-- 1/2, 1/4 and 1/4. The extra tickets are attached to the first label.
private def threeBitWord : Word 3 := fun i => decide (i = 0)
private def oneFlipExample : Protocol (Word 3) 3 :=
  oneFlipWitness 1 threeBitWord threeQuarters (by decide) (by decide) (by decide) 0

example : QProb.Equiv (oneFlipExample.acceptance 1) threeQuarters := by decide
example : QProb.Equiv (oneFlipExample.seed.pmf threeBitWord) half := by decide
example : ExactLog.Equiv oneFlipExample.cost (ExactLog.ofSignedRatio ⟨3, 2, by decide⟩) := by
  let reduced := fun word : Word 3 => if word = threeBitWord then half else quarter
  refine ExactLog.equiv_trans
    (oneFlipWitness_cost 1 threeBitWord threeQuarters (by decide) (by decide) (by decide) 0) ?_
  refine ExactLog.equiv_trans (ExactLog.listSum_map_congr (sliceGrid 3 1).cells _
    (fun word => entropyTerm (reduced word)) (fun word _ => entropyTerm_congr ?_)) ?_
  · by_cases same : word = threeBitWord
    · subst word
      decide
    · unfold reduced oneFlipSeedMass
      rw [if_neg same, Code.oneFlipSeedMass_other _ _ _ _ same]
      decide
  · change ExactLog.Equiv (ExactLog.listSum [entropyTerm half, entropyTerm quarter, entropyTerm quarter]) _
    decide

end Thesis.Examples.SharedSeedAcceptance
