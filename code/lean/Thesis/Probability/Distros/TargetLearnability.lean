import Thesis.Probability.Distros.StochasticLearnability
import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.Distros.ConditionalInformation

/-!
For a causal readout interpreted as a finite target value at each
hypothesis, the information objective uses the joint law of that
target and the allowed experiment's transcript. Several mechanisms can
share one target while yielding different transcript distributions.
The objective uses their actual prior-weighted mixture.
-/

namespace Thesis.Probability.Distros.StochasticStudy

open FiniteProbRecord ExactLog

variable {H : Type u} {C : Type w} {Y : Type v}

def targetJoint (study : StochasticStudy H Y) (target : H → C) (prior : Distro H) :
    Distro (C × Y) :=
  ⟨(RecordMixture.ofSelector prior.record
    (fun h => ((study.row h).map (fun y => (target h, y))).record)).law⟩

/-- The selected target and transcript grids are explicit. The joint
grid is complete for the declared finite type of outcome pairs. -/
structure TargetGrid (C : Type w) (Y : Type v) where
  target : EntropyGrid C
  outcomes : EntropyGrid Y
  pairs : EntropyGrid (C × Y)
  targetComplete : ∀ c, c ∈ target.cells
  outcomesComplete : ∀ y, y ∈ outcomes.cells
  pairsComplete : ∀ pair, pair ∈ pairs.cells

variable [DecidableEq C] [DecidableEq Y]

def TargetGrid.information (grid : TargetGrid C Y) (joint : Distro (C × Y)) : ExactLog :=
  mutualInformation
    ((joint.map Prod.fst).entropy grid.target (fun atom _ _ => grid.targetComplete atom.1))
    ((joint.map Prod.snd).entropy grid.outcomes (fun atom _ _ => grid.outcomesComplete atom.1))
    (joint.entropy grid.pairs (fun atom _ _ => grid.pairsComplete atom.1))

def targetGain (study : StochasticStudy H Y) (readout : H → C)
    (grid : TargetGrid C Y) (prior : Distro H) : ExactLog :=
  grid.information (study.targetJoint readout prior)

theorem TargetGrid.information_le_target (grid : TargetGrid C Y) (joint : Distro (C × Y)) :
    LE (grid.information joint)
      ((joint.map Prod.fst).entropy grid.target (fun atom _ _ => grid.targetComplete atom.1)) := by
  let population := (joint.map Prod.fst).entropy grid.target (fun atom _ _ => grid.targetComplete atom.1)
  let transcript := (joint.map Prod.snd).entropy grid.outcomes (fun atom _ _ => grid.outcomesComplete atom.1)
  let missing := joint.conditionalEntropyMap Prod.snd grid.pairs grid.outcomes
  have chain := joint.entropy_map_chain_supported Prod.snd grid.pairs grid.outcomes
    (fun atom _ _ => grid.pairsComplete atom.1) (fun atom _ _ => grid.outcomesComplete atom.1)
    (fun cell _ => grid.outcomesComplete cell.2)
  have rearrange : Equiv (grid.information joint) (sub population missing) := by
    change Equiv (mutualInformation population transcript _ ) _
    refine equiv_trans (add_congr (add_comm _ _) (equiv_refl _)) ?_
    exact mutualInformation_eq_inner_minus_conditional _ _ _ _ chain
  have neg := (neg_le_neg_iff _ _).mpr (joint.conditionalEntropyMap_nonneg Prod.snd grid.pairs grid.outcomes)
  exact (le_congr (equiv_symm rearrange) (by rw [neg_zero, add_zero]; exact equiv_refl _)).mp
    ((add_le_add_left_iff _ _ population).mpr neg)

/-- A declaration of the same target-transcript law forces the same
information value regardless of the hypothesis encoding or experiment
record used to realize that law. -/
theorem targetGain_sameJoint {K : Type x} (study : StochasticStudy H Y) (other : StochasticStudy K Y)
    (readout : H → C) (second : K → C) (grid : TargetGrid C Y) (prior : Distro H) (alternative : Distro K)
    (same : (study.targetJoint readout prior).SameLaw (other.targetJoint second alternative)) :
    Equiv (study.targetGain readout grid prior) (other.targetGain second grid alternative) := by
  unfold targetGain TargetGrid.information mutualInformation sub
  exact add_congr (add_congr (Distro.entropy_sameLaw (same.map Prod.fst) _ _ _)
    (Distro.entropy_sameLaw (same.map Prod.snd) _ _ _)) (neg_congr (Distro.entropy_sameLaw same _ _ _))

end Thesis.Probability.Distros.StochasticStudy
