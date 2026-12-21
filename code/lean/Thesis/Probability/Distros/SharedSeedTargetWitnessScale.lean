import Thesis.Probability.Distros.SharedSeedTargetCalibration
import Thesis.Probability.Distros.SharedSeedDistanceWitness

/-!
# Relating the corrected target's odds scale to physical rejection

The raw favoured product obeys an odds bound that depends on its
own modal mass and own rejected mass. Correcting a nonuniform
target rescales both of these masses by the same seed weight.
The resulting inequality uses the actual retained centre mass
and actual rejection of the corrected protocol, before conditioning.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance targetScaleWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem cancel_left {p a b : QProb} (positive : 0 < p.num)
    (bound : QProb.LE (QProb.mul p a) (QProb.mul p b)) : QProb.LE a b := by
  change (p.num*a.num)*(p.den*b.den) ≤ (p.num*b.num)*(p.den*a.den) at bound
  have move (v w : Nat) : (p.num*v)*(p.den*w) = (p.num*p.den)*(v*w) := by ac_rfl
  rw [move,move] at bound
  exact Nat.le_of_mul_le_mul_left bound (Nat.mul_pos positive p.den_pos)

private theorem factor_rejection (m r b scale : QProb) (factor : QProb.Equiv r (QProb.mul m b)) :
    QProb.Equiv (QProb.mul scale (QProb.add m r))
      (QProb.mul m (QProb.mul scale (QProb.add QProb.one b))) := by
  have sum : QProb.Equiv (QProb.add m r) (QProb.mul m (QProb.add QProb.one b)) :=
    QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm (QProb.mul_one m)) factor)
      (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) sum) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) ?_
  exact QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm scale m) (QProb.equiv_refl _))
    (QProb.mul_assoc _ _ _)

/-- The normalized scaled odds of a fitted product have enough total
scale to realize the measured rejection against its retained centre.
The deterministic deficit corrections preserve this comparison. -/
theorem target_witness_rejection_le_scale {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (center : Word n) (listed : center ∈ code.grid.cells) (centerLive : 0 < (target.pmf center).num)
    (weights : Weights n) (scale : QProb) (unit : QProb.LT scale QProb.one)
    (small : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one)
    (fits : code.TargetProductFits target center (Code.scaledOdds weights.prob scale) listed) :
    let odds := Code.scaledOdds weights.prob scale
    let W := code.targetProduct target center odds listed centerLive
    let kept := QProb.mul (W.proposal.probVal code.accept) (target.pmf center)
    QProb.LE (code.rejection W) (QProb.mul scale (QProb.add kept (code.rejection W))) := by
  intro odds W kept
  let R := code.targetProductComponent center odds listed
  let b := Code.oddsEventSum center odds (complement code.accept)
  let m := R.probVal (singletonEvent center)
  let d := R.probVal (complement code.accept)
  have modalLive : 0 < m.num := code.targetProduct_center_positive center odds listed
  have normalized := scaled_weights_sum weights scale
  have component : QProb.LE d (QProb.mul scale (QProb.add m d)) :=
    code.odds_component_rejection_le_scale center listed weights scale unit normalized small
  have likelihood : QProb.Equiv d (QProb.mul m b) :=
    code.oddsProduct_event_likelihood center odds listed small (complement code.accept)
  have compare : QProb.LE b (QProb.mul scale (QProb.add QProb.one b)) :=
    cancel_left modalLive (QProb.le_congr likelihood (factor_rejection m d b scale likelihood) component)
  have weighted := QProb.mul_le_mul (QProb.le_refl kept) compare
  have factored : QProb.Equiv (code.rejection W) (QProb.mul kept b) :=
    code.targetProduct_rejection_mul target center odds listed centerLive targetSupport fits small
  exact QProb.le_congr (QProb.equiv_symm factored)
    (QProb.equiv_symm (factor_rejection kept (code.rejection W) b scale factored)) weighted

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
