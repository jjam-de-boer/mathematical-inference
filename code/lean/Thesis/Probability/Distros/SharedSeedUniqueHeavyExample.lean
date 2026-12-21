import Thesis.Probability.Distros.SharedSeedThreeWordCubicObjective
import Thesis.Probability.Distros.SharedSeedTargetFlipObjective

/-!
# A unique-heaviest three-word coefficient

On the same five-bit code as the tied example, use the law
`(1/2,1/3,1/6)`. The first word is the unique heaviest. Its
only two-flip destination is the second word, so the weighted
objective is maximized by putting half of the direction on each
of those two flipped coordinates. The distance-three move to
the lightest word does not enter the quadratic coefficient.

The certified coefficient is `ln(3/2)/2` in natural units.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.UniqueHeavyExample

open ConstructiveReal FiniteProbRecord FiniteProduct Distance ThreeWordTie

local instance exampleWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- An exact asymmetric target on the three accepted words. -/
def law : Distro (Word 5) :=
  ⟨⟨[(first,3),(second,2),(light,1)],6,by decide,by decide⟩⟩

private theorem firstIn : first ∈ code.grid.cells := by decide +kernel
private theorem secondIn : second ∈ code.grid.cells := by decide +kernel

/-- All three cells are live and the selected centre is uniquely heaviest. -/
theorem law_positive : law.GridPositive code.grid := by
  intro w inside
  change w ∈ [first,second,light] at inside
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at inside
  rcases inside with rfl | rfl | rfl <;> decide +kernel

theorem strictly_heaviest (w : Word 5) (inside : w ∈ code.grid.cells) (apart : w ≠ first) :
    QProb.LT (law.pmf w) (law.pmf first) := by
  change w ∈ [first,second,light] at inside
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at inside
  rcases inside with h | rfl | rfl
  · exact False.elim (apart h)
  · decide +kernel
  · decide +kernel

private theorem maximal (w : Word 5) (inside : w ∈ code.grid.cells) :
    QProb.LE (law.pmf w) (law.pmf first) := by
  by_cases same : w = first
  · subst w
    exact QProb.le_refl _
  · exact Nat.le_of_lt (strictly_heaviest w inside same)

private def score := ExactLog.log ⟨3,2,by decide,by decide⟩
private def best := ExactLog.scaleRatio ⟨1,4,by decide⟩ score
private def objective := targetFlipObjective code law law_positive first firstIn maximal 2

private theorem log_ratio : ExactLog.Equiv (flipScore law first second) score := by
  let hi : PositiveRatio := ⟨(law.pmf first).num,(law.pmf first).den,law_positive first firstIn,(law.pmf first).den_pos⟩
  let lo : PositiveRatio := ⟨(law.pmf second).num,(law.pmf second).den,law_positive second secondIn,(law.pmf second).den_pos⟩
  refine ExactLog.equiv_trans (flipScore_log_ratio law first second (law_positive first firstIn)
    (law_positive second secondIn)) ?_
  exact (ExactLog.log_equiv_log_iff (hi.mul lo.inv) ⟨3,2,by decide,by decide⟩).mpr (by decide +kernel)

private def pairMass (w : Weights 5) : QProb := ⟨w.num 0*w.num 1,w.den*w.den,Nat.mul_pos w.positive w.positive⟩

private theorem pairMass_cap (w : Weights 5) : QProb.LE (pairMass w) ⟨1,4,by decide⟩ := by
  let third : QProb :=
    ⟨w.num 2*w.num 3*w.num 4,w.den*w.den*w.den,Nat.mul_pos (Nat.mul_pos w.positive w.positive) w.positive⟩
  exact QProb.le_trans (QProb.le_add_left (pairMass w) third) (double_add_triple_le_quarter w)

private theorem score_shape (weights : Weights 5) :
    ExactLog.Equiv (objective.score weights) (ExactLog.scaleRatio (pairMass weights) score) := by
  have shape := targetFlipObjective_score code law law_positive first firstIn maximal 2 weights
  have only : code.grid.cells.filter (fun w => decide (distance first w = 2)) = [second] := by decide +kernel
  have support : differences first second = [0,1] := by decide +kernel
  change ExactLog.Equiv ((targetFlipObjective code law law_positive first firstIn maximal 2).score weights) _
  rw [shape,only]
  simp only [List.map_cons,List.map_nil,ExactLog.listSum,ExactLog.add_zero,support]
  have weightsEq : QProb.Equiv (monomial weights [0,1]) (pairMass weights) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _)) ?_
    exact QProb.equiv_refl _
  exact ExactLog.scaleRatio_congr weightsEq log_ratio

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem scalar_score (q : QProb) :
    Equiv (ExactLog.scaleRatio q score).interpret (mul (qreal q) score.interpret) :=
  equiv_trans (ExactLog.interpret_scaleRatio _ _) (scaleRatio_mul _ _)

private theorem best_weighted : Equiv (objective.value 0) best.interpret := by
  have scoreNonnegative : LE zero score.interpret :=
    (le_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)).mp (ExactLog.interpret_mono
      ((ExactLog.log_le_log_iff PositiveRatio.one ⟨3,2,by decide,by decide⟩).mpr (by decide +kernel)))
  have upper : LE (objective.value 0) best.interpret := (objective.value_is_supremum 0).2 best.interpret (fun weights => by
    have le : LE (qreal (pairMass weights)) (qreal ⟨1,4,by decide⟩) :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (pairMass_cap weights))
    exact (le_congr (equiv_symm (equiv_trans (ExactLog.interpret_congr (score_shape weights)) (scalar_score _)))
      (equiv_symm (scalar_score _))).mp (mul_le_mul_nonnegative_right scoreNonnegative le))
  have attained : ExactLog.Equiv (objective.score pairDirection) best :=
    ExactLog.equiv_trans (score_shape pairDirection)
      (ExactLog.scaleRatio_weight_congr (show QProb.Equiv (pairMass pairDirection) ⟨1,4,by decide⟩ by decide +kernel) _)
  have lower := (le_congr (ExactLog.interpret_congr attained) (equiv_refl _)).mp
    ((objective.value_is_supremum 0).1 pairDirection)
  exact ⟨upper,lower⟩

/-- The nonuniform target has one distance-two destination and its
certified coefficient is exactly half the natural log of 3/2. -/
theorem coefficient :
    Equiv (targetFlipCoefficient code law law_positive first firstIn maximal 2 0)
      (mul (qreal ⟨1,2,by decide⟩) (mul score.interpret lnTwo)) := by
  let weight := qreal ⟨1,4,by decide⟩
  let two := qreal (QProb.ofNat 2)
  let realScore := score.interpret
  let centerMass : PositiveRatio :=
    ⟨(law.pmf first).num,(law.pmf first).den,law_positive first firstIn,(law.pmf first).den_pos⟩
  have inverse : Equiv (qreal (oddsPower centerMass.inv.toQProb 1)) two :=
    (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr (by decide +kernel))
  have value : Equiv (objective.value 0) (mul weight realScore) :=
    equiv_trans best_weighted (scalar_score ⟨1,4,by decide⟩)
  change Equiv (mul (qreal (oddsPower centerMass.inv.toQProb 1)) (mul (objective.value 0) lnTwo)) _
  refine equiv_trans (mul_congr inverse (mul_congr value (equiv_refl _))) ?_
  refine equiv_trans (mul_congr (equiv_refl _) (mul_assoc _ _ _)) ?_
  refine equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr ?_ (equiv_refl _))
  unfold weight two qreal
  exact equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr (by decide +kernel))

end Thesis.Probability.Distros.SharedSeedAcceptance.UniqueHeavyExample
