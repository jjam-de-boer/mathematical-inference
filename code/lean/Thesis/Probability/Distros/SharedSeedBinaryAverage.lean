import Thesis.Probability.Distros.SharedSeedEntropyChain
import Thesis.Probability.Distros.SharedSeedRejection
import Thesis.Probability.EntropySmallMass

/-!
A positive reference Bernoulli parameter supplies an affine upper bound on
binary entropy via Gibbs comparison. On the lower half of the unit interval
its slope is nonnegative. Evaluating this affine bound at the weighted
mean proves the estimate needed for proposal entropy. Null observed
probabilities and weights contribute without evaluating their logarithms.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

theorem otherMass_add (p : QProb) (bounded : QProb.LE p QProb.one) :
    QProb.Equiv (QProb.add p (otherMass p)) QProb.one := by
  change (p.num * p.den + (p.den - p.num) * p.den) * 1 = 1 * (p.den * p.den)
  rw [Nat.mul_one, Nat.one_mul, ← Nat.add_mul, Nat.add_sub_of_le (num_le_den bounded)]

private def surprisal (p : QProb) (positive : 0 < p.num) : ExactLog :=
  ExactLog.log (PositiveRatio.inv ⟨p.num, p.den, positive, p.den_pos⟩)

private theorem entropy_le_binaryCross (p q : QProb) (hp : QProb.LE p QProb.one)
    (hq : QProb.LE q QProb.one) (positive : 0 < q.num) (otherPositive : 0 < (otherMass q).num) :
    ExactLog.LE (binaryEntropy p)
      (ExactLog.add (ExactLog.scaleRatio p (surprisal q positive))
        (ExactLog.scaleRatio (otherMass p) (surprisal (otherMass q) otherPositive))) := by
  let observed := bitLaw p hp
  let ref := bitLaw q hq
  have referencePositive : ref.GridPositive bitGrid := by
    intro bit _
    cases bit
    · exact (QProb.equiv_num_pos_iff (bitLaw_pmf_false q hq)).mpr otherPositive
    · exact (QProb.equiv_num_pos_iff (bitLaw_pmf_true q hq)).mpr positive
  have entropyBound := observed.entropy_le_crossEntropy ref bitGrid (fun atom _ _ => bitGrid_complete atom.1)
    (fun atom _ _ => bitGrid_complete atom.1) referencePositive
  have first := crossEntropyTerm_congr (bitLaw_pmf_true p hp) (bitLaw_pmf_true q hq)
    (referencePositive true (by decide)) positive
  have second := crossEntropyTerm_congr (bitLaw_pmf_false p hp) (bitLaw_pmf_false q hq)
    (referencePositive false (by decide)) otherPositive
  have cross := ExactLog.add_congr first (ExactLog.add_congr second (ExactLog.equiv_refl ExactLog.zero))
  have transported := (ExactLog.le_congr (bitLaw_entropy p hp) cross).mp entropyBound
  rw [ExactLog.add_zero] at transported
  exact transported

private theorem affine_cross (p : QProb) (bounded : QProb.LE p QProb.one) (yes no : ExactLog) :
    ExactLog.Equiv (ExactLog.add (ExactLog.scaleRatio p yes) (ExactLog.scaleRatio (otherMass p) no))
      (ExactLog.add no (ExactLog.scaleRatio p (ExactLog.sub yes no))) := by
  have split : ExactLog.Equiv (ExactLog.scaleRatio p yes)
      (ExactLog.add (ExactLog.scaleRatio p no) (ExactLog.scaleRatio p (ExactLog.sub yes no))) :=
    ExactLog.equiv_trans (ExactLog.scaleRatio_value_congr p (ExactLog.equiv_symm (ExactLog.add_sub_cancel yes no)))
      (ExactLog.scaleRatio_add_value p no _)
  refine ExactLog.equiv_trans (ExactLog.add_congr split (ExactLog.equiv_refl _)) ?_
  refine ExactLog.equiv_trans (by
    rw [ExactLog.add_assoc]
    exact ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _) |> fun h =>
      ExactLog.equiv_trans h (by rw [← ExactLog.add_assoc]; exact ExactLog.equiv_refl _)) ?_
  apply ExactLog.add_congr _ (ExactLog.equiv_refl _)
  refine ExactLog.equiv_trans (ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight p (otherMass p) no)) ?_
  have normalized := ExactLog.scaleRatio_weight_congr (otherMass_add p bounded) no
  rw [ExactLog.scaleRatio_one] at normalized
  exact normalized

/-- Average binary entropy is bounded at any positive reference up to a
half that bounds the weighted mean of the input parameters. Individual
parameters can be larger than the reference or equal to zero. -/
theorem binaryEntropy_weighted_upper (labels : List A) (weights params : A → QProb)
    (normalized : QProb.Equiv (QProb.listSum (labels.map weights)) QProb.one)
    (bounded : ∀ x ∈ labels, QProb.LE (params x) QProb.one)
    (reference : QProb) (positive : 0 < reference.num) (halfBound : QProb.LE reference half)
    (meanBound : QProb.LE (QProb.listSum (labels.map (fun x => QProb.mul (weights x) (params x)))) reference) :
    ExactLog.LE (ExactLog.listSum (labels.map (fun x => ExactLog.scaleRatio (weights x) (binaryEntropy (params x)))))
      (binaryEntropy reference) := by
  have halfOne : QProb.LE half QProb.one := by decide
  have refBound := QProb.le_trans halfBound halfOne
  have h : reference.num * 2 ≤ 1 * reference.den := halfBound
  have otherPositive : 0 < (otherMass reference).num := by
    change 0 < reference.den - reference.num
    omega
  let yes := surprisal reference positive
  let no := surprisal (otherMass reference) otherPositive
  let slope := ExactLog.sub yes no
  have increasing : ExactLog.LE ExactLog.zero slope := by
    apply (ExactLog.zero_le_sub_iff _ _).mpr
    apply (ExactLog.log_le_log_iff _ _).mpr
    change reference.den * reference.num ≤ reference.den * (reference.den - reference.num)
    apply Nat.mul_le_mul_left
    omega
  have row (x : A) (present : x ∈ labels) :
      ExactLog.LE (ExactLog.scaleRatio (weights x) (binaryEntropy (params x)))
        (ExactLog.add (ExactLog.scaleRatio (weights x) no)
          (ExactLog.scaleRatio (QProb.mul (weights x) (params x)) slope)) := by
    have proposed := entropy_le_binaryCross (params x) reference (bounded x present) refBound positive otherPositive
    have combined := (ExactLog.le_congr (ExactLog.equiv_refl _) (affine_cross _ (bounded x present) yes no)).mp proposed
    have pieces := ExactLog.scaleRatio_add_value (weights x) no (ExactLog.scaleRatio (params x) slope)
    rw [ExactLog.scaleRatio_mul] at pieces
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) pieces).mp
      (ExactLog.scaleRatio_mono (weights x) combined)
  have terms := ExactLog.listSum_map_le labels _ _ row
  let average := QProb.listSum (labels.map (fun x => QProb.mul (weights x) (params x)))
  have constant := ExactLog.equiv_trans (ExactLog.listSum_scaleRatio_weights (labels.map weights) no)
    (ExactLog.scaleRatio_weight_congr normalized no)
  rw [ExactLog.scaleRatio_one] at constant
  rw [List.map_map] at constant
  have variation := ExactLog.listSum_scaleRatio_weights (labels.map (fun x => QProb.mul (weights x) (params x))) slope
  rw [List.map_map] at variation
  have total := ExactLog.equiv_trans (ExactLog.listSum_map_add labels _ _)
    (ExactLog.add_congr constant variation)
  have less := ExactLog.add_le_add (ExactLog.le_refl no) (ExactLog.scaleRatio_weight_mono meanBound slope increasing)
  have refEntropy : ExactLog.Equiv (binaryEntropy reference) (ExactLog.add no (ExactLog.scaleRatio reference slope)) := by
    simp only [binaryEntropy, entropyTerm, positive, otherPositive, ↓reduceDIte]
    exact affine_cross reference refBound yes no
  exact ExactLog.le_trans ((ExactLog.le_congr (ExactLog.equiv_refl _) total).mp terms)
    ((ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.equiv_symm refEntropy)).mp less)

end Thesis.Probability.Distros.SharedSeedAcceptance
