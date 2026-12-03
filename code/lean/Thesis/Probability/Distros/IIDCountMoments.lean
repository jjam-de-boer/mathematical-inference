import Thesis.Probability.Distros.PairedCountSampling
import Thesis.Probability.Distros.Concentration
import Thesis.Probability.QProbOrder

/-!
# Moments of counts under categorical IID sampling

Counting a cell is summing its indicator on independent draws. This
argument applies to any categorical type, including a product type of
two readings observed together on one unit.
-/

namespace Thesis.Probability.Distros

namespace IIDCount

variable {A : Type} [DecidableEq A]

def count (law : Distro A) (category : A) (trials : Nat) : NatDistro (List A) :=
  ⟨iidWordDistro law trials, List.count category⟩

private def indicator (law : Distro A) (category : A) : NatDistro A :=
  ⟨law, fun value => if value == category then 1 else 0⟩

private theorem indicatorMean (law : Distro A) (category : A) :
    mean (indicator law category) = law.record.probVal (FiniteProbRecord.singletonEvent category) := by
  rw [mean_expectNat]
  unfold Distro.expectNat FiniteProbRecord.probVal
  congr 1
  change natIntegral law.record.atoms (indicator law category).embed =
    FiniteProbRecord.eventMass law.record.atoms (FiniteProbRecord.singletonEvent category)
  generalize law.record.atoms = atoms
  induction atoms with
  | nil => rfl
  | cons atom rest ih =>
    rw [natIntegral, ih]
    by_cases hit : atom.1 = category <;>
      simp [FiniteProbRecord.eventMass, indicator, FiniteProbRecord.singletonEvent, hit]

private theorem indicatorVariance (law : Distro A) (category : A) :
    QProb.LE (variance (indicator law category)) QProb.one := by
  let μ := indicator law category
  have equal : secondMoment μ = mean μ := by
    rw [secondMoment, rawMoment_expectNat, mean_expectNat]
    congr 1
    funext value
    change (if value == category then 1 else 0 : Nat) ^ 2 = (if value == category then 1 else 0)
    cases hit : (value == category) <;> simp_all
  have bound : QProb.LE (variance μ) (secondMoment μ) := by
    have balance := variance_balance μ
    have below : QProb.LE (variance μ) (QProb.add (variance μ) (QProb.mul (mean μ) (mean μ))) := by
      exact QProb.le_congr (QProb.add_zero _) (QProb.equiv_refl _)
        (QProb.add_le_add (QProb.le_refl _) (QProb.zero_le _))
    exact QProb.le_congr (QProb.equiv_refl _) balance below
  rw [equal, indicatorMean] at bound
  exact QProb.le_trans bound (law.record.probVal_le_one _)

private theorem count_cons (category value : A) (word : List A) :
    (value :: word).count category = (if value == category then 1 else 0) + word.count category := by
  rw [List.count_cons, Nat.add_comm]

theorem mean_count (law : Distro A) (category : A) (trials : Nat) :
    QProb.Equiv (mean (count law category trials))
      (QProb.scale trials (law.record.probVal (FiniteProbRecord.singletonEvent category))) := by
  induction trials with
  | zero => simp [count, iidWordDistro, mean_expectNat, Distro.expectNat, Distro.pointMass, natIntegral,
      QProb.Equiv, QProb.scale]
  | succ trials ih =>
    let first := indicator law category
    let tail := count law category trials
    let joined := independentSum first tail
    let cons := fun pair : A × List A => pair.1 :: pair.2
    change QProb.Equiv (mean (joined.map cons (List.count category))) _
    rw [joined.mean_map]
    have embed : (fun pair : A × List A => (cons pair).count category) = joined.embed :=
      funext (fun pair => count_cons category pair.1 pair.2)
    rw [embed]
    refine QProb.equiv_trans (independentSum_mean first tail) ?_
    rw [show mean first = _ from indicatorMean law category]
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih) ?_
    simp only [QProb.Equiv, QProb.add, QProb.scale, Nat.succ_mul, Nat.add_mul]
    ac_rfl

theorem variance_bound (law : Distro A) (category : A) (trials : Nat) :
    QProb.LE (variance (count law category trials)) (QProb.ofNat trials) := by
  induction trials with
  | zero =>
    change 0 ≤ 0
    exact Nat.le_refl _
  | succ trials ih =>
    let first := indicator law category
    let tail := count law category trials
    let joined := independentSum first tail
    let cons := fun pair : A × List A => pair.1 :: pair.2
    change QProb.LE (variance (joined.map cons (List.count category))) _
    rw [joined.variance_map]
    have embed : (fun pair : A × List A => (cons pair).count category) = joined.embed :=
      funext (fun pair => count_cons category pair.1 pair.2)
    rw [embed]
    refine QProb.le_congr (QProb.equiv_symm (independentSum_variance first tail)) ?_
      (QProb.add_le_add (indicatorVariance law category) ih)
    simpa [Nat.add_comm] using QProb.ofNat_add 1 trials

end IIDCount

end Thesis.Probability.Distros
