import Thesis.Probability.ExchangeableCountEntropy
import Thesis.Probability.Distros.LogExpectation
import Thesis.Probability.Distros.BinomialMoments

/-!
# The binomial form with a fixed mean

The entropy on the original exchangeable strings is the count entropy
plus the expected log multiplicity. For a binomial reference with
positive weights, adding that multiplicity to its negative log mass
gives an affine function of the count. The mean fixes its expectation,
so finite Gibbs comparison gives the binomial optimum.
-/

namespace Thesis.Probability.Distros.ExchangeableCountEntropy

open Combinatorics

def countGrid (n : Nat) : EntropyGrid (Fin (n + 1)) :=
  ⟨List.finRange (n + 1), Probability.finRange_nodup (n + 1)⟩

private theorem countSupport (n : Nat) (law : Distro (Fin (n + 1))) :
    law.AlmostSurely (fun value => value ∈ (countGrid n).cells) :=
  fun atom _ _ => List.mem_finRange atom.1

def multiplicityScore (n : Nat) (k : Fin (n + 1)) : ExactLog :=
  ExactLog.log (multiplicity n k)

def countEntropy (n : Nat) (law : Distro (Fin (n + 1))) : ExactLog :=
  ExactLog.add (law.entropy (countGrid n) (countSupport n law))
    (law.logExpectation (countGrid n) (countSupport n law) (multiplicityScore n))

/-- The compressed witness's full entropy is the objective computed on
its count law. A null count contributes zero even though the number of
strings it represents remains positive. -/
theorem stringMass_entropy (n : Nat) (law : Distro (Fin (n + 1))) :
    ExactLog.Equiv (entropySum ((binaryGrid n).cells.map (stringMass n law))) (countEntropy n law) := by
  letI : DecidableEq (Fin n → Bool) := FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)
  let source := binaryGrid n
  let target := countGrid n
  let mass := stringMass n law
  let key := count n
  let bonus := fun k => ExactLog.scaleRatio (law.pmf k) (multiplicityScore n k)
  have partition := source.fiber_partition target key (fun value _ => List.mem_finRange (key value))
  have permuted := entropySum_perm (partition.map mass)
  rw [List.map_flatMap, entropySum_flatMap] at permuted
  have each (k : Fin (n + 1)) :
      ExactLog.Equiv (entropySum ((source.fiber key k).map mass)) (ExactLog.add (entropyTerm (law.pmf k)) (bonus k)) := by
    let layer : EntropyGrid (Fin n → Bool) := ⟨source.fiber key k, source.fiber_nodup key k⟩
    have size : layer.cells.length = (multiplicity n k).num := (multiplicity_is_fiber_size n k).symm
    have positive : 0 < layer.cells.length := size.symm ▸ (multiplicity n k).num_pos
    let uniform := layer.uniform positive
    have factor (value : Fin n → Bool) (member : value ∈ layer.cells) :
        QProb.Equiv (mass value) (QProb.mul (law.pmf k) (uniform.pmf value)) := by
      have label : key value = k := of_decide_eq_true (List.mem_filter.mp member).2
      rw [layer.uniform_pmf positive value member]
      change QProb.Equiv (stringMass n law value) _
      unfold stringMass
      rw [show count n value = k from label]
      apply QProb.mul_congr (QProb.equiv_refl _)
      change (multiplicity n k).den * layer.cells.length = 1 * (multiplicity n k).num
      rw [size]
      rfl
    have normalized := uniform.pmf_grid_normalization layer (layer.uniform_support positive)
    have scaling := entropySum_scale_normalized (law.pmf k) (layer.cells.map uniform.pmf) normalized
    rw [List.map_map] at scaling
    have commonEntropy : ExactLog.Equiv (entropySum (layer.cells.map uniform.pmf)) (multiplicityScore n k) := by
      have standard := layer.uniform_entropy positive
      have same : ExactLog.Equiv (ExactLog.log (PositiveRatio.ofNat layer.cells.length positive)) (multiplicityScore n k) := by
        apply (ExactLog.log_equiv_log_iff ..).mpr
        change layer.cells.length * (multiplicity n k).den = (multiplicity n k).num * 1
        rw [size]
        rfl
      exact ExactLog.equiv_trans (by
        simpa only [Distro.entropy, entropySum, List.map_map, Function.comp_def] using standard) same
    exact ExactLog.equiv_trans (entropySum_map_congr layer.cells mass _ factor)
      (ExactLog.equiv_trans scaling (ExactLog.add_congr (ExactLog.equiv_refl _)
        (ExactLog.scaleRatio_value_congr _ commonEntropy)))
  refine ExactLog.equiv_trans permuted (ExactLog.equiv_trans (ExactLog.listSum_map_congr target.cells _ _ (fun k _ => each k)) ?_)
  exact ExactLog.listSum_map_add target.cells (fun k => entropyTerm (law.pmf k)) bonus

/-- The expected number of ones for the binomial reference has the usual
rational presentation n*a/(b+a). -/
theorem binomial_count_mean (n a b : Nat) (positive : 0 < b + a) :
    QProb.Equiv ((binomialDistro n a b positive).expectNat Fin.val) ⟨n * a, b + a, positive⟩ := by
  simpa only [mean_expectNat, binomialNatDistro, ofFin] using binomial_mean_ratio n a b positive

/-- The positive-weight binomial maximizes the weighted count objective
among all count laws with the same exact first moment. -/
theorem binomial_maximizes_count_entropy (n a b : Nat) (aPositive : 0 < a) (bPositive : 0 < b)
    (law : Distro (Fin (n + 1)))
    (mean : QProb.Equiv (law.expectNat Fin.val) ⟨n * a, b + a, by omega⟩) :
    ExactLog.LE (countEntropy n law) (countEntropy n (binomialDistro n a b (by omega))) := by
  let positive : 0 < b + a := by omega
  let reference := binomialDistro n a b positive
  let grid := countGrid n
  let support := countSupport n
  let rawWeight (k : Fin (n + 1)) : Nat := binom n k.val * a ^ k.val * b ^ (n - k.val)
  have weightPositive (k : Fin (n + 1)) : 0 < rawWeight k :=
    Nat.mul_pos (Nat.mul_pos (binom_pos_of_le n k.val (Nat.le_of_lt_succ k.isLt))
      (Nat.pow_pos aPositive)) (Nat.pow_pos bPositive)
  have probability (k : Fin (n + 1)) :
      QProb.Equiv (reference.pmf k) ⟨rawWeight k, (b+a)^n, Nat.pow_pos positive⟩ := by
    have result := binomial_pmf n a b positive k
    change (reference.pmf k).num * reference.record.den = rawWeight k * (reference.pmf k).den at result
    change (reference.pmf k).num * (b + a) ^ n = rawWeight k * (reference.pmf k).den
    exact (congrArg (fun den => (reference.pmf k).num * den) (binomialDistro_den n a b positive).symm).trans result
  have refPositive : reference.GridPositive grid :=
    fun k _ => (QProb.equiv_num_pos_iff (probability k)).mpr (weightPositive k)
  let info (k : Fin (n + 1)) : ExactLog :=
    ExactLog.log ⟨(b+a)^n, rawWeight k, Nat.pow_pos positive, weightPositive k⟩
  let constantRatio : PositiveRatio := ⟨b+a, b, positive, bPositive⟩
  let slopeRatio : PositiveRatio := ⟨b, a, bPositive, aPositive⟩
  let offset := ExactLog.log (constantRatio.pow n)
  let coefficient := ExactLog.log slopeRatio
  have scores (k : Fin (n + 1)) : ExactLog.Equiv
      (ExactLog.add (info k) (multiplicityScore n k))
      (ExactLog.add offset (ExactLog.scaleNat k.val coefficient)) := by
    have bFactors : b ^ k.val * b ^ (n - k.val) = b ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
    rw [← ExactLog.log_pow]
    unfold info multiplicityScore offset
    rw [ExactLog.log_mul, ExactLog.log_mul]
    apply (ExactLog.log_equiv_log_iff ..).mpr
    simp only [PositiveRatio.Equiv, PositiveRatio.toQProb, QProb.Equiv, PositiveRatio.pow,
      PositiveRatio.mul, multiplicity, PositiveRatio.ofNat, countBinom_eq, constantRatio, slopeRatio,
      rawWeight, Nat.mul_one]
    rw [← bFactors]
    ac_rfl
  have cross (candidate : Distro (Fin (n + 1))) :
      ExactLog.Equiv
        (ExactLog.add (candidate.crossEntropy reference grid (support candidate) (support reference) refPositive)
          (candidate.logExpectation grid (support candidate) (multiplicityScore n)))
        (ExactLog.add offset (ExactLog.scaleRatio (candidate.expectNat Fin.val) coefficient)) := by
    have represented := candidate.crossEntropy_eq_logExpectation reference grid (support candidate)
      (support reference) refPositive info (fun value member => by
        let actual : PositiveRatio := ⟨(reference.pmf value).num, (reference.pmf value).den,
          refPositive value member, (reference.pmf value).den_pos⟩
        let formula : PositiveRatio := ⟨rawWeight value, (b + a) ^ n, weightPositive value, Nat.pow_pos positive⟩
        have same : PositiveRatio.Equiv actual formula := probability value
        exact (ExactLog.log_equiv_log_iff ..).mpr (PositiveRatio.inv_congr same))
    refine ExactLog.equiv_trans (ExactLog.add_congr represented (ExactLog.equiv_refl _)) ?_
    refine ExactLog.equiv_trans (ExactLog.equiv_symm (candidate.logExpectation_add grid (support candidate) info (multiplicityScore n))) ?_
    refine ExactLog.equiv_trans (candidate.logExpectation_congr grid (support candidate) _ _
      (fun value _ => scores value)) ?_
    exact ExactLog.equiv_trans (candidate.logExpectation_add grid (support candidate) _ _)
      (ExactLog.add_congr (candidate.logExpectation_constant grid (support candidate) offset)
        (candidate.logExpectation_nat grid (support candidate) Fin.val coefficient))
  have sameMean := QProb.equiv_trans mean (QProb.equiv_symm (binomial_count_mean n a b positive))
  have scoreEqual := ExactLog.equiv_trans (cross law) (ExactLog.equiv_trans
    (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.scaleRatio_weight_congr sameMean coefficient))
    (ExactLog.equiv_symm (cross reference)))
  have gibbs := law.entropy_le_crossEntropy reference grid (support law) (support reference) refPositive
  have attained := reference.crossEntropy_self grid (support reference) refPositive
  exact (ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.equiv_trans scoreEqual
    (ExactLog.add_congr attained (ExactLog.equiv_refl _)))).mp
      (ExactLog.add_le_add gibbs (ExactLog.le_refl _))

end Thesis.Probability.Distros.ExchangeableCountEntropy
