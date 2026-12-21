import Thesis.Probability.Distros.EmpiricalUrnLimit

/-!
A feasible rational base type can be repeated to an arbitrarily large
sample size without changing its normalized KL objective. For evidence
that admits these repeated types, a fixed KL-separated bad region has
arbitrarily small conditional mass along the multiples. This gives
a specific admissible sequence, without a density premise for all
possible sample sizes.
-/

namespace Thesis.Probability.Distros.SupportedType

open FiniteProbRecord ExactLog

def replicateCounts (factor : Nat) (counts : List Nat) : List Nat := counts.map (fun k => factor * k)

theorem replicateCounts_sum (factor : Nat) (counts : List Nat) :
    (replicateCounts factor counts).sum = factor * counts.sum := by
  induction counts with
  | nil => simp only [replicateCounts, List.map_nil, List.sum_nil, Nat.mul_zero]
  | cons k rest ih =>
    simp only [replicateCounts, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [ih]

theorem replicate_support {counts weights : List Nat} (supported : SupportedType counts weights) (factor : Nat) :
    SupportedType (replicateCounts factor counts) weights := by
  induction supported with
  | empty => exact .empty
  | cons row _ ih => exact .cons (fun pos => row (Nat.pos_of_mul_pos_left pos)) ih

private theorem scaled_pairs_kl (factor n s : Nat) (factorPositive : 0 < factor)
    (nPositive : 0 < n) (sPositive : 0 < s) {counts weights : List Nat} (fits : SupportedType counts weights) :
    Equiv (finiteKLSum (normalizedPairs (factor * n) s (Nat.mul_pos factorPositive nPositive) sPositive
      (replicateCounts factor counts) weights)) (finiteKLSum (normalizedPairs n s nPositive sPositive counts weights)) := by
  induction fits with
  | empty => exact equiv_refl _
  | @cons count tickets tail rows _ _ ih =>
    refine add_congr (finiteKLTerm_congr ?_ (QProb.equiv_refl _)) ih
    change (factor * count) * n = count * (factor * n)
    ac_rfl

/-- Replication keeps the supported empirical law and its exact KL score. -/
theorem replicate_kl {counts weights : List Nat} (fits : SupportedType counts weights) (factor : Nat)
    (factorPositive : 0 < factor) (nPositive : 0 < counts.sum) (sPositive : 0 < weights.sum) :
    let scaled := replicateCounts factor counts
    let size : 0 < scaled.sum := (replicateCounts_sum factor counts).symm ▸ Nat.mul_pos factorPositive nPositive
    Equiv ((fits.replicate_support factor).empiricalKL size sPositive) (fits.empiricalKL nPositive sPositive) := by
  let scaled := replicateCounts factor counts
  let size : 0 < scaled.sum := (replicateCounts_sum factor counts).symm ▸ Nat.mul_pos factorPositive nPositive
  have formula := (fits.replicate_support factor).empiricalKL_eq_finiteKLSum size sPositive
  refine equiv_trans formula ?_
  have equal :
      normalizedPairs scaled.sum weights.sum size sPositive scaled weights =
        normalizedPairs (factor * counts.sum) weights.sum (Nat.mul_pos factorPositive nPositive) sPositive scaled weights :=
    congrArg (fun n : {k : Nat // 0 < k} => normalizedPairs n.val weights.sum n.property sPositive scaled weights)
      (Subtype.ext (replicateCounts_sum factor counts) :
        (⟨scaled.sum, size⟩ : {k : Nat // 0 < k}) = ⟨factor * counts.sum, Nat.mul_pos factorPositive nPositive⟩)
  rw [equal]
  exact equiv_trans (scaled_pairs_kl factor counts.sum weights.sum factorPositive nPositive sPositive fits)
    (equiv_symm (fits.empiricalKL_eq_finiteKLSum nPositive sPositive))

/-- Uniform-in-size form of the finite concentration bound on a
specified sequence of admissible sample sizes. A bad type is
separated from the same rational base law at every size. -/
theorem replicate_concentrates {counts weights : List Nat} (fits : SupportedType counts weights) (nPositive : 0 < counts.sum)
    (sPositive : 0 < weights.sum) (factor : Nat) (many : 0 < factor) (evidence bad : Event (List Nat))
    (admits : evidence (replicateCounts factor counts) = true)
    (base : PositiveRatio) (baseStrict : base.den < base.num)
    (tolerance : QProb) (tolerancePositive : 0 < tolerance.num)
    (large : let k := weights.length + weights.length + 1
      k * (k ^ (weights.length + weights.length) * base.den ^ k) * tolerance.den ≤ (replicateCounts factor counts).sum)
    (separated : ∀ atom ∈ (multinomialDistro (replicateCounts factor counts).sum weights sPositive).record.atoms,
      0 < atom.2 → (evidence atom.1 && bad atom.1) = true →
      ∃ support : SupportedType atom.1 weights, ∀ live : 0 < atom.1.sum,
      LE (add (log base) (fits.empiricalKL nPositive sPositive)) (support.empiricalKL live sPositive)) :
    let draw := categoricalOccupancyDistro (replicateCounts factor counts).sum weights sPositive
    ∃ support : draw.record.EventPositive evidence,
    QProb.LE ((draw.conditionOn evidence support).record.probVal bad) tolerance := by
  let scaled := replicateCounts factor counts
  let size : 0 < scaled.sum := (replicateCounts_sum factor counts).symm ▸ Nat.mul_pos many nPositive
  apply categorical_occupancy_concentrates weights scaled sPositive size (fits.replicate_support factor)
    evidence bad admits base baseStrict tolerance tolerancePositive large
  intro atom present used selected
  obtain ⟨support, gap⟩ := separated atom present used selected
  exact ⟨support, fun live => (le_congr (add_congr (equiv_refl _)
    (equiv_symm (fits.replicate_kl factor many nPositive sPositive))) (equiv_refl _)).mp (gap live)⟩

end Thesis.Probability.Distros.SupportedType
