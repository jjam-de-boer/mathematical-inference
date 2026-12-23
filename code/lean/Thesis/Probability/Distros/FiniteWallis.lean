import Thesis.Probability.Distros.EmpiricalUrnDivergence
import Thesis.Probability.Distros.ProbabilityVectorCounts
import Thesis.Probability.ExactLogLinear

/-!
# Finite Wallis counting

A histogram specifies counts, with zero counts allowed. Its multiplicity
counts ordered colour words, keeping each colour as a distinct outcome.
The probability of that histogram in its own empirical urn is the
multiplicity times the probability of one such word. The self-type mode
bound therefore gives an exact enclosure for entropy in terms of log
multiplicity. No maximization rule or independent physical sampling
hypothesis is needed for this counting identity.
-/

namespace Thesis.Probability.Distros

open Combinatorics FiniteProbRecord ExactLog

/-- Count the ordered words with exactly the given histogram. Uniform
multinomial atoms supply the same counting measure as unit-weight words. -/
def histogramMultiplicity (counts : List Nat) : Nat :=
  eventMass (multinomialAtoms counts.sum (List.replicate counts.length 1)) (singletonEvent counts)

theorem histogramMultiplicity_words (counts : List Nat) (positive : 0 < counts.sum) :
    histogramMultiplicity counts = eventMass (unitWordAtoms counts.length counts.sum)
      (fun word => singletonEvent counts (colourCounts counts.length word)) := by
  unfold histogramMultiplicity
  simpa only [natIntegral_indicator] using
    unitOccupancy_integral counts.sum counts.length (fun value => if singletonEvent counts value then 1 else 0)
      (list_length_positive_of_sum counts positive)

theorem self_type_mass_eq_multiplicity (counts : List Nat) (positive : 0 < counts.sum) :
    QProb.Equiv ((multinomialDistro counts.sum counts positive).pmf counts)
      ⟨histogramMultiplicity counts * natMonomial counts counts, counts.sum ^ counts.sum, Nat.pow_pos positive⟩ := by
  have law := (reinforcedCount_zero counts.sum counts positive) (singletonEvent counts)
  refine QProb.equiv_trans (QProb.equiv_symm law) ?_
  change eventMass (reinforcedCountAtoms counts.sum counts 0) (singletonEvent counts) * _ =
    _ * (reinforcedCountDistro counts.sum counts 0 positive).record.den
  rw [reinforcedCount_den, stepRising_zero, reinforcedCountAtoms, eventMass_reweight_singleton, stepKernel_zero]
  rfl

theorem histogramMultiplicity_positive (counts : List Nat) (positive : 0 < counts.sum) :
    0 < histogramMultiplicity counts := by
  have bound := QProb.le_congr (QProb.equiv_refl _) (self_type_mass_eq_multiplicity counts positive)
    (self_type_mass_lower counts positive)
  change 1 * counts.sum ^ counts.sum ≤
    (histogramMultiplicity counts * natMonomial counts counts) * (counts.sum + 1) ^ counts.length at bound
  by_cases live : 0 < histogramMultiplicity counts
  · exact live
  · rw [Nat.eq_zero_of_not_pos live, Nat.zero_mul, Nat.zero_mul] at bound
    exact False.elim (Nat.not_le_of_lt (Nat.mul_pos (by decide) (Nat.pow_pos positive)) bound)

private def wordInverse (counts : List Nat) (n : Nat) (positive : 0 < n) : PositiveRatio :=
  ⟨n ^ counts.sum, natMonomial counts counts, Nat.pow_pos positive, (SupportedType.self counts).monomial_pos⟩

private theorem entropy_counts (counts : List Nat) (n : Nat) (positive : 0 < n) :
    Equiv (entropySum (counts.map fun count => ⟨count, n, positive⟩))
      (divideNat (log (wordInverse counts n positive)) n positive) := by
  induction counts with
  | nil =>
      change 1 ^ (1 * n) * 1 ^ 1 = 1 ^ 1 * 1 ^ (1 * n)
      simp only [Nat.one_pow, Nat.mul_one]
  | cons count rest ih =>
      by_cases used : 0 < count
      · let head : PositiveRatio := ⟨n, count, positive, used⟩
        have combine : PositiveRatio.mul (head.pow count) (wordInverse rest n positive) =
            wordInverse (count :: rest) n positive := by
          apply PositiveRatio.ext <;>
            simp only [head, wordInverse, PositiveRatio.mul, PositiveRatio.pow,
              List.sum_cons, Nat.pow_add, natMonomial]
        rw [show entropySum ((count :: rest).map fun k => ⟨k, n, positive⟩) =
            add (entropyTerm ⟨count, n, positive⟩)
              (entropySum (rest.map fun k => ⟨k, n, positive⟩)) from rfl, entropyTerm, dif_pos used]
        change Equiv (add (divideNat (scaleNat count (log head)) n positive) _) _
        refine equiv_trans (add_congr (equiv_refl _) ih) ?_
        rw [SupportedType.divideNat_eq_scaleRatio, SupportedType.divideNat_eq_scaleRatio,
          SupportedType.divideNat_eq_scaleRatio]
        refine equiv_trans (equiv_symm (scaleRatio_add_value ..)) (scaleRatio_value_congr _ ?_)
        rw [← log_pow]
        change Equiv (add (log (head.pow count)) (log (wordInverse rest n positive))) _
        rw [log_mul, combine]
        exact equiv_refl _
      · have null : count = 0 := Nat.eq_zero_of_not_pos used
        subst count
        have same : wordInverse (0 :: rest) n positive = wordInverse rest n positive := by
          apply PositiveRatio.ext <;>
            simp only [wordInverse, List.sum_cons, Nat.zero_add, natMonomial, Nat.pow_zero, Nat.one_mul]
        simpa only [entropySum, List.map_cons, listSum, entropyTerm_zero_num ⟨0, n, positive⟩ rfl, zero_add, same] using ih

/-- The gap between empirical entropy and per-draw log word count is
bounded by the log number of available histogram slots per draw.
This statement keeps the actual ordered-word multiplicity and includes
colours that did not occur. -/
theorem finite_wallis (counts : List Nat) (positive : 0 < counts.sum) :
    let n := counts.sum
    let empirical := ProbabilityVector.ofCounts counts n positive rfl
    let words := PositiveRatio.ofNat (histogramMultiplicity counts) (histogramMultiplicity_positive counts positive)
    let gap := sub empirical.entropy (divideNat (log words) n positive)
    LE zero gap ∧ LE gap (divideNat (scaleNat counts.length (log (PositiveRatio.ofNat (n + 1) (Nat.succ_pos n)))) n positive) := by
  let n := counts.sum
  let words := PositiveRatio.ofNat (histogramMultiplicity counts) (histogramMultiplicity_positive counts positive)
  let draws := multinomialDistro n counts positive
  let self : PositiveRatio :=
    ⟨histogramMultiplicity counts * natMonomial counts counts, n ^ n,
      Nat.mul_pos (histogramMultiplicity_positive counts positive) (SupportedType.self counts).monomial_pos,
      Nat.pow_pos positive⟩
  let slots := PositiveRatio.ofNat (n + 1) (Nat.succ_pos n)
  have factor : PositiveRatio.Equiv (PositiveRatio.mul words self.inv) (wordInverse counts n positive) := by
    simp only [PositiveRatio.Equiv, PositiveRatio.mul, PositiveRatio.inv, PositiveRatio.ofNat,
      wordInverse, words, self, n, PositiveRatio.toQProb, QProb.Equiv, Nat.one_mul]
    ac_rfl
  have split : Equiv (ProbabilityVector.ofCounts counts n positive rfl).entropy
      (add (divideNat (log words) n positive) (divideNat (log self.inv) n positive)) := by
    refine equiv_trans (entropy_counts counts n positive) ?_
    have sum : Equiv (log (wordInverse counts n positive)) (add (log words) (log self.inv)) := by
      rw [log_mul]
      exact (log_equiv_log_iff _ _).mpr (PositiveRatio.equiv_symm factor)
    rw [SupportedType.divideNat_eq_scaleRatio, SupportedType.divideNat_eq_scaleRatio,
      SupportedType.divideNat_eq_scaleRatio]
    exact equiv_trans (scaleRatio_value_congr _ sum) (scaleRatio_add_value _ _ _)
  have gap := sub_eq_of_add split
  have mass : QProb.Equiv (draws.pmf counts) self.toQProb := self_type_mass_eq_multiplicity counts positive
  have upper := QProb.le_congr mass (QProb.equiv_refl _) (draws.record.probVal_bounds (singletonEvent counts)).2
  have lower := QProb.le_congr (QProb.equiv_refl _) mass (self_type_mass_lower counts positive)
  have lo : PositiveRatio.LE PositiveRatio.one self.inv := by
    change 1 * self.num ≤ self.den * 1
    change self.num * 1 ≤ 1 * self.den at upper
    simpa only [Nat.mul_one, Nat.one_mul] using upper
  have hi : PositiveRatio.LE self.inv (slots.pow counts.length) := by
    change self.den * 1 ^ counts.length ≤ (n + 1) ^ counts.length * self.num
    change 1 * self.den ≤ self.num * (n + 1) ^ counts.length at lower
    simpa only [Nat.one_pow, Nat.mul_one, Nat.one_mul, Nat.mul_comm] using lower
  have zeroEq : Equiv (divideNat (log PositiveRatio.one) n positive) zero := by
    change PositiveRatio.Equiv (PositiveRatio.one.pow 1) (PositiveRatio.one.pow (1 * n))
    rw [PositiveRatio.one_pow, PositiveRatio.one_pow]
    exact PositiveRatio.equiv_refl _
  have lowLog := (divideNat_le_divideNat_iff n positive _ _).mpr ((log_le_log_iff _ _).mpr lo)
  have highLog := (divideNat_le_divideNat_iff n positive _ _).mpr ((log_le_log_iff _ _).mpr hi)
  rw [log_pow] at highLog
  exact ⟨(le_congr zeroEq (equiv_symm gap)).mp lowLog,
    (le_congr (equiv_symm gap) (equiv_refl _)).mp highLog⟩

end Thesis.Probability.Distros
