import Thesis.Probability.FiniteConditionalContrast
import Thesis.Probability.SignedRatioOrder

namespace Thesis.Probability.FiniteProbRecord

/-!
# Ordering supported conditionals by a linear contrast

For a fixed rational threshold, the sign of a joint readout compares
the conditional value to that threshold. Null evidence is handled
separately by the existing contrast-vanishing theorem.
-/

/-- At positive evidence, a nonpositive contrast means the actual
conditional is at most the proposed value. Normalizing by the total mass
does not change this sign, and comparing conditionals needs only the
natural cross-products of their numerators and denominators. -/
theorem rationalMean_conditionalContrast_le_zero_iff (record : FiniteProbRecord Ω)
    (evidence event : Event Ω) (value : QProb) (positive : record.EventPositive evidence) :
    SignedRatio.LE
      (record.rationalMean (fun outcome => ⟨conditionalContrast evidence event value outcome, 1, Nat.zero_lt_one⟩))
      SignedRatio.zero ↔
      QProb.LE ((record.conditionOn evidence positive).probVal event) value := by
  rw [SignedRatio.le_congr (record.rationalMean_conditionalContrast evidence event value)
    (SignedRatio.equiv_refl _)]
  change 0 ≤ 0 * (record.den : Int) + -(record.signedMass (conditionalContrast evidence event value)) * 1 ↔
    eventMass (record.atoms.filter (fun atom => evidence atom.1)) event * value.den ≤
      value.num * eventMass record.atoms evidence
  rw [Int.zero_mul, Int.zero_add, Int.mul_one, record.signedMass_conditionalContrast,
    Int.neg_sub, Int.sub_nonneg, eventMass_filter_event, Int.mul_comm (value.den : Int),
    ← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_le]

/-- At positive evidence, reversing the sign comparison gives the lower
bound test for the actual conditional. -/
theorem zero_le_rationalMean_conditionalContrast_iff (record : FiniteProbRecord Ω)
    (evidence event : Event Ω) (value : QProb) (positive : record.EventPositive evidence) :
    SignedRatio.LE SignedRatio.zero
      (record.rationalMean (fun outcome => ⟨conditionalContrast evidence event value outcome, 1, Nat.zero_lt_one⟩)) ↔
      QProb.LE value ((record.conditionOn evidence positive).probVal event) := by
  rw [SignedRatio.le_congr (SignedRatio.equiv_refl _)
    (record.rationalMean_conditionalContrast evidence event value)]
  change 0 ≤ record.signedMass (conditionalContrast evidence event value) * 1 + -(0 : Int) * record.den ↔
    value.num * eventMass record.atoms evidence ≤
      eventMass (record.atoms.filter (fun atom => evidence atom.1)) event * value.den
  rw [Int.mul_one, Int.neg_zero, Int.zero_mul, Int.add_zero, record.signedMass_conditionalContrast,
    Int.sub_nonneg, eventMass_filter_event, Int.mul_comm (value.den : Int),
    ← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_le]

end Thesis.Probability.FiniteProbRecord

namespace Thesis.Probability.QProb

/-- A probability at least as large as a positive probability is itself
positive, regardless of the two presentations. -/
theorem num_pos_of_le {left right : QProb} (bounded : QProb.LE left right)
    (positive : 0 < left.num) : 0 < right.num := by
  apply Nat.pos_of_ne_zero
  intro zero
  change left.num * right.den ≤ right.num * left.den at bounded
  rw [zero, Nat.zero_mul] at bounded
  exact (Nat.not_lt_of_ge bounded) (Nat.mul_pos positive right.den_pos)

end Thesis.Probability.QProb
