import Thesis.Probability.Distros.IndependentConditionalBounds
import Thesis.Probability.Distros.IndependentMomentMixtures
import Thesis.Probability.Distros.RationalLinearPaths

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct

/-!
# Attainment between supported conditional bounds

Directly replacing one endpoint factor at a time by the other endpoint's
factor can pass through a product with null evidence. Instead, move each
endpoint to the common product of the coordinatewise half mixtures. Each
leg retains every positive singleton of its starting factors. Along each
one-coordinate segment the mean of a fixed conditional contrast varies
affinely. A finite search finds a segment crossing zero and computes
exact rational weights on that segment.
-/

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)
variable (evidence : Event (Assignment n Value))

private abbrev FittedFactors := {point : SupportedFactors evidence // problem.Fits point.val}

private theorem mix_mean_zero (low high : SignedRatio) (nonpos : low.num ≤ 0) (nonneg : 0 ≤ high.num)
    (positive : 0 < high.num.toNat * low.den + (-low.num).toNat * high.den) :
    SignedRatio.Equiv
      (SignedRatio.add
        (SignedRatio.mul (⟨high.num.toNat * low.den, _, positive⟩ : QProb).toSignedRatio low)
        (SignedRatio.mul (⟨(-low.num).toNat * high.den, _, positive⟩ : QProb).toSignedRatio high))
      SignedRatio.zero := by
  apply (SignedRatio.equiv_zero_iff _).mpr
  let total := high.num.toNat * low.den + (-low.num).toNat * high.den
  change ((high.num.toNat * low.den : Nat) : Int) * low.num * (total * high.den : Nat) +
    (((-low.num).toNat * high.den : Nat) : Int) * high.num * (total * low.den : Nat) = 0
  simp only [Int.natCast_mul, Int.toNat_of_nonneg nonneg, Int.toNat_of_nonneg (Int.neg_nonneg.mpr nonpos),
    Int.neg_mul]
  have same :
      high.num * (low.den : Int) * low.num * ((total : Int) * (high.den : Int)) =
        low.num * (high.den : Int) * high.num * ((total : Int) * (low.den : Int)) := by
    ac_rfl
  rw [same, Int.add_right_neg]

/-- With all other factors fixed, opposite contrast signs give a fitted,
supported mixture attaining zero. The nontrivial branch has two strictly
positive natural weights, obtained by clearing the endpoint denominators. -/
private def zeroOnSegment (left right : problem.FittedFactors evidence)
    (index : Fin n) (same : ∀ chosen, chosen ≠ index → left.val.val chosen = right.val.val chosen)
    (readout : Assignment n Value → SignedRatio)
    (nonpos : (mean left.val.val readout).num ≤ 0) (nonneg : 0 ≤ (mean right.val.val readout).num) :
    {point : problem.FittedFactors evidence // SignedRatio.Equiv (mean point.val.val readout) SignedRatio.zero} := by
  let low := mean left.val.val readout
  let high := mean right.val.val readout
  by_cases zeroLeft : low.num = 0
  · exact ⟨left, (SignedRatio.equiv_zero_iff _).mpr zeroLeft⟩
  by_cases zeroRight : high.num = 0
  · exact ⟨right, (SignedRatio.equiv_zero_iff _).mpr zeroRight⟩
  let a := high.num.toNat * low.den
  let b := (-low.num).toNat * high.den
  have highWeight : 0 < high.num.toNat := by
    apply Nat.pos_of_ne_zero
    intro vanished
    have conversion := Int.toNat_of_nonneg nonneg
    rw [vanished] at conversion
    exact zeroRight conversion.symm
  have aPositive : 0 < a := Nat.mul_pos highWeight low.den_pos
  have total : 0 < a + b := Nat.lt_of_lt_of_le aPositive (Nat.le_add_right _ _)
  let laws := mixCoordinate left.val.val right.val.val index a b total
  let point : problem.FittedFactors evidence :=
    ⟨⟨laws, problem.mixCoordinate_eventPositive _ _ index a b total aPositive evidence left.val.property⟩,
      problem.mixCoordinate_fits _ _ left.property right.property index a b total⟩
  exact ⟨point, SignedRatio.equiv_trans
    (problem.mean_mixCoordinate _ _ left.property right.property index same a b total readout)
    (mix_mean_zero low high nonpos nonneg total)⟩

private def prefixFactors (start finish : Factors Value) (steps : Nat) : Factors Value :=
  fun index => if index.val < steps then finish index else start index

private theorem prefixFactors_zero (start finish : Factors Value) :
    prefixFactors start finish 0 = start := by
  funext index
  exact if_neg (Nat.not_lt_zero _)

private theorem prefixFactors_full (start finish : Factors Value) :
    prefixFactors start finish n = finish := by
  funext index
  exact if_pos index.isLt

private theorem prefixFactors_same_other (start finish : Factors Value) (steps : Nat) (within : steps < n)
    (index : Fin n) (different : index ≠ ⟨steps, within⟩) :
    prefixFactors start finish steps index = prefixFactors start finish (steps + 1) index := by
  by_cases earlier : index.val < steps
  · exact (if_pos earlier).trans (if_pos (Nat.lt_trans earlier (Nat.lt_succ_self steps))).symm
  · have notNext : ¬ index.val < steps + 1 := fun tooEarly =>
      earlier (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ tooEarly) (fun equal => different (Fin.ext equal)))
    exact (if_neg earlier).trans (if_neg notNext).symm

private def prefixPoint (start : problem.FittedFactors evidence) (finish : Factors Value)
    (finishFits : problem.Fits finish)
    (retained : ∀ index value, letI := problem.decEq index
      (start.val.val index).EventPositive (FiniteProbRecord.singletonEvent value) →
        (finish index).EventPositive (FiniteProbRecord.singletonEvent value)) (steps : Nat) :
    problem.FittedFactors evidence := by
  let laws := prefixFactors start.val.val finish steps
  refine ⟨⟨laws, ?_⟩, ?_⟩
  · apply problem.eventPositive_of_factor_support start.val.val laws _ evidence start.val.property
    intro index value positive
    by_cases earlier : index.val < steps
    · change (prefixFactors start.val.val finish steps index).EventPositive _
      rw [prefixFactors, if_pos earlier]
      exact retained index value positive
    · change (prefixFactors start.val.val finish steps index).EventPositive _
      rw [prefixFactors, if_neg earlier]
      exact positive
  · intro index
    change (problem.localProblem index).Admissible ⟨prefixFactors start.val.val finish steps index⟩
    by_cases earlier : index.val < steps
    · rw [prefixFactors, if_pos earlier]
      exact finishFits index
    · rw [prefixFactors, if_neg earlier]
      exact start.property index

/-- Search backwards for a crossing along the finite sequence of
one-coordinate moves. Its endpoints bracket zero, without any monotonicity
assumption on the intermediate conditional values. -/
private def zeroAlongPrefix (start : problem.FittedFactors evidence) (finish : Factors Value)
    (finishFits : problem.Fits finish)
    (retained : ∀ index value, letI := problem.decEq index
      (start.val.val index).EventPositive (FiniteProbRecord.singletonEvent value) →
        (finish index).EventPositive (FiniteProbRecord.singletonEvent value))
    (readout : Assignment n Value → SignedRatio) (startSign : (mean start.val.val readout).num ≤ 0) :
    (steps : Nat) → steps ≤ n →
      0 ≤ (mean (prefixFactors start.val.val finish steps) readout).num →
      {point : problem.FittedFactors evidence // SignedRatio.Equiv (mean point.val.val readout) SignedRatio.zero}
  | 0, _, sign => by
      rw [prefixFactors_zero] at sign
      exact ⟨start, (SignedRatio.equiv_zero_iff _).mpr (Int.le_antisymm startSign sign)⟩
  | steps + 1, within, sign =>
      if beforeSign : 0 ≤ (mean (prefixFactors start.val.val finish steps) readout).num then
        zeroAlongPrefix start finish finishFits retained readout startSign steps (Nat.le_of_lt within) beforeSign
      else
        problem.zeroOnSegment evidence
          (problem.prefixPoint evidence start finish finishFits retained steps)
          (problem.prefixPoint evidence start finish finishFits retained (steps + 1))
          ⟨steps, within⟩ (prefixFactors_same_other _ _ steps within) readout
          (Int.le_of_lt (Int.lt_of_not_ge beforeSign)) sign

private theorem mean_neg_readout (laws : Factors Value) (readout : Assignment n Value → SignedRatio) :
    SignedRatio.Equiv (mean laws (fun unit => SignedRatio.neg (readout unit))) (SignedRatio.neg (mean laws readout)) :=
  (⟨record n Value laws⟩ : Distro (Assignment n Value)).rationalExpectation_neg readout

/-- Both routes keep a supported witness for every intermediate product.
Choose the leg whose endpoint signs differ, reversing the readout for
the route that starts at the upper endpoint. -/
private def zeroBetween (lower upper : problem.FittedFactors evidence)
    (readout : Assignment n Value → SignedRatio)
    (lowerSign : (mean lower.val.val readout).num ≤ 0)
    (upperSign : 0 ≤ (mean upper.val.val readout).num) :
    {point : problem.FittedFactors evidence // SignedRatio.Equiv (mean point.val.val readout) SignedRatio.zero} := by
  let finish : Factors Value := fun index =>
    (lower.val.val index).mixture (upper.val.val index) 1 1 (by decide)
  have finishFits : problem.Fits finish := fun index =>
    problem.factor_mixture_fits _ _ lower.property upper.property index 1 1 (by decide)
  by_cases finishSign : 0 ≤ (mean finish readout).num
  · exact problem.zeroAlongPrefix evidence lower finish finishFits
      (fun index value => problem.factor_mixture_positive_left _ _ index 1 1 (by decide) (by decide) value)
      readout lowerSign n (Nat.le_refl _) (by rw [prefixFactors_full]; exact finishSign)
  · let negative := fun unit => SignedRatio.neg (readout unit)
    have reversedStart : (mean upper.val.val negative).num ≤ 0 := by
      apply (RationalLinear.le_zero_iff_nonpositive _).mp
      apply (SignedRatio.le_congr (mean_neg_readout _ readout) (SignedRatio.equiv_refl _)).mpr
      exact (RationalLinear.le_zero_iff_nonpositive _).mpr (Int.neg_nonpos_of_nonneg upperSign)
    have reversedFinish : 0 ≤ (mean finish negative).num :=
      (SignedRatio.nonnegative_congr (mean_neg_readout finish readout)).mpr
        (Int.neg_nonneg.mpr (Int.le_of_lt (Int.lt_of_not_ge finishSign)))
    let reached := problem.zeroAlongPrefix evidence upper finish finishFits
      (fun index value => problem.factor_mixture_positive_right _ _ index 1 1 (by decide) (by decide) value)
      negative reversedStart n (Nat.le_refl _) (by rw [prefixFactors_full]; exact reversedFinish)
    refine ⟨reached.val, (SignedRatio.equiv_zero_iff _).mpr ?_⟩
    have zero := (SignedRatio.equiv_zero_iff _).mp
      (SignedRatio.equiv_trans (SignedRatio.equiv_symm (mean_neg_readout reached.val.val.val readout)) reached.property)
    exact Int.neg_eq_zero.mp zero

/-- Compute a supported product attaining the requested value anywhere
between the two supplied supported conditional values. -/
def pointBetween (lower upper : SupportedFactors evidence)
    (lowerFits : problem.Fits lower.val) (upperFits : problem.Fits upper.val)
    (event : Event (Assignment n Value)) (value : QProb)
    (lowerBound : QProb.LE (lower.conditionalValue event) value)
    (upperBound : QProb.LE value (upper.conditionalValue event)) :
    {point : SupportedFactors evidence // problem.Fits point.val ∧ QProb.Equiv (point.conditionalValue event) value} := by
  let readout := fun unit : Assignment n Value =>
    (⟨FiniteProbRecord.conditionalContrast evidence event value unit, 1, Nat.zero_lt_one⟩ : SignedRatio)
  have lowerSign : (mean lower.val readout).num ≤ 0 :=
    (RationalLinear.le_zero_iff_nonpositive _).mp
      (((record n Value lower.val).rationalMean_conditionalContrast_le_zero_iff evidence event value lower.property).mpr lowerBound)
  have upperSign : 0 ≤ (mean upper.val readout).num :=
    (RationalLinear.zero_le_iff_nonnegative _).mp
      (((record n Value upper.val).zero_le_rationalMean_conditionalContrast_iff evidence event value upper.property).mpr upperBound)
  let reached := problem.zeroBetween evidence ⟨lower, lowerFits⟩ ⟨upper, upperFits⟩ readout lowerSign upperSign
  let point := reached.val.val
  exact ⟨point, reached.val.property,
    ((record n Value point.val).rationalMean_conditionalContrast_zero_iff evidence event value point.property).mp reached.property⟩

end Thesis.Probability.Distros.IndependentMomentProblem
