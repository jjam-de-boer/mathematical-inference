import Thesis.Probability.Distros.SharedSeedFixedRateAllowance
import Thesis.Probability.ConstructiveRealNaturalLog

/-!
# Logarithmic constants for the entropy and gap comparison

Two short dyadic secant certificates enclose the bit-to-nat conversion.
The analytic estimates use the proved conversion factor, with no decimal
approximation to a logarithm. The rounded numerical oracle comparison will
use a separate certified enclosure of its own.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide⟩)

private theorem convert_order {a b c d : ConstructiveReal} (bound : a ≤ᶜ b)
    (left : Equiv a c) (right : Equiv b d) : c ≤ᶜ d :=
  (le_congr left right).mp bound


private theorem bit_coefficient_lower : qr[4,3] ≤ᶜ RationalLogSecant.limit := by
  let step : PositiveRatio := ⟨1,8,by decide,by decide⟩
  have above := RationalLogSecant.offsetSlope_le_limit step
  rw [RationalLogSecant.offsetSlope_unit] at above
  have compared : ExactLog.LE (ExactLog.ofSignedRatio ⟨4,3,by decide⟩)
      (RationalLogSecant.slope 8 (by decide)) := by decide +kernel
  exact le_trans ((le_congr (ExactLog.interpret_ofSignedRatio _) (equiv_refl _)).mp
    (ExactLog.interpret_mono compared)) above

private theorem bit_coefficient_upper : RationalLogSecant.limit ≤ᶜ qr[3,2] := by
  have near := (RationalLogSecant.remainder 5).2
  have compared : ExactLog.LE (RationalLogSecant.dyadic 5)
      (ExactLog.ofSignedRatio ⟨23,16,by decide⟩) := by decide +kernel
  have step := (le_congr (equiv_refl _) (ExactLog.interpret_ofSignedRatio _)).mp (ExactLog.interpret_mono compared)
  have both := le_trans near (add_le_add step (le_refl (ofSignedRatio
    (RationalGeometricSeries.envelope 2 5).toSignedRatio)))
  exact convert_order both
      (equiv_refl _)
      (polynomialIdentity 0 []
        (rc[23,16] +ₚ rc[2,32])
        rc[3,2]
        (by decide +kernel))

/-- Certified natural value of a bit, bounded by two rational constants.
These margins suffice both for the entropy absorption and for the
inverse-polynomial oracle gap. -/
theorem lnTwo_certified : (qr[2,3] ≤ᶜ lnTwo) ∧ (lnTwo ≤ᶜ qr[3,4]) := by
  have nonneg : zero ≤ᶜ lnTwo := le_trans (readMass_nonnegative
    RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
  constructor
  · have limit : one ≤ᶜ (qr[3,2]*ᶜlnTwo) := (le_congr coefficient_mul_lnTwo (equiv_refl _)).mp
      (mul_le_mul_nonnegative_right nonneg bit_coefficient_upper)
    apply (mul_le_mul_positive_iff qr[3,2] ⟨3,2,by decide,by decide⟩ (le_refl _) qr[2,3] lnTwo).mp
    exact convert_order limit
        (polynomialIdentity 0 []
          rc[1,1]
          (rc[3,2] *ₚ rc[2,3])
          (by decide +kernel))
        (equiv_refl _)
  · have limit : (qr[4,3]*ᶜlnTwo) ≤ᶜ one := (le_congr (equiv_refl _) coefficient_mul_lnTwo).mp
      (mul_le_mul_nonnegative_right nonneg bit_coefficient_lower)
    apply (mul_le_mul_positive_iff qr[4,3] ⟨4,3,by decide,by decide⟩ (le_refl _) lnTwo qr[3,4]).mp
    exact convert_order limit
        (equiv_refl _)
        (polynomialIdentity 0 []
          rc[1,1]
          (rc[4,3] *ₚ rc[3,4])
          (by decide +kernel))

/-- A natural logarithm in terms of its exact finite rational argument.
All sampled probabilities remain rational. -/
def logNats (x : PositiveRatio) : ConstructiveReal := mul (ExactLog.log x).interpret lnTwo

theorem logNats_mono {a b : PositiveRatio} (ordered : PositiveRatio.LE a b) :
    logNats a ≤ᶜ logNats b := by
  have nonneg : zero ≤ᶜ lnTwo := le_trans (readMass_nonnegative
    RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
  exact mul_le_mul_nonnegative_right nonneg (ExactLog.interpret_mono ((ExactLog.log_le_log_iff _ _).mpr ordered))

theorem logSix_le_two : logNats (PositiveRatio.ofNat 6 (by decide)) ≤ᶜ qr[2,1] := by
  let six := (ExactLog.log (PositiveRatio.ofNat 6 (by decide))).interpret
  have logUpper : six ≤ᶜ qr[8,3] := (le_congr (equiv_refl _) (ExactLog.interpret_ofSignedRatio _)).mp
    (ExactLog.interpret_mono (by decide +kernel : ExactLog.LE (ExactLog.log (PositiveRatio.ofNat 6 (by decide)))
      (ExactLog.ofSignedRatio ⟨8,3,by decide⟩)))
  have nonneg : zero ≤ᶜ six := (le_congr (ExactLog.interpret_ofSignedRatio _) (equiv_refl _)).mp
    (ExactLog.interpret_mono (by decide +kernel : ExactLog.LE (ExactLog.ofSignedRatio ⟨0,1,by decide⟩)
      (ExactLog.log (PositiveRatio.ofNat 6 (by decide)))))
  have bounded := mul_le_mul logUpper lnTwo_certified.2 nonneg (readMass_nonnegative ⟨3,4,by decide⟩)
  change (six*ᶜlnTwo) ≤ᶜ qr[2,1]
  exact convert_order bounded
      (equiv_refl _)
      (polynomialIdentity 0 []
        (rc[8,3] *ₚ rc[3,4])
        rc[2,1]
        (by decide +kernel))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
