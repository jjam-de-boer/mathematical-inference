import Thesis.Probability.Distros.SharedSeedFixedRateLogs

/-!
# Natural logarithm calibration for a dyadic rational step

The rational grid lookup compares against powers of the positive point
(1+1/D), where (D) is a power of two. The constructive logarithm
already certifies its right secant against the derived bit-logarithm
coefficient. Multiplying both sides by the positive bit-to-nat conversion
turns the comparison into a bracket around one. In particular the lookup
needs no separate approximation to the conversion factor.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal RationalLogSecant

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:70 " *ᶜ " => ConstructiveReal.mul

/-- A natural count embedded in the constructive real order. -/
def logCount (k : Nat) : ConstructiveReal := readMass (QProb.ofNat k)

theorem logCount_nonnegative (k : Nat) : zero ≤ᶜ logCount k :=
  readMass_nonnegative _

/-- Interpret the power identity in nats, keeping the count as a scalar. -/
theorem logNats_pow (a : PositiveRatio) (k : Nat) :
    Equiv (logNats (a.pow k)) (logCount k *ᶜ logNats a) := by
  unfold logNats
  rw [ExactLog.log_pow]
  exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_scaleNat k _)
    (ConstructiveReal.scaleNat_mul k _)) (equiv_refl _)) (mul_assoc _ _ _)

/-- The upper secant and its certified shortfall in nats. The shortfall
bound can keep the conversion factor below one, giving the explicit
rational allowance (2/D). -/
theorem dyadic_natural_secant (j : Nat) :
    let D := 2^j
    let pos : 0 < D := Nat.pow_pos (by decide)
    let h := logNats (point D pos)
    let err := readMass (⟨2,D,pos⟩ : QProb)
    (logCount D *ᶜ h) ≤ᶜ one ∧ one ≤ᶜ (logCount D *ᶜ h +ᶜ err) := by
  intro D pos h err
  let scale := (realValue j)*ᶜlnTwo
  have asPower : Equiv scale (logCount D *ᶜ h) := by
    change Equiv ((ExactLog.scaleNat D (ExactLog.log (point D pos))).interpret*ᶜlnTwo) _
    rw [← ExactLog.log_pow]
    exact logNats_pow _ _
  have nonneg := le_trans (readMass_nonnegative (⟨2,3,by decide⟩ : QProb)) lnTwo_certified.1
  have errorCap : (err*ᶜlnTwo) ≤ᶜ err := by
    have leOne := le_trans lnTwo_certified.2 (show readMass (⟨3,4,by decide⟩ : QProb) ≤ᶜ one from
      (ofSignedRatio_le_iff _ _).mpr (by decide +kernel))
    exact (le_congr (equiv_refl _) (mul_one err)).mp
      (mul_le_mul_nonnegative (readMass_nonnegative (⟨2,D,pos⟩ : QProb)) leOne)
  have right : LE (realValue j) limit := by
    have slope := offsetSlope_le_limit (⟨1,D,by decide,pos⟩ : PositiveRatio)
    rw [offsetSlope_unit] at slope
    exact slope
  have below := mul_le_mul_nonnegative_right nonneg right
  have above := mul_le_mul_nonnegative_right nonneg (remainder j).2
  have charged : one ≤ᶜ (scale +ᶜ (err*ᶜlnTwo)) :=
    (le_congr coefficient_mul_lnTwo (add_mul _ _ lnTwo)).mp above
  exact ⟨(le_congr asPower coefficient_mul_lnTwo).mp below,
    le_trans charged (add_le_add ((le_congr (equiv_refl _) asPower).mp (le_refl scale)) errorCap)⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
