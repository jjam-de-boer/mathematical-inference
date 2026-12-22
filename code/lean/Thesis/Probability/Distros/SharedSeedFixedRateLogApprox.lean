import Thesis.Probability.Distros.SharedSeedFixedRateLogSearch
import Thesis.Probability.Distros.SharedSeedFixedRateLogStep

/-!
# Certified natural-logarithm approximation

Let (J) be the largest exponent found by the binary walk, and let (D)
be its dyadic step denominator. The walk returns a bracket for the log
argument between consecutive powers of (1+1/D). The secant certificate
turns the upper end into ((J+1)/D). At the lower end the total
shortfall from replacing the natural log of the step by (1/D) is at
most (2J/D^2). The stopping bound (J le D a) for argument numerator
(a) therefore gives an error at most ((2a+1)/D) on either side.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal RationalLogSecant

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:70 " *ᶜ " => ConstructiveReal.mul

private theorem count_le {a b : Nat} (ordered : a ≤ b) : logCount a ≤ᶜ logCount b :=
  readMass_le (show QProb.LE (QProb.ofNat a) (QProb.ofNat b) by
    simpa only [QProb.LE,QProb.ofNat,Nat.mul_one] using ordered)

private theorem count_mul (a b : Nat) : Equiv (logCount (a*b)) (logCount a*ᶜlogCount b) := by
  refine equiv_trans (readMass_equiv ?_) (readMass_mul (QProb.ofNat a) (QProb.ofNat b))
  simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.mul_one]

private theorem count_add (a b : Nat) : Equiv (logCount (a+b)) (logCount a+ᶜlogCount b) := by
  refine equiv_trans (readMass_equiv ?_) (readMass_add (QProb.ofNat a) (QProb.ofNat b))
  simp only [QProb.Equiv,QProb.add,QProb.ofNat,Nat.mul_one]

private theorem count_cancel (D u : Nat) (dp : 0 < D) :
    Equiv (logCount D*ᶜreadMass ⟨u,D,dp⟩) (logCount u) := by
  refine equiv_trans (equiv_symm (readMass_mul (QProb.ofNat D) ⟨u,D,dp⟩)) (readMass_equiv ?_)
  simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.one_mul,Nat.mul_one,Nat.mul_comm]

private theorem count_scale (D a : Nat) (dp : 0 < D) :
    Equiv (logCount (D*a)*ᶜreadMass ⟨2,D,dp⟩) (logCount (2*a)) := by
  exact equiv_trans (mul_congr (equiv_trans (by rw [Nat.mul_comm D a]; exact equiv_refl _)
    (count_mul a D)) (equiv_refl _))
    (equiv_trans (mul_assoc _ _ _)
      (equiv_trans (mul_congr (equiv_refl _) (count_cancel D 2 dp))
        (equiv_trans (equiv_symm (count_mul a 2)) (by rw [Nat.mul_comm a 2]; exact equiv_refl _))))

set_option maxHeartbeats 850000 in
/-- The runnable search, with a dyadic denominator picked by the caller,
is within its certified rational radius in natural units. -/
theorem logSearch_error (j : Nat) (x : PositiveRatio) (aboveOne : x.den ≤ x.num) :
    let D := 2^j
    let pos : 0 < D := Nat.pow_pos (by decide)
    let w := (logSearch D x.num x.den).value
    Within ⟨2*x.num+1,D,pos⟩ (readMass ⟨w,D,pos⟩) (logNats x) := by
  intro D pos w
  let L := logNats x
  let B := logCount D
  let W := logCount w
  let h := logNats (point D pos)
  let rad := readMass (⟨2*x.num+1,D,pos⟩ : QProb)
  let g := readMass (⟨w,D,pos⟩ : QProb)
  let e := readMass (⟨2,D,pos⟩ : QProb)
  obtain ⟨iterations,lower,upper⟩ := logSearch_bracket D x.num x.den pos x.den_pos aboveOne
  have monotoneLow : logNats ((point D pos).pow w) ≤ᶜ L := logNats_mono (by
    change (D+1)^w*x.den ≤ x.num*D^w
    rw [Nat.mul_comm ((D+1)^w)]
    exact lower)
  have monotoneHigh : L ≤ᶜ logNats ((point D pos).pow (w+1)) :=
    logNats_mono (by
      change x.num*D^(w+1) ≤ (D+1)^(w+1)*x.den
      rw [Nat.mul_comm ((D+1)^(w+1))]
      exact Nat.le_of_lt upper)
  have low := (le_congr (logNats_pow _ _) (equiv_refl L)).mp monotoneLow
  have high := (le_congr (equiv_refl L) (logNats_pow _ _)).mp monotoneHigh
  have ⟨slopeUpper,slopeLower⟩ := dyadic_natural_secant j
  have upperScaled : (B*ᶜL) ≤ᶜ logCount (w+1) := by
    refine le_trans (mul_le_mul_nonnegative (logCount_nonnegative D) high) ?_
    have scale := mul_le_mul_nonnegative (logCount_nonnegative (w+1)) slopeUpper
    exact (le_congr
      (polynomialIdentity 3 [B,logCount (w+1),h] (pv[1]*ₚ(pv[0]*ₚpv[2]))
        (pv[0]*ₚ(pv[1]*ₚpv[2])) (by decide +kernel)) (mul_one _)).mp scale
  have lowerScaled : W ≤ᶜ (B*ᶜL +ᶜ W*ᶜe) := by
    have scale := mul_le_mul_nonnegative (logCount_nonnegative w) slopeLower
    have split := (le_congr (mul_one W)
      (polynomialIdentity 4 [B,W,h,e] (pv[1]*ₚ(pv[0]*ₚpv[2]+ₚpv[3]))
        (pv[0]*ₚ(pv[1]*ₚpv[2])+ₚpv[1]*ₚpv[3]) (by decide +kernel))).mp scale
    exact le_trans split (add_le_add (mul_le_mul_nonnegative (logCount_nonnegative D) low) (le_refl _))
  have payLower : (W*ᶜe) ≤ᶜ logCount (2*x.num+1) :=
    le_trans ((le_congr (equiv_refl _) (count_scale D x.num pos)).mp
      (mul_le_mul_nonnegative_right (readMass_nonnegative (⟨2,D,pos⟩ : QProb)) (count_le iterations)))
      (count_le (Nat.le_succ _))
  have upperWithRoom : (B*ᶜL) ≤ᶜ (W+ᶜlogCount (2*x.num+1)) := by
    refine le_trans upperScaled ((le_congr (equiv_refl _) (count_add _ _)).mp ?_)
    exact count_le (Nat.add_le_add_left (by omega : 1 ≤ 2*x.num+1) _)
  have compare := mul_le_mul_positive_iff B (PositiveRatio.ofNat D pos) (le_refl _)
  have cancelRounded := count_cancel D w pos
  have cancelError := count_cancel D (2*x.num+1) pos
  change (g ≤ᶜ (L+ᶜrad)) ∧ L ≤ᶜ (g+ᶜrad)
  constructor
  · apply (compare _ _).mp
    exact (le_congr (equiv_symm cancelRounded)
      (equiv_symm (equiv_trans (mul_add _ _ _) (add_congr (equiv_refl _) cancelError)))).mp
      (le_trans lowerScaled (add_le_add (le_refl _) payLower))
  · apply (compare _ _).mp
    exact (le_congr (equiv_refl _)
      (equiv_symm (equiv_trans (mul_add _ _ _) (add_congr cancelRounded cancelError)))).mp upperWithRoom

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
