import Thesis.Probability.Distros.SharedSeedFixedRateGapScale

/-!
# The common margin on both sides of the comparison

At the midpoint the unscaled clique spacing contributes at least
eight oracle tolerances. The larger converse remainder uses at most
four before multiplication by the natural-log gap. Since that gap is
at least six, a large margin remains for both oracle and rounding error.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

variable {n : Nat} (graph : Graph (Fin n))

set_option maxHeartbeats 550000 in
private theorem half_spacing_eight (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) :
    let c := readMass (cellMass graph)
    let s0 := readMass (referenceOdds graph)
    let gap := readMass (factorSpacing k many)
    (qr[8,1]*ᶜreadMass (fixedTolerance graph (by omega))) ≤ᶜ
      (qr[1,2]*ᶜc*ᶜs0*ᶜs0*ᶜgap) := by
  intro c s0 gap
  let cap := cellMass graph
  let mid : QProb := ⟨1,2,by decide⟩
  let half := QProb.mul mid cap
  let g : QProb := ⟨1,2*n*n,Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩
  let tiny := fixedTolerance graph (by omega)
  let min := QProb.mul (QProb.mul (QProb.mul (QProb.mul mid cap) half) half) g
  let max := QProb.mul (QProb.mul (QProb.mul (QProb.mul mid cap) (referenceOdds graph))
    (referenceOdds graph)) (factorSpacing k many)
  have lower : QProb.LE min max := QProb.mul_le_mul (QProb.mul_le_mul
    (QProb.mul_le_mul (QProb.le_refl _) (referenceOdds_half_cell graph)) (referenceOdds_half_cell graph))
    (factorSpacing_floor k many kn)
  have units : QProb.Equiv (QProb.scale 8 tiny) min := by
    change 8*((((2*(3*codeSize graph))*(2*(3*codeSize graph)))*(2*(3*codeSize graph)))*(2*n*n)) =
      (2*2*2)*(16*n*n*((3*codeSize graph)^3))
    rw [show 16*n*n = 2*2*2*2*n*n by rfl]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    ac_rfl
  have asReal := readMass_le (QProb.le_congr (QProb.equiv_symm units) (QProb.equiv_refl _) lower)
  have target : Equiv (readMass max) (qr[1,2]*ᶜc*ᶜs0*ᶜs0*ᶜgap) := by
    let a := QProb.mul mid cap
    let b := QProb.mul a (referenceOdds graph)
    let d := QProb.mul b (referenceOdds graph)
    exact equiv_trans (readMass_mul d (factorSpacing k many))
      (mul_congr (equiv_trans (readMass_mul b (referenceOdds graph))
        (mul_congr (equiv_trans (readMass_mul a (referenceOdds graph))
          (mul_congr (readMass_mul mid cap) (equiv_refl _))) (equiv_refl _))) (equiv_refl _))
  exact (le_congr (readMass_scale 8 tiny) target).mp asReal

set_option maxHeartbeats 550000 in
private theorem quartic_four (positive : 0 < n) :
    let c := readMass (cellMass graph)
    (qr[12,1]*ᶜ(c*ᶜc*ᶜc*ᶜc)) ≤ᶜ (qr[4,1]*ᶜreadMass (fixedTolerance graph positive)) := by
  intro c
  let cap := cellMass graph
  let d := cap.den
  let c2 := QProb.mul cap cap
  let c3 := QProb.mul c2 cap
  let c4 := QProb.mul c3 cap
  let tiny := fixedTolerance graph positive
  have exactBound := (cellMass_bounds graph).2 positive
  have lower : 768*n*n ≤ d := by
    change 2*(384*n*n) ≤ 1*d at exactBound
    simpa only [Nat.one_mul,←Nat.mul_assoc] using exactBound
  have order : QProb.LE (QProb.scale 12 c4) (QProb.scale 4 tiny) := by
    change 192*(16*n*n*(d^3)) ≤ 4*((d*d*d)*d)
    have span := Nat.mul_le_mul_right (d*d*d) (Nat.mul_le_mul_left 4 lower)
    rw [show 192*(16*n*n*(d^3)) = (4*(768*n*n))*(d*d*d) by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,←Nat.mul_assoc]]
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using span
  have left := equiv_trans (readMass_scale 12 c4) (mul_congr (equiv_refl _)
    (equiv_trans (readMass_mul c3 cap) (mul_congr (equiv_trans (readMass_mul c2 cap)
      (mul_congr (readMass_mul cap cap) (equiv_refl _))) (equiv_refl _))))
  exact (le_congr left (readMass_scale 4 tiny)).mp (readMass_le order)

set_option maxHeartbeats 650000 in
/-- The conservative margin is at least twenty-four tolerances. Both the
clique witness and the converse use the same midpoint and radius. -/
theorem midpoint_margin (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) :
    let c := readMass (cellMass graph)
    let s0 := readMass (referenceOdds graph)
    let gap := readMass (factorSpacing k many)
    let err := readMass (fixedTolerance graph (by omega))
    (qr[24,1]*ᶜerr) ≤ᶜ (logGap graph*ᶜ
      (qr[1,2]*ᶜc*ᶜs0*ᶜs0*ᶜgap-ᶜqr[12,1]*ᶜ(c*ᶜc*ᶜc*ᶜc))) := by
  intro c s0 gap err
  let ell := logGap graph
  let X := qr[1,2]*ᶜc*ᶜs0*ᶜs0*ᶜgap
  let E := qr[12,1]*ᶜ(c*ᶜc*ᶜc*ᶜc)
  have ordered := add_le_add (half_spacing_eight graph k many kn)
    ((neg_le_neg_iff _ _).mpr (quartic_four graph (by omega)))
  have diff : (qr[4,1]*ᶜerr) ≤ᶜ (X-ᶜE) := (le_congr
    (polynomialIdentity 1 [err] (rc[8,1]*ₚpv[0]-ₚrc[4,1]*ₚpv[0])
      (rc[4,1]*ₚpv[0]) (by decide +kernel)) (equiv_refl _)).mp ordered
  have e0 := readMass_nonnegative (fixedTolerance graph (by omega : 0 < n))
  have four0 : zero ≤ᶜ (qr[4,1]*ᶜerr) := mul_nonnegative (readMass_nonnegative ⟨4,1,by decide⟩) e0
  have margin := mul_le_mul (logGap_ge_six graph (by omega)) diff
    (readMass_nonnegative ⟨6,1,by decide⟩) (le_trans four0 diff)
  exact (le_congr (polynomialIdentity 1 [err]
    (rc[6,1]*ₚ(rc[4,1]*ₚpv[0])) (rc[24,1]*ₚpv[0]) (by decide +kernel)) (equiv_refl _)).mp margin

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
