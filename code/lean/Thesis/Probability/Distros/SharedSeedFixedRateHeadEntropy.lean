import Thesis.Probability.Distros.SharedSeedFixedRateTangent

/-!
# Entropy change at the dominant seed label

The dominant label's contribution and the reference price of the
remaining mass form a single scalar function. Its tangent is an
upper bound. A reverse tangent supplies a lower bound with quadratic
error at any positive reference weight of at least one half.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

/-- Cost of the distinguished label and the remaining mass priced
at the common cell reference. -/
def headEntropy (w : QProb) (referencePrice : ConstructiveReal) : ConstructiveReal :=
  entropyNatsCell w+ᶜ(one-ᶜreadMass w)*ᶜreferencePrice

set_option maxHeartbeats 550000 in
/-- The upper tangent used to price a clique witness. It applies even
if the candidate label vanishes. -/
theorem headEntropy_tangent_upper (w ref : QProb) (wUnit : w.num ≤ w.den)
    (refUnit : ref.num ≤ ref.den) (refLive : 0 < ref.num) (g : ConstructiveReal) :
    let ell := logNats (positiveMass ref refLive)+ᶜg
    let Δ := readMass w-ᶜreadMass ref
    headEntropy w g ≤ᶜ (headEntropy ref g-ᶜ(ell+ᶜone)*ᶜΔ) := by
  intro ell Δ
  let W := readMass w
  let B := readMass ref
  let l := logNats (positiveMass ref refLive)
  have tangent := entropyNatsCell_cross w ref wUnit refUnit refLive
  have raw := add_le_add tangent (le_refl ((one-ᶜW)*ᶜg))
  have rearrange : Equiv (neg (W*ᶜl)+ᶜ(B-ᶜW)+ᶜ(one-ᶜW)*ᶜg)
      (neg (B*ᶜl)+ᶜ(one-ᶜB)*ᶜg-ᶜ(ell+ᶜone)*ᶜΔ) :=
    polynomialIdentity 4 [W,B,l,g]
      (.neg (pv[0]*ₚpv[2])+ₚ(pv[1]-ₚpv[0])+ₚ(rc[1,1]-ₚpv[0])*ₚpv[3])
      (.neg (pv[1]*ₚpv[2])+ₚ(rc[1,1]-ₚpv[1])*ₚpv[3]-ₚ
        (pv[2]+ₚpv[3]+ₚrc[1,1])*ₚ(pv[0]-ₚpv[1])) (by decide +kernel)
  exact (le_congr (equiv_refl _) (equiv_trans rearrange (add_congr
    (add_congr (equiv_symm (entropyNatsCell_formula ref refUnit refLive)) (equiv_refl _))
    (equiv_refl _)))).mp raw

set_option maxHeartbeats 600000 in
/-- The lower tangent keeps a quadratic remainder with coefficient
two. The reverse entropy tangent and the lower bound on the reference
weight supply this coefficient directly, with no total order on reals. -/
theorem headEntropy_tangent_lower (w ref : QProb) (wUnit : w.num ≤ w.den)
    (refUnit : ref.num ≤ ref.den) (wLive : 0 < w.num) (refLive : 0 < ref.num)
    (half : qr[1,2] ≤ᶜ readMass ref) (g : ConstructiveReal) :
    let ell := logNats (positiveMass ref refLive)+ᶜg
    let Δ := readMass w-ᶜreadMass ref
    (headEntropy ref g-ᶜ(ell+ᶜone)*ᶜΔ-ᶜqr[2,1]*ᶜΔ*ᶜΔ) ≤ᶜ headEntropy w g := by
  intro ell Δ
  let W := readMass w
  let B := readMass ref
  let x := logNats (positiveMass w wLive)
  let y := logNats (positiveMass ref refLive)
  have reverse := massLogRatio_tangent ref w refUnit wUnit refLive wLive
  have increment : (B*ᶜ(x-ᶜy)) ≤ᶜ Δ := by
    refine (le_congr ?_ ?_).mp ((neg_le_neg_iff _ _).mpr reverse)
    · exact polynomialIdentity 3 [B,x,y] (.neg (pv[0]*ₚ(pv[2]-ₚpv[1])))
        (pv[0]*ₚ(pv[1]-ₚpv[2])) (by decide +kernel)
    · exact polynomialIdentity 2 [W,B] (.neg (pv[1]-ₚpv[0])) (pv[0]-ₚpv[1]) (by decide +kernel)
  have scaled := mul_le_mul_nonnegative (readMass_nonnegative w) increment
  have difference : (B*ᶜ(W*ᶜ(x-ᶜy)-ᶜΔ)) ≤ᶜ (Δ*ᶜΔ) :=
    (le_congr
      (polynomialIdentity 4 [W,B,x,y]
        (pv[0]*ₚ(pv[1]*ₚ(pv[2]-ₚpv[3]))-ₚpv[1]*ₚ(pv[0]-ₚpv[1]))
        (pv[1]*ₚ(pv[0]*ₚ(pv[2]-ₚpv[3])-ₚ(pv[0]-ₚpv[1]))) (by decide +kernel))
      (polynomialIdentity 2 [W,B]
        (pv[0]*ₚ(pv[0]-ₚpv[1])-ₚpv[1]*ₚ(pv[0]-ₚpv[1]))
        ((pv[0]-ₚpv[1])*ₚ(pv[0]-ₚpv[1])) (by decide +kernel))).mp
      (add_le_add scaled (le_refl (neg (B*ᶜΔ))))
  have double : one ≤ᶜ (qr[2,1]*ᶜB) :=
    (le_congr (polynomialIdentity 0 [] (rc[2,1]*ₚrc[1,2]) rc[1,1] (by decide +kernel))
      (equiv_refl _)).mp (mul_le_mul_nonnegative (readMass_nonnegative ⟨2,1,by decide⟩) half)
  have paid := mul_le_mul_nonnegative_right (square_nonnegative Δ) double
  have paid' : (Δ*ᶜΔ) ≤ᶜ (B*ᶜ(qr[2,1]*ᶜΔ*ᶜΔ)) :=
    (le_congr (one_mul _) (polynomialIdentity 2 [B,W]
      ((rc[2,1]*ₚpv[0])*ₚ((pv[1]-ₚpv[0])*ₚ(pv[1]-ₚpv[0])))
      (pv[0]*ₚ(rc[2,1]*ₚ(pv[1]-ₚpv[0])*ₚ(pv[1]-ₚpv[0]))) (by decide +kernel))).mp paid
  have debit := (mul_le_mul_positive_iff B (positiveMass ref refLive) (le_refl _) _ _).mp
    (le_trans difference paid')
  have lower := add_le_add debit (le_refl (neg (W*ᶜx)+ᶜ(one-ᶜW)*ᶜg-ᶜqr[2,1]*ᶜΔ*ᶜΔ))
  have rearrange := (le_congr
    (polynomialIdentity 5 [W,B,x,y,g]
      (pv[0]*ₚ(pv[2]-ₚpv[3])-ₚ(pv[0]-ₚpv[1])+ₚ
        (.neg (pv[0]*ₚpv[2])+ₚ(rc[1,1]-ₚpv[0])*ₚpv[4]-ₚrc[2,1]*ₚ(pv[0]-ₚpv[1])*ₚ(pv[0]-ₚpv[1])))
      (.neg (pv[1]*ₚpv[3])+ₚ(rc[1,1]-ₚpv[1])*ₚpv[4]-ₚ
        (pv[3]+ₚpv[4]+ₚrc[1,1])*ₚ(pv[0]-ₚpv[1])-ₚrc[2,1]*ₚ(pv[0]-ₚpv[1])*ₚ(pv[0]-ₚpv[1]))
      (by decide +kernel))
    (polynomialIdentity 4 [W,B,x,g]
      (rc[2,1]*ₚ(pv[0]-ₚpv[1])*ₚ(pv[0]-ₚpv[1])+ₚ
        (.neg (pv[0]*ₚpv[2])+ₚ(rc[1,1]-ₚpv[0])*ₚpv[3]-ₚrc[2,1]*ₚ(pv[0]-ₚpv[1])*ₚ(pv[0]-ₚpv[1])))
      (.neg (pv[0]*ₚpv[2])+ₚ(rc[1,1]-ₚpv[0])*ₚpv[3]) (by decide +kernel))).mp lower
  exact (le_congr (add_congr (add_congr
    (add_congr (equiv_symm (entropyNatsCell_formula ref refUnit refLive)) (equiv_refl _))
    (equiv_refl _)) (equiv_refl _))
    (add_congr (equiv_symm (entropyNatsCell_formula w wUnit wLive)) (equiv_refl _))).mp rearrange

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
