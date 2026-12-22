import Thesis.Probability.Distros.SharedSeedFixedRateTransfer

/-!
# Consequences of the fixed-rate radius

The leading outside mass retains the bounded edge objective, but for
estimates of squares it can be bounded by a cubic plus the parity
deficit allowance. The label weight then bounds the deficit itself.
These two consequences imply that every outside cell still has at
least half its uniform mass available for the residual seed labels.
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

local macro "ratio_order" : tactic =>
  `(tactic| apply (ofSignedRatio_le_iff _ _).mpr <;> decide +kernel)

set_option maxHeartbeats 600000 in
private theorem cubic_allowance (c s F T L : ConstructiveReal)
    (c0 : zero ≤ᶜ c) (small : c ≤ᶜ qr[1,1000])
    (s0 : zero ≤ᶜ s) (sCap : s ≤ᶜ c)
    (Fhalf : F ≤ᶜ qr[1,2])
    (outside : T ≤ᶜ (c*ᶜs*ᶜs*ᶜF+ᶜqr[11,1]*ᶜc*ᶜc*ᶜc*ᶜc+ᶜc*ᶜL)) :
    T ≤ᶜ (c*ᶜc*ᶜc+ᶜc*ᶜL) := by
  let c3 := c*ᶜc*ᶜc
  have c30 := mul_nonnegative (mul_nonnegative c0 c0) c0
  have cs0 := mul_nonnegative (mul_nonnegative c0 s0) s0
  have first := mul_le_mul_nonnegative cs0 Fhalf
  have second := mul_le_mul_nonnegative_right (show zero ≤ᶜ qr[1,2] by ratio_order)
    (mul_le_mul (mul_le_mul_nonnegative c0 sCap) sCap (mul_nonnegative c0 s0) c0)
  have lead := le_trans first second
  have eleven : (qr[11,1]*ᶜc) ≤ᶜ qr[1,2] := le_trans
    (mul_le_mul_nonnegative (show zero ≤ᶜ qr[11,1] by ratio_order) small) (by
      apply (le_congr (polynomialIdentity 0 [] (rc[11,1]*ₚrc[1,1000])
        rc[11,1000] (by decide +kernel)) (equiv_refl _)).mpr
      ratio_order)
  have tail := mul_le_mul_nonnegative c30 eleven
  let budget := c*ᶜL
  have added := add_le_add (add_le_add lead tail) (le_refl budget)
  refine le_trans outside ((le_congr ?_ ?_).mp added)
  · exact polynomialIdentity 4 [c,s,F,L]
      (pv[0]*ₚpv[1]*ₚpv[1]*ₚpv[2] +ₚ
        ((pv[0]*ₚpv[0]*ₚpv[0])*ₚ(rc[11,1]*ₚpv[0])) +ₚ pv[0]*ₚpv[3])
      (pv[0]*ₚpv[1]*ₚpv[1]*ₚpv[2] +ₚ rc[11,1]*ₚpv[0]*ₚpv[0]*ₚpv[0]*ₚpv[0]+ₚpv[0]*ₚpv[3])
      (by decide +kernel)
  · exact polynomialIdentity 2 [c,L]
      (pv[0]*ₚpv[0]*ₚpv[0]*ₚrc[1,2]+ₚpv[0]*ₚpv[0]*ₚpv[0]*ₚrc[1,2]+ₚpv[0]*ₚpv[1])
      (pv[0]*ₚpv[0]*ₚpv[0]+ₚpv[0]*ₚpv[1]) (by decide +kernel)

set_option maxHeartbeats 650000 in
private theorem deficit_weight_bound (c T L R w A0 : ConstructiveReal)
    (R0 : zero ≤ᶜ R)
    (anchor : Equiv (qr[2,1]*ᶜA0) (qr[2,3]-ᶜc))
    (large : (qr[2,3]-ᶜqr[4,1]*ᶜc) ≤ᶜ w)
    (weight : Equiv w (qr[1,3]+ᶜA0+ᶜT-ᶜL-ᶜR)) :
    L ≤ᶜ (T+ᶜqr[7,2]*ᶜc) := by
  have anchorHalf : Equiv A0 (qr[1,3]-ᶜqr[1,2]*ᶜc) := equiv_trans
    (polynomialIdentity 1 [A0] pv[0] (rc[1,2]*ₚ(rc[2,1]*ₚpv[0])) (by decide +kernel))
    (equiv_trans (mul_congr (equiv_refl qr[1,2]) anchor)
      (polynomialIdentity 1 [c] (rc[1,2]*ₚ(rc[2,3]-ₚpv[0]))
        (rc[1,3]-ₚrc[1,2]*ₚpv[0]) (by decide +kernel)))
  have shift : (qr[2,3]-ᶜqr[4,1]*ᶜc) ≤ᶜ
      (qr[1,3]+ᶜ(qr[1,3]-ᶜqr[1,2]*ᶜc)+ᶜT-ᶜL-ᶜR) :=
    (le_congr (equiv_refl _) (equiv_trans weight
      (add_congr (add_congr (add_congr (add_congr (equiv_refl qr[1,3]) anchorHalf)
        (equiv_refl T)) (equiv_refl (neg L))) (equiv_refl (neg R))))).mp large
  let padding := L+ᶜR-ᶜqr[2,3]+ᶜqr[4,1]*ᶜc
  have lifted := (le_congr
    (polynomialIdentity 3 [c,L,R]
      (rc[2,3]-ₚrc[4,1]*ₚpv[0]+ₚ(pv[1]+ₚpv[2]-ₚrc[2,3]+ₚrc[4,1]*ₚpv[0]))
      (pv[1]+ₚpv[2]) (by decide +kernel))
    (polynomialIdentity 4 [c,L,R,T]
      (rc[1,3]+ₚ(rc[1,3]-ₚrc[1,2]*ₚpv[0])+ₚpv[3]-ₚpv[1]-ₚpv[2]+ₚ
        (pv[1]+ₚpv[2]-ₚrc[2,3]+ₚrc[4,1]*ₚpv[0]))
      (pv[3]+ₚrc[7,2]*ₚpv[0]) (by decide +kernel))).mp (add_le_add shift (le_refl padding))
  exact le_trans ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl L) R0)) lifted

private theorem cube_small (c : ConstructiveReal) (c0 : zero ≤ᶜ c) (small : c ≤ᶜ qr[1,1000]) :
    (c*ᶜc*ᶜc) ≤ᶜ (qr[1,1000]*ᶜc) := by
  have cs := mul_le_mul small small c0 (le_trans c0 small)
  have box : (c*ᶜc) ≤ᶜ qr[1,1000] := by
    exact le_trans cs ((le_congr (polynomialIdentity 0 [] (rc[1,1000]*ₚrc[1,1000])
      rc[1,1000000] (by decide +kernel)) (equiv_refl _)).mpr (by ratio_order))
  exact mul_le_mul_nonnegative_right c0 box

private theorem deficit_small (c T L : ConstructiveReal) (c0 : zero ≤ᶜ c)
    (Llarge : L ≤ᶜ qr[1,3]) (cubeSmall : (c*ᶜc*ᶜc) ≤ᶜ (qr[1,1000]*ᶜc))
    (allowance : L ≤ᶜ (T+ᶜqr[7,2]*ᶜc)) (cube : T ≤ᶜ (c*ᶜc*ᶜc+ᶜc*ᶜL)) :
    L ≤ᶜ (qr[4,1]*ᶜc) := by
  have refund := add_le_add cubeSmall (mul_le_mul_nonnegative c0 Llarge)
  have repay := add_le_add (le_trans cube refund) (le_refl (qr[7,2]*ᶜc))
  refine le_trans (le_trans allowance repay) ?_
  have numeric : qr[11503,3000] ≤ᶜ qr[4,1] := by ratio_order
  exact (le_congr (polynomialIdentity 1 [c] (rc[11503,3000]*ₚpv[0])
    (rc[1,1000]*ₚpv[0]+ₚpv[0]*ₚrc[1,3]+ₚrc[7,2]*ₚpv[0]) (by decide +kernel))
    (equiv_refl _)).mp (mul_le_mul_nonnegative_right c0 numeric)

private theorem outside_half (c T L : ConstructiveReal) (c0 : zero ≤ᶜ c)
    (small : c ≤ᶜ qr[1,1000]) (cubeSmall : (c*ᶜc*ᶜc) ≤ᶜ (qr[1,1000]*ᶜc))
    (Lsmall : L ≤ᶜ (qr[4,1]*ᶜc)) (cube : T ≤ᶜ (c*ᶜc*ᶜc+ᶜc*ᶜL)) :
    T ≤ᶜ (qr[1,2]*ᶜc) := by
  refine le_trans cube ?_
  have t := add_le_add cubeSmall (mul_le_mul_nonnegative c0 Lsmall)
  have tight := add_le_add (le_refl (qr[1,1000]*ᶜc))
    (mul_le_mul_nonnegative (mul_nonnegative (show zero ≤ᶜ qr[4,1] by ratio_order) c0) small)
  exact le_trans t (le_trans ((le_congr
    (polynomialIdentity 1 [c] (rc[1,1000]*ₚpv[0]+ₚ(rc[4,1]*ₚpv[0])*ₚpv[0])
      (rc[1,1000]*ₚpv[0]+ₚpv[0]*ₚ(rc[4,1]*ₚpv[0])) (by decide +kernel))
    (polynomialIdentity 1 [c] (rc[1,1000]*ₚpv[0]+ₚ(rc[4,1]*ₚpv[0])*ₚrc[1,1000])
      (rc[1,200]*ₚpv[0]) (by decide +kernel))).mp tight)
    (mul_le_mul_nonnegative_right c0 (show qr[1,200] ≤ᶜ qr[1,2] by ratio_order)))

set_option maxHeartbeats 600000 in
/-- The selected label has deficit at most four cells, and its total
accepted mass outside the parity block is at most half a cell. -/
theorem mass_radius_numeric (c s F T L R w A0 : ConstructiveReal)
    (c0 : zero ≤ᶜ c) (small : c ≤ᶜ qr[1,1000])
    (s0 : zero ≤ᶜ s) (sCap : s ≤ᶜ c) (Fhalf : F ≤ᶜ qr[1,2])
    (R0 : zero ≤ᶜ R) (Llarge : L ≤ᶜ qr[1,3])
    (anchor : Equiv (qr[2,1]*ᶜA0) (qr[2,3]-ᶜc))
    (large : (qr[2,3]-ᶜqr[4,1]*ᶜc) ≤ᶜ w)
    (weight : Equiv w (qr[1,3]+ᶜA0+ᶜT-ᶜL-ᶜR))
    (outside : T ≤ᶜ (c*ᶜs*ᶜs*ᶜF+ᶜqr[11,1]*ᶜc*ᶜc*ᶜc*ᶜc+ᶜc*ᶜL)) :
    (T ≤ᶜ (c*ᶜc*ᶜc+ᶜc*ᶜL)) ∧ (L ≤ᶜ qr[4,1]*ᶜc) ∧ (T ≤ᶜ qr[1,2]*ᶜc) := by
  have cube := cubic_allowance c s F T L c0 small s0 sCap Fhalf outside
  have smallCube := cube_small c c0 small
  have deficit := deficit_small c T L c0 Llarge smallCube
    (deficit_weight_bound c T L R w A0 R0 anchor large weight) cube
  exact ⟨cube, deficit, outside_half c T L c0 small smallCube deficit cube⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
