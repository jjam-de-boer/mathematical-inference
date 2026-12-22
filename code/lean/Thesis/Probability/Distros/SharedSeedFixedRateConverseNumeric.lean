import Thesis.Probability.Distros.SharedSeedFixedRateMassRadius

/-!
# Absorbing the parity deficit and remaining rejection in the entropy gap

The first-order recovered outside mass cancels the extra unit in the
head tangent. The resulting coefficient is exactly the logarithmic
gap ell. Small squares use the radius bounds, while the entropy prices
of the deficit and the remaining rejection pay their linear allowances.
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

private def square (x : ConstructiveReal) := x*ᶜx
private def fourth (x : ConstructiveReal) := square x*ᶜsquare x
private def fifth (x : ConstructiveReal) := x*ᶜfourth x

set_option maxHeartbeats 550000 in
private theorem debit_bound (c T L debt : ConstructiveReal) (floor : PositiveRatio)
    (floorBound : ofSignedRatio floor.toSignedRatio ≤ᶜ c)
    (c0 : zero ≤ᶜ c) (small : c ≤ᶜ qr[1,1000]) (T0 : zero ≤ᶜ T)
    (L0 : zero ≤ᶜ L) (Lsmall : L ≤ᶜ qr[4,1]*ᶜc)
    (Tupper : T ≤ᶜ c*ᶜ(square c+ᶜL)) (debit : Equiv (c*ᶜdebt) (square T)) :
    debt ≤ᶜ (qr[2,1]*ᶜfifth c+ᶜL) := by
  have two0 : zero ≤ᶜ qr[2,1] := by ratio_order
  have squareBound : square (square c+ᶜL) ≤ᶜ (qr[2,1]*ᶜfourth c+ᶜqr[2,1]*ᶜsquare L) := by
    apply (zero_le_sub_iff _ _).mp
    exact (le_congr (equiv_refl _) (polynomialIdentity 2 [c,L]
      ((pv[0]*ₚpv[0]-ₚpv[1])*ₚ(pv[0]*ₚpv[0]-ₚpv[1]))
      (rc[2,1]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0]))+ₚrc[2,1]*ₚ(pv[1]*ₚpv[1])-ₚ
        ((pv[0]*ₚpv[0]+ₚpv[1])*ₚ(pv[0]*ₚpv[0]+ₚpv[1]))) (by decide +kernel))).mp
      (square_nonnegative (square c-ᶜL))
  have squared := square_le_square T0 Tupper
  have structured : square (c*ᶜ(square c+ᶜL)) ≤ᶜ
      (c*ᶜ(qr[2,1]*ᶜfifth c+ᶜqr[2,1]*ᶜc*ᶜsquare L)) :=
    (le_congr
      (polynomialIdentity 2 [c,L]
        ((pv[0]*ₚpv[0])*ₚ((pv[0]*ₚpv[0]+ₚpv[1])*ₚ(pv[0]*ₚpv[0]+ₚpv[1])))
        ((pv[0]*ₚ(pv[0]*ₚpv[0]+ₚpv[1]))*ₚ(pv[0]*ₚ(pv[0]*ₚpv[0]+ₚpv[1]))) (by decide +kernel))
      (polynomialIdentity 2 [c,L]
        ((pv[0]*ₚpv[0])*ₚ(rc[2,1]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0]))+ₚrc[2,1]*ₚ(pv[1]*ₚpv[1])))
        (pv[0]*ₚ(rc[2,1]*ₚ(pv[0]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0])))+ₚrc[2,1]*ₚpv[0]*ₚ(pv[1]*ₚpv[1])))
        (by decide +kernel))).mp (mul_le_mul_nonnegative (square_nonnegative c) squareBound)
  have pay := (mul_le_mul_positive_iff c floor floorBound _ _).mp
    ((le_congr (equiv_symm debit) (equiv_refl _)).mp (le_trans squared structured))
  have Lcut : L ≤ᶜ qr[1,250] := le_trans Lsmall
    ((le_congr (equiv_refl _) (polynomialIdentity 0 [] (rc[4,1]*ₚrc[1,1000]) rc[1,250]
      (by decide +kernel))).mp (mul_le_mul_nonnegative (show zero ≤ᶜ qr[4,1] by ratio_order) small))
  have coefficient : (qr[2,1]*ᶜc*ᶜL) ≤ᶜ one := le_trans
    (mul_le_mul (mul_le_mul_nonnegative two0 small) Lcut (mul_nonnegative two0 c0)
      (show zero ≤ᶜ qr[1,250] by ratio_order)) (by
        apply (le_congr (polynomialIdentity 0 [] (rc[2,1]*ₚrc[1,1000]*ₚrc[1,250])
          rc[1,125000] (by decide +kernel)) (equiv_refl _)).mpr
        ratio_order)
  have loss : (qr[2,1]*ᶜc*ᶜsquare L) ≤ᶜ L := (le_congr
    (polynomialIdentity 2 [c,L] (rc[2,1]*ₚpv[0]*ₚpv[1]*ₚpv[1])
      (rc[2,1]*ₚpv[0]*ₚ(pv[1]*ₚpv[1])) (by decide +kernel)) (one_mul _)).mp
    (mul_le_mul_nonnegative_right L0 coefficient)
  exact le_trans pay (add_le_add (le_refl _) loss)

set_option maxHeartbeats 550000 in
private theorem head_square_bound (c T L R debt : ConstructiveReal)
    (c0 : zero ≤ᶜ c) (small : c ≤ᶜ qr[1,1000])
    (L0 : zero ≤ᶜ L) (R0 : zero ≤ᶜ R)
    (Lsmall : L ≤ᶜ qr[4,1]*ᶜc) (Rsmall : R ≤ᶜ qr[5,2]*ᶜc)
    (debit : Equiv (c*ᶜdebt) (square T))
    (debitSmall : debt ≤ᶜ qr[2,1]*ᶜfifth c+ᶜL) :
    (qr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ (fifth c+ᶜqr[4,1000]*ᶜL+ᶜqr[1,10]*ᶜ(L+ᶜR)) := by
  let V := L+ᶜR
  let c5 := fifth c
  have four0 : zero ≤ᶜ qr[4,1] := by ratio_order
  have triangle : (qr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ (qr[4,1]*ᶜsquare T+ᶜqr[4,1]*ᶜsquare V) := by
    apply (zero_le_sub_iff _ _).mp
    exact (le_congr (equiv_refl _) (polynomialIdentity 3 [T,L,R]
      (rc[2,1]*ₚ((pv[0]+ₚ(pv[1]+ₚpv[2]))*ₚ(pv[0]+ₚ(pv[1]+ₚpv[2]))))
      (rc[4,1]*ₚ(pv[0]*ₚpv[0])+ₚrc[4,1]*ₚ((pv[1]+ₚpv[2])*ₚ(pv[1]+ₚpv[2]))-ₚ
        rc[2,1]*ₚ((pv[0]-ₚpv[1]-ₚpv[2])*ₚ(pv[0]-ₚpv[1]-ₚpv[2]))) (by decide +kernel))).mp
      (mul_nonnegative (show zero ≤ᶜ qr[2,1] by ratio_order) (square_nonnegative (T+ᶜV)))
  have head : (qr[4,1]*ᶜsquare T) ≤ᶜ (c5+ᶜqr[4,1000]*ᶜL) := by
    have d := mul_le_mul_nonnegative (mul_nonnegative four0 c0) debitSmall
    have c50 := mul_nonnegative c0 (square_nonnegative (square c))
    have capAt := mul_le_mul_nonnegative_right c50 (mul_le_mul_nonnegative
      (show zero ≤ᶜ qr[8,1] by ratio_order) small)
    have capL := mul_le_mul_nonnegative_right L0 (mul_le_mul_nonnegative four0 small)
    have scale := add_le_add capAt capL
    have together := le_trans ((le_congr
      (polynomialIdentity 2 [c,debt] ((rc[4,1]*ₚpv[0])*ₚpv[1]) (rc[4,1]*ₚ(pv[0]*ₚpv[1])) (by decide +kernel))
      (polynomialIdentity 3 [c,c5,L]
        ((rc[4,1]*ₚpv[0])*ₚ(rc[2,1]*ₚpv[1]+ₚpv[2]))
        (rc[8,1]*ₚpv[0]*ₚpv[1]+ₚrc[4,1]*ₚpv[0]*ₚpv[2]) (by decide +kernel))).mp d) scale
    have eighth : (qr[8,1]*ᶜqr[1,1000]) ≤ᶜ one :=
      (le_congr (polynomialIdentity 0 [] (rc[8,1]*ₚrc[1,1000]) rc[1,125] (by decide +kernel))
        (equiv_refl _)).mpr (by ratio_order)
    have last : (qr[4,1]*ᶜqr[1,1000]*ᶜL) ≤ᶜ (qr[4,1000]*ᶜL) :=
      (le_congr (polynomialIdentity 1 [L]
        (rc[4,1]*ₚrc[1,1000]*ₚpv[0]) (rc[4,1000]*ₚpv[0]) (by decide +kernel))
        (equiv_refl _)).mpr (le_refl _)
    have rest := add_le_add (mul_le_mul_nonnegative_right c50 eighth) last
    exact (le_congr (mul_congr (equiv_refl _) debit)
      (add_congr (one_mul _) (equiv_refl _))).mp (le_trans together rest)
  have tail : (qr[4,1]*ᶜsquare V) ≤ᶜ (qr[1,10]*ᶜV) := by
    have v0 : zero ≤ᶜ V := (le_congr (add_zero _) (equiv_refl _)).mp (add_le_add L0 R0)
    have vsmall := add_le_add (mul_le_mul_nonnegative four0 small)
      (mul_le_mul_nonnegative (show zero ≤ᶜ qr[5,2] by ratio_order) small)
    have less : V ≤ᶜ qr[13,2000] := le_trans (add_le_add Lsmall Rsmall)
      ((le_congr (equiv_refl _) (polynomialIdentity 0 []
        (rc[4,1]*ₚrc[1,1000]+ₚrc[5,2]*ₚrc[1,1000]) rc[13,2000] (by decide +kernel))).mp vsmall)
    have limit : (qr[4,1]*ᶜV) ≤ᶜ qr[1,10] := le_trans (mul_le_mul_nonnegative four0 less) (by
      apply (le_congr (polynomialIdentity 0 [] (rc[4,1]*ₚrc[13,2000]) rc[13,500]
        (by decide +kernel)) (equiv_refl _)).mpr
      ratio_order)
    exact (le_congr (mul_assoc _ _ _) (equiv_refl _)).mp (mul_le_mul_nonnegative_right v0 limit)
  exact le_trans triangle (add_le_add head tail)

set_option maxHeartbeats 650000 in
/-- The combined second-order debits are bounded by three fifth powers
of the cell mass and explicit charges to the parity deficit and the
remaining rejection. The first-order transfer term is untouched. -/
theorem entropy_errors_small (c T L R debt : ConstructiveReal) (floor : PositiveRatio)
    (floorBound : ofSignedRatio floor.toSignedRatio ≤ᶜ c)
    (c0 : zero ≤ᶜ c) (small : c ≤ᶜ qr[1,1000]) (T0 : zero ≤ᶜ T)
    (L0 : zero ≤ᶜ L) (R0 : zero ≤ᶜ R)
    (Lsmall : L ≤ᶜ qr[4,1]*ᶜc) (Rsmall : R ≤ᶜ qr[5,2]*ᶜc)
    (Tupper : T ≤ᶜ c*ᶜ(square c+ᶜL)) (debit : Equiv (c*ᶜdebt) (square T)) :
    (debt+ᶜqr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ (qr[3,1]*ᶜfifth c+ᶜqr[5,1]*ᶜL+ᶜqr[1,4]*ᶜR) := by
  have cell := debit_bound c T L debt floor floorBound c0 small T0 L0 Lsmall Tupper debit
  have head := head_square_bound c T L R debt c0 small L0 R0 Lsmall Rsmall debit cell
  let C := fifth c
  have extra := add_le_add (mul_le_mul_nonnegative_right L0 (show qr[276,250] ≤ᶜ qr[5,1] by ratio_order))
    (mul_le_mul_nonnegative_right R0 (show qr[1,10] ≤ᶜ qr[1,4] by ratio_order))
  have arranged := (le_congr
    (polynomialIdentity 3 [C,L,R]
      (rc[3,1]*ₚpv[0]+ₚ(rc[276,250]*ₚpv[1]+ₚrc[1,10]*ₚpv[2]))
      (rc[2,1]*ₚpv[0]+ₚpv[1]+ₚ(pv[0]+ₚrc[4,1000]*ₚpv[1]+ₚrc[1,10]*ₚ(pv[1]+ₚpv[2])))
      (by decide +kernel))
    (polynomialIdentity 3 [C,L,R]
      (rc[3,1]*ₚpv[0]+ₚ(rc[5,1]*ₚpv[1]+ₚrc[1,4]*ₚpv[2]))
      (rc[3,1]*ₚpv[0]+ₚrc[5,1]*ₚpv[1]+ₚrc[1,4]*ₚpv[2]) (by decide +kernel))).mp
    (add_le_add (le_refl (qr[3,1]*ᶜC)) extra)
  exact le_trans (add_le_add cell head) arranged

set_option maxHeartbeats 650000 in
private theorem entropy_after_errors (H H0 P ell T L R debt : ConstructiveReal)
    (c : ConstructiveReal)
    (entropy : (P+ᶜT-ᶜdebt-ᶜqr[6,1]*ᶜR) ≤ᶜ H)
    (head : (H0-ᶜ(ell+ᶜone)*ᶜ(T-ᶜL-ᶜR)-ᶜqr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ P)
    (errors : (debt+ᶜqr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ
      (qr[3,1]*ᶜfifth c+ᶜqr[5,1]*ᶜL+ᶜqr[1,4]*ᶜR)) :
    (H0-ᶜell*ᶜT+ᶜ(ell-ᶜqr[4,1])*ᶜL+ᶜ(ell-ᶜqr[21,4])*ᶜR-ᶜqr[3,1]*ᶜfifth c) ≤ᶜ H := by
  let c5 := fifth c
  let Δ := T-ᶜL-ᶜR
  let sq := square Δ
  have negated := (neg_le_neg_iff _ _).mpr errors
  have pay := add_le_add (le_refl (H0-ᶜ(ell+ᶜone)*ᶜΔ+ᶜT-ᶜqr[6,1]*ᶜR)) negated
  have before := add_le_add (add_le_add (add_le_add head (le_refl T)) (le_refl (neg debt))) (le_refl (neg (qr[6,1]*ᶜR)))
  have rearranged := (le_congr
    (polynomialIdentity 6 [H0,ell,T,L,R,c5]
      (pv[0]-ₚ(pv[1]+ₚrc[1,1])*ₚ(pv[2]-ₚpv[3]-ₚpv[4])+ₚpv[2]-ₚrc[6,1]*ₚpv[4]+ₚ
        .neg (rc[3,1]*ₚpv[5]+ₚrc[5,1]*ₚpv[3]+ₚrc[1,4]*ₚpv[4]))
      (pv[0]-ₚpv[1]*ₚpv[2]+ₚ(pv[1]-ₚrc[4,1])*ₚpv[3]+ₚ(pv[1]-ₚrc[21,4])*ₚpv[4]-ₚrc[3,1]*ₚpv[5])
      (by decide +kernel))
    (polynomialIdentity 8 [H0,ell,T,L,R,debt,sq,Δ]
      (pv[0]-ₚ(pv[1]+ₚrc[1,1])*ₚpv[7]+ₚpv[2]-ₚrc[6,1]*ₚpv[4]+ₚ .neg (pv[5]+ₚrc[2,1]*ₚpv[6]))
      (pv[0]-ₚ(pv[1]+ₚrc[1,1])*ₚpv[7]-ₚrc[2,1]*ₚpv[6]+ₚpv[2]-ₚpv[5]-ₚrc[6,1]*ₚpv[4])
      (by decide +kernel))).mp pay
  exact le_trans rearranged (le_trans before entropy)

set_option maxHeartbeats 650000 in
/-- The selected-label entropy bound after paying all analytic
remainders. The deficit and remaining rejection have nonnegative
net coefficients. The outside mass therefore contributes exactly
the desired leading graph term. -/
theorem sharp_converse_numeric (c s F H H0 P ell T L R debt : ConstructiveReal)
    (small : c ≤ᶜ qr[1,1000]) (ellLarge : qr[6,1] ≤ᶜ ell)
    (L0 : zero ≤ᶜ L) (R0 : zero ≤ᶜ R)
    (entropy : (P+ᶜT-ᶜdebt-ᶜqr[6,1]*ᶜR) ≤ᶜ H)
    (head : (H0-ᶜ(ell+ᶜone)*ᶜ(T-ᶜL-ᶜR)-ᶜqr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ P)
    (errors : (debt+ᶜqr[2,1]*ᶜsquare (T-ᶜL-ᶜR)) ≤ᶜ
      (qr[3,1]*ᶜfifth c+ᶜqr[5,1]*ᶜL+ᶜqr[1,4]*ᶜR))
    (transfer : T ≤ᶜ (c*ᶜs*ᶜs*ᶜF+ᶜqr[11,1]*ᶜfourth c+ᶜc*ᶜL)) :
    (H0-ᶜell*ᶜ(c*ᶜs*ᶜs*ᶜF)-ᶜqr[12,1]*ᶜell*ᶜfourth c) ≤ᶜ H := by
  let S := c*ᶜs*ᶜs*ᶜF
  let c4 := fourth c
  let c5 := fifth c
  have ell0 : zero ≤ᶜ ell := le_trans (by ratio_order) ellLarge
  have transfer' := (neg_le_neg_iff _ _).mpr (mul_le_mul_nonnegative ell0 transfer)
  have cThird : c ≤ᶜ qr[1,3] := le_trans small (by ratio_order)
  have remaining : qr[2,3] ≤ᶜ (one-ᶜc) :=
    (le_congr (polynomialIdentity 0 [] (rc[1,1]-ₚrc[1,3]) rc[2,3] (by decide +kernel))
      (equiv_refl _)).mp (add_le_add (le_refl one) ((neg_le_neg_iff _ _).mpr cThird))
  have deficit0 : zero ≤ᶜ (ell-ᶜqr[4,1]-ᶜell*ᶜc) := by
    have left := mul_le_mul remaining ellLarge (show zero ≤ᶜ qr[2,3] by ratio_order) ell0
    have factor : qr[4,1] ≤ᶜ ((one-ᶜc)*ᶜell) :=
      (le_congr (polynomialIdentity 0 [] (rc[2,3]*ₚrc[6,1]) rc[4,1] (by decide +kernel))
        (equiv_refl _)).mp left
    exact (le_congr (equiv_refl _) (polynomialIdentity 2 [c,ell]
      ((rc[1,1]-ₚpv[0])*ₚpv[1]-ₚrc[4,1])
      (pv[1]-ₚrc[4,1]-ₚpv[1]*ₚpv[0]) (by decide +kernel))).mp ((zero_le_sub_iff _ _).mpr factor)
  have reject0 : zero ≤ᶜ (ell-ᶜqr[21,4]) :=
    (zero_le_sub_iff _ _).mpr (le_trans (by ratio_order) ellLarge)
  have quartic0 : zero ≤ᶜ (ell-ᶜqr[3,1]*ᶜc) := by
    apply (zero_le_sub_iff _ _).mpr
    have t := mul_le_mul_nonnegative (show zero ≤ᶜ qr[3,1] by ratio_order) cThird
    exact le_trans t (le_trans
      ((le_congr (polynomialIdentity 0 [] (rc[3,1]*ₚrc[1,3]) rc[1,1] (by decide +kernel))
        (equiv_refl _)).mpr (by ratio_order)) ellLarge)
  have loss := mul_nonnegative deficit0 L0
  have tail := mul_nonnegative reject0 R0
  have rem := mul_nonnegative quartic0 (square_nonnegative (square c))
  have all := add_le_add (add_le_add loss tail) rem
  let center := H0-ᶜell*ᶜS-ᶜqr[12,1]*ᶜell*ᶜc4
  have combined := add_le_add (le_refl center) all
  have before := add_le_add (add_le_add (add_le_add (add_le_add (le_refl H0) transfer')
    (le_refl ((ell-ᶜqr[4,1])*ᶜL))) (le_refl ((ell-ᶜqr[21,4])*ᶜR))) (le_refl (neg (qr[3,1]*ᶜc5)))
  have start : center ≤ᶜ (center+ᶜ(((ell-ᶜqr[4,1]-ᶜell*ᶜc)*ᶜL+ᶜ
      (ell-ᶜqr[21,4])*ᶜR)+ᶜ(ell-ᶜqr[3,1]*ᶜc)*ᶜc4)) :=
    (le_congr (polynomialIdentity 1 [center]
      (pv[0]+ₚ(rc[0,1]+ₚrc[0,1]+ₚrc[0,1])) pv[0] (by decide +kernel)) (equiv_refl _)).mp combined
  refine le_trans start (le_trans ?_ (entropy_after_errors H H0 P ell T L R debt c entropy head errors))
  exact (le_congr
      (polynomialIdentity 7 [H0,ell,S,c4,c,L,R]
        (pv[0]+ₚ .neg (pv[1]*ₚ(pv[2]+ₚrc[11,1]*ₚpv[3]+ₚpv[4]*ₚpv[5]))+ₚ
          (pv[1]-ₚrc[4,1])*ₚpv[5]+ₚ(pv[1]-ₚrc[21,4])*ₚpv[6]+ₚ .neg (rc[3,1]*ₚ(pv[4]*ₚpv[3])))
        (pv[0]-ₚpv[1]*ₚpv[2]-ₚrc[12,1]*ₚpv[1]*ₚpv[3]+ₚ
          (((pv[1]-ₚrc[4,1]-ₚpv[1]*ₚpv[4])*ₚpv[5]+ₚ(pv[1]-ₚrc[21,4])*ₚpv[6])+ₚ
            (pv[1]-ₚrc[3,1]*ₚpv[4])*ₚpv[3])) (by decide +kernel))
      (polynomialIdentity 6 [H0,ell,T,L,R,c5]
        (pv[0]+ₚ .neg (pv[1]*ₚpv[2])+ₚ(pv[1]-ₚrc[4,1])*ₚpv[3]+ₚ
          (pv[1]-ₚrc[21,4])*ₚpv[4]+ₚ .neg (rc[3,1]*ₚpv[5]))
        (pv[0]-ₚpv[1]*ₚpv[2]+ₚ(pv[1]-ₚrc[4,1])*ₚpv[3]+ₚ(pv[1]-ₚrc[21,4])*ₚpv[4]-ₚrc[3,1]*ₚpv[5])
        (by decide +kernel))).mp before

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
