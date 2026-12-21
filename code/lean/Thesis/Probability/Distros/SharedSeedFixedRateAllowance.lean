import Thesis.Probability.ConstructiveRealReciprocal
import Thesis.Probability.ConstructiveRealPolynomialExpression

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open ConstructiveReal

/-- A signed spelling of a polynomial over a finite list of real inputs.
The checker below translates unary negation to subtraction from zero and
reuses the existing rational polynomial identity theorem. -/
inductive RealPolynomial (variables : Nat) where
  | constant : SignedRatio → RealPolynomial variables
  | coordinate : Fin variables → RealPolynomial variables
  | add : RealPolynomial variables → RealPolynomial variables → RealPolynomial variables
  | sub : RealPolynomial variables → RealPolynomial variables → RealPolynomial variables
  | mul : RealPolynomial variables → RealPolynomial variables → RealPolynomial variables
  | neg : RealPolynomial variables → RealPolynomial variables

namespace RealPolynomial

private def expression {n : Nat} : RealPolynomial n → RationalPolynomial.Expression n
  | .constant c => .constant c
  | .coordinate i => .coordinate i
  | .add x y => .add x.expression y.expression
  | .sub x y => .sub x.expression y.expression
  | .mul x y => .mul x.expression y.expression
  | .neg x => .sub (.constant SignedRatio.zero) x.expression

private def eval {n : Nat} (values : Fin n → ConstructiveReal) :
    RealPolynomial n → ConstructiveReal
  | .constant c => ofSignedRatio c
  | .coordinate i => values i
  | .add x y => ConstructiveReal.add (eval values x) (eval values y)
  | .sub x y => ConstructiveReal.sub (eval values x) (eval values y)
  | .mul x y => ConstructiveReal.mul (eval values x) (eval values y)
  | .neg x => ConstructiveReal.neg (eval values x)

private theorem interpreted {n : Nat} (values : Fin n → ConstructiveReal)
    (formula : RealPolynomial n) :
    Equiv (formula.expression.evaluateReal values) (formula.eval values) := by
  induction formula with
  | constant c => exact equiv_refl _
  | coordinate i => exact equiv_refl _
  | add _ _ left right => exact add_congr left right
  | sub _ _ left right => exact add_congr left (neg_congr right)
  | mul _ _ left right => exact mul_congr left right
  | neg x same => exact equiv_trans (zero_add _) (neg_congr same)

end RealPolynomial

/-- An arithmetic rearrangement is justified by a closed polynomial
certificate. The listed real inputs remain opaque to the checker. -/
theorem polynomialIdentity (n : Nat) (inputs : List ConstructiveReal)
    (lhs rhs : RealPolynomial n)
    (checked : lhs.expression.equalityCheck rhs.expression = true) :
    let values := fun i : Fin n => inputs.getD i.val zero
    Equiv (lhs.eval values) (rhs.eval values) := by
  intro values
  exact equiv_trans (equiv_symm (lhs.interpreted values))
    (equiv_trans (RationalPolynomial.Expression.equalityCheck_sound_real
      lhs.expression rhs.expression checked values) (rhs.interpreted values))

scoped infixl:65 " +ₚ " => RealPolynomial.add
scoped infixl:65 " -ₚ " => RealPolynomial.sub
scoped infixl:70 " *ₚ " => RealPolynomial.mul

scoped syntax "pv[" num "]" : term
macro_rules
  | `(pv[$i]) => `(RealPolynomial.coordinate $i)

scoped syntax "rc[" num "," num "]" : term
macro_rules
  | `(rc[$n,$d]) => `(RealPolynomial.constant ⟨Int.ofNat $n, $d, by decide +kernel⟩)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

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


local macro "rat_order" : tactic =>
  `(tactic| apply (ofSignedRatio_le_iff _ _).mpr <;> decide +kernel)

private theorem close_bound {s p t : ConstructiveReal} (h : (s +ᶜ p) ≤ᶜ t) (p0 : zero ≤ᶜ p) :
    s ≤ᶜ t := by
  apply le_trans ?_ h
  exact convert_order (add_le_add (le_refl s) p0)
      (polynomialIdentity 1 [s]
        (pv[0] +ₚ rc[0,1])
        pv[0]
        (by decide +kernel))
      (equiv_refl _)

set_option maxHeartbeats 600000 in
/-- Numerical converse for the odds ledger. The premises are all
auditable inequalities on the original proposal masses. In particular
the power bound is on the outside accepted mass, whereas the weight
identity charges the remaining rejection even if it is caused by
nonedge vertex words. The proof never infers a rectangular graph
support. -/
theorem odds_allowance_numeric
    (cap A0 K s0 s L T R eta F w : ConstructiveReal)
    (cap0 : zero ≤ᶜ cap) (capSmall : cap ≤ᶜ qr[1,1000])
    (s00 : zero ≤ᶜ s0) (s0cap : s0 ≤ᶜ cap) (sNonneg : zero ≤ᶜ s)
    (L0 : zero ≤ᶜ L) (R0 : zero ≤ᶜ R)
    (F0 : zero ≤ᶜ F) (Fhalf : F ≤ᶜ qr[1,2])
    (etaFifth : eta ≤ᶜ (cap*ᶜcap*ᶜcap*ᶜcap*ᶜcap))
    (anchor : Equiv (qr[2,1]*ᶜA0) (qr[2,3]-ᶜcap))
    (anchoredOdds : Equiv ((qr[2,1]*ᶜA0)*ᶜs0) (qr[1,2]*ᶜcap))
    (large : (qr[2,3]-ᶜqr[4,1]*ᶜcap) ≤ᶜ w)
    (weight : Equiv w (qr[1,3]+ᶜA0+ᶜT-ᶜL-ᶜR))
    (Kquarter : qr[1,4] ≤ᶜ K)
    (Kparity : (qr[2,1]*ᶜ(A0-ᶜL)) ≤ᶜ (K+ᶜqr[4,1]*ᶜcap*ᶜcap))
    (Kbudget : (K*ᶜ(one+ᶜs)) ≤ᶜ w)
    (coarse : T ≤ᶜ (qr[1,100]+ᶜeta))
    (sharp : T ≤ᶜ (cap*ᶜs*ᶜs*ᶜF+ᶜeta)) :
    LE s (s0+ᶜqr[3,1]*ᶜL+ᶜqr[10,1]*ᶜcap*ᶜcap) ∧
      LE T (cap*ᶜs0*ᶜs0*ᶜF+ᶜqr[11,1]*ᶜcap*ᶜcap*ᶜcap*ᶜcap+ᶜcap*ᶜL) := by
  let c2 := cap*ᶜcap
  let c4 := c2*ᶜc2
  have t0 : zero ≤ᶜ qr[1,1000] := by rat_order
  have qu0 : zero ≤ᶜ qr[1,4] := by rat_order
  have h0 : zero ≤ᶜ qr[1,2] := by rat_order
  have i2 : zero ≤ᶜ qr[2,1] := by rat_order
  have i3 : zero ≤ᶜ qr[3,1] := by rat_order
  have i4 : zero ≤ᶜ qr[4,1] := by rat_order
  have i9 : zero ≤ᶜ qr[9,1] := by rat_order
  have i10 : zero ≤ᶜ qr[10,1] := by rat_order
  have i100 : zero ≤ᶜ qr[100,1] := by rat_order
  have c2Nonneg : zero ≤ᶜ c2 := mul_nonnegative cap0 cap0
  have c4Nonneg : zero ≤ᶜ c4 := mul_nonnegative c2Nonneg c2Nonneg
  have squareSmall : c2 ≤ᶜ (qr[1,1000]*ᶜqr[1,1000]) := square_le_square cap0 capSmall
  have capUnit : cap ≤ᶜ one := le_trans capSmall (by rat_order)
  have c2cap : c2 ≤ᶜ cap := by
    exact convert_order (mul_le_mul_nonnegative cap0 capUnit)
        (equiv_refl _)
        (polynomialIdentity 1 [cap]
          (pv[0] *ₚ rc[1,1])
          pv[0]
          (by decide +kernel))
  have c2unit : c2 ≤ᶜ one := le_trans c2cap capUnit
  have c4c2 : c4 ≤ᶜ c2 := by
    exact convert_order (mul_le_mul_nonnegative c2Nonneg c2unit)
        (equiv_refl _)
        (polynomialIdentity 1 [cap]
          ((pv[0] *ₚ pv[0]) *ₚ rc[1,1])
          (pv[0] *ₚ pv[0])
          (by decide +kernel))
  have etaSmall : eta ≤ᶜ (qr[1,1000]*ᶜc2) := by
    apply le_trans etaFifth
    have fifth := mul_le_mul capSmall c4c2 cap0 c2Nonneg

    exact convert_order fifth
        (polynomialIdentity 1 [cap]
          (pv[0] *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0])))
          ((((pv[0] *ₚ pv[0]) *ₚ pv[0]) *ₚ pv[0]) *ₚ pv[0])
          (by decide +kernel))
        (equiv_refl _)
  have etaTiny : eta ≤ᶜ qr[1,1000] := by
    refine le_trans etaSmall ?_
    exact convert_order (mul_le_mul_nonnegative t0 c2unit)
        (equiv_refl _)
        (polynomialIdentity 0 []
          (rc[1,1000] *ₚ rc[1,1])
          rc[1,1000]
          (by decide +kernel))
  have transferCoarse : T ≤ᶜ qr[11,1000] := by
    refine le_trans coarse ?_
    exact convert_order (add_le_add (le_refl qr[1,100]) etaTiny)
        (equiv_refl _)
        (polynomialIdentity 0 []
          (rc[1,100] +ₚ rc[1,1000])
          rc[11,1000]
          (by decide +kernel))
  have split : (qr[2,3]-ᶜqr[4,1]*ᶜcap) ≤ᶜ (qr[1,3]+ᶜA0+ᶜT-ᶜL-ᶜR) :=
    (le_congr (equiv_refl _) weight).mp large
  have anchorHalf : Equiv A0 (qr[1,3]-ᶜqr[1,2]*ᶜcap) := by
    refine equiv_trans ?_ (equiv_trans (mul_congr (equiv_refl qr[1,2]) anchor) ?_)
    · exact (polynomialIdentity 1 [A0]
        pv[0]
        (rc[1,2] *ₚ (rc[2,1] *ₚ pv[0]))
        (by decide +kernel))
    · exact (polynomialIdentity 1 [cap]
        (rc[1,2] *ₚ (rc[2,3] -ₚ pv[0]))
        (rc[1,3] -ₚ (rc[1,2] *ₚ pv[0]))
        (by decide +kernel))
  have spread : (L+ᶜR) ≤ᶜ (T+ᶜqr[7,2]*ᶜcap) := by
    apply (add_le_add_right_iff _ _ (qr[2,3]-ᶜqr[4,1]*ᶜcap-ᶜL-ᶜR)).mp
    have changed := (le_congr (equiv_refl _) (by
      exact add_congr (add_congr (add_congr (equiv_refl qr[1,3]) anchorHalf) (equiv_refl T))
        (equiv_refl (neg L)) |> fun h => add_congr h (equiv_refl (neg R)))).mp split
    exact convert_order changed
        (polynomialIdentity 3 [cap, L, R]
          (rc[2,3] -ₚ (rc[4,1] *ₚ pv[0]))
          ((pv[1] +ₚ pv[2]) +ₚ (((rc[2,3] -ₚ (rc[4,1] *ₚ pv[0])) -ₚ pv[1]) -ₚ pv[2]))
          (by decide +kernel))
        (polynomialIdentity 4 [cap, T, L, R]
          ((((rc[1,3] +ₚ (rc[1,3] -ₚ (rc[1,2] *ₚ pv[0]))) +ₚ pv[1]) +ₚ (.neg pv[2])) +ₚ (.neg pv[3]))
          ((pv[1] +ₚ (rc[7,2] *ₚ pv[0])) +ₚ (((rc[2,3] -ₚ (rc[4,1] *ₚ pv[0])) -ₚ pv[2]) -ₚ pv[3]))
          (by decide +kernel))
  have deficitSmall : L ≤ᶜ qr[1,50] := by
    have sum := add_le_add transferCoarse (mul_le_mul_nonnegative (show zero ≤ᶜ qr[7,2] by rat_order) capSmall)
    have tight : (qr[11,1000]+ᶜqr[7,2]*ᶜqr[1,1000]) ≤ᶜ qr[1,50] := by
      apply le_trans (y := qr[29,2000])
      · exact convert_order (le_refl qr[29,2000])
          (polynomialIdentity 0 []
            rc[29,2000]
            (rc[11,1000] +ₚ (rc[7,2] *ₚ rc[1,1000]))
            (by decide +kernel))
          (equiv_refl _)
      · rat_order
    exact close_bound (le_trans spread (le_trans sum tight)) R0
  have Kbound : (qr[2,3]-ᶜcap-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2) ≤ᶜ K := by
    apply (add_le_add_right_iff _ _ (qr[4,1]*ᶜc2)).mp
    have convert := add_congr anchor (equiv_refl (neg (qr[2,1]*ᶜL)))
    have raw : (qr[2,1]*ᶜA0-ᶜqr[2,1]*ᶜL) ≤ᶜ (K+ᶜqr[4,1]*ᶜc2) := by

      exact convert_order Kparity
          (polynomialIdentity 2 [A0, L]
            (rc[2,1] *ₚ (pv[0] -ₚ pv[1]))
            ((rc[2,1] *ₚ pv[0]) -ₚ (rc[2,1] *ₚ pv[1]))
            (by decide +kernel))
          (polynomialIdentity 2 [K, cap]
            (pv[0] +ₚ ((rc[4,1] *ₚ pv[1]) *ₚ pv[1]))
            (pv[0] +ₚ (rc[4,1] *ₚ (pv[1] *ₚ pv[1])))
            (by decide +kernel))
    have changed := (le_congr convert (equiv_refl _)).mp raw

    exact convert_order changed
        (polynomialIdentity 2 [cap, L]
          ((rc[2,3] -ₚ pv[0]) +ₚ (.neg (rc[2,1] *ₚ pv[1])))
          ((((rc[2,3] -ₚ pv[0]) -ₚ (rc[2,1] *ₚ pv[1])) -ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0])))
          (by decide +kernel))
        (equiv_refl _)
  have wbound : w ≤ᶜ (qr[1,3]+ᶜA0+ᶜT-ᶜL) := by
    apply (le_congr weight (equiv_refl _)).mpr
    exact convert_order (add_le_add (le_refl (qr[1,3]+ᶜA0+ᶜT-ᶜL-ᶜR)) R0)
        (polynomialIdentity 4 [A0, T, L, R]
          (((((rc[1,3] +ₚ pv[0]) +ₚ pv[1]) -ₚ pv[2]) -ₚ pv[3]) +ₚ rc[0,1])
          ((((rc[1,3] +ₚ pv[0]) +ₚ pv[1]) -ₚ pv[2]) -ₚ pv[3])
          (by decide +kernel))
        (polynomialIdentity 4 [A0, T, L, R]
          (((((rc[1,3] +ₚ pv[0]) +ₚ pv[1]) -ₚ pv[2]) -ₚ pv[3]) +ₚ pv[3])
          (((rc[1,3] +ₚ pv[0]) +ₚ pv[1]) -ₚ pv[2])
          (by decide +kernel))
  have spend : (K*ᶜs) ≤ᶜ (qr[1,2]*ᶜcap+ᶜL+ᶜT+ᶜqr[4,1]*ᶜc2) := by
    apply (add_le_add_right_iff _ _ (qr[2,3]-ᶜcap-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2)).mp
    have along := add_le_add (le_refl (K*ᶜs)) Kbound
    have weightUp := (le_congr (equiv_refl _) (add_congr
      (add_congr (add_congr (equiv_refl qr[1,3]) anchorHalf) (equiv_refl _))
      (equiv_refl (neg L)))).mp wbound
    have x : (K*ᶜs+ᶜK) ≤ᶜ (qr[1,3]+ᶜ(qr[1,3]-ᶜqr[1,2]*ᶜcap)+ᶜT-ᶜL) := by
      exact convert_order (le_trans Kbudget weightUp)
          (polynomialIdentity 2 [K, s]
            (pv[0] *ₚ (rc[1,1] +ₚ pv[1]))
            ((pv[0] *ₚ pv[1]) +ₚ pv[0])
            (by decide +kernel))
          (polynomialIdentity 3 [cap, T, L]
            (((rc[1,3] +ₚ (rc[1,3] -ₚ (rc[1,2] *ₚ pv[0]))) +ₚ pv[1]) +ₚ (.neg pv[2]))
            (((rc[1,3] +ₚ (rc[1,3] -ₚ (rc[1,2] *ₚ pv[0]))) +ₚ pv[1]) -ₚ pv[2])
            (by decide +kernel))

    exact convert_order (le_trans along x)
        (equiv_refl _)
        (polynomialIdentity 3 [cap, T, L]
          (((rc[1,3] +ₚ (rc[1,3] -ₚ (rc[1,2] *ₚ pv[0]))) +ₚ pv[1]) -ₚ pv[2])
          (((((rc[1,2] *ₚ pv[0]) +ₚ pv[2]) +ₚ pv[1]) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ (((rc[2,3] -ₚ pv[0]) -ₚ (rc[2,1] *ₚ pv[2])) -ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))))
          (by decide +kernel))
  have sUnit : s ≤ᶜ one := by
    have cheap := mul_le_mul_nonnegative_right sNonneg Kquarter
    have pay := add_le_add (add_le_add (add_le_add (mul_le_mul_nonnegative h0 capSmall) deficitSmall)
      transferCoarse) (mul_le_mul_nonnegative i4 squareSmall)
    have subQuarter : (qr[1,2]*ᶜqr[1,1000]+ᶜqr[1,50]+ᶜqr[11,1000]+ᶜ
      qr[4,1]*ᶜ(qr[1,1000]*ᶜqr[1,1000])) ≤ᶜ qr[1,4] := by
      apply le_trans (y := qr[1969,62500])
      · exact convert_order (le_refl qr[1969,62500])
          (polynomialIdentity 0 []
            rc[1969,62500]
            ((((rc[1,2] *ₚ rc[1,1000]) +ₚ rc[1,50]) +ₚ rc[11,1000]) +ₚ (rc[4,1] *ₚ (rc[1,1000] *ₚ rc[1,1000])))
            (by decide +kernel))
          (equiv_refl _)
      · rat_order
    apply (mul_le_mul_positive_iff qr[1,4] ⟨1,4,by decide,by decide⟩ (le_refl _) s one).mp
    exact convert_order (le_trans cheap (le_trans spend (le_trans pay subQuarter)))
        (equiv_refl _)
        (polynomialIdentity 0 []
          rc[1,4]
          (rc[1,4] *ₚ rc[1,1])
          (by decide +kernel))
  let J := K-ᶜqr[1,2]*ᶜcap
  have Jhalf : qr[1,2] ≤ᶜ J := by
    apply (add_le_add_right_iff _ _ (qr[1,2]*ᶜcap)).mp
    have payable := add_le_add (add_le_add (mul_le_mul_nonnegative
      (show zero ≤ᶜ qr[3,2] by rat_order) capSmall) (mul_le_mul_nonnegative i2 deficitSmall))
        (mul_le_mul_nonnegative i4 squareSmall)
    have four : (qr[3,2]*ᶜqr[1,1000]+ᶜqr[2,1]*ᶜqr[1,50]+ᶜqr[4,1]*ᶜ(qr[1,1000]*ᶜqr[1,1000])) ≤ᶜ qr[1,6] := by
      apply le_trans (y := qr[2594,62500])
      · exact convert_order (le_refl qr[2594,62500])
          (polynomialIdentity 0 []
            rc[2594,62500]
            (((rc[3,2] *ₚ rc[1,1000]) +ₚ (rc[2,1] *ₚ rc[1,50])) +ₚ (rc[4,1] *ₚ (rc[1,1000] *ₚ rc[1,1000])))
            (by decide +kernel))
          (equiv_refl _)
      · rat_order
    have enough := add_le_add (le_refl (qr[2,3]-ᶜcap-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2)) (le_trans payable four)
    have term : (qr[1,2]+ᶜqr[1,2]*ᶜcap) ≤ᶜ (qr[2,3]-ᶜcap-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2) := by
      have paid : (qr[1,2]+ᶜqr[1,2]*ᶜcap+ᶜqr[1,6]) ≤ᶜ
          (qr[2,3]-ᶜcap-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2+ᶜqr[1,6]) := by
        exact convert_order enough
            (polynomialIdentity 2 [cap, L]
              ((((rc[2,3] -ₚ pv[0]) -ₚ (rc[2,1] *ₚ pv[1])) -ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ (((rc[3,2] *ₚ pv[0]) +ₚ (rc[2,1] *ₚ pv[1])) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))))
              ((rc[1,2] +ₚ (rc[1,2] *ₚ pv[0])) +ₚ rc[1,6])
              (by decide +kernel))
            (equiv_refl _)
      exact (add_le_add_right_iff _ _ qr[1,6]).mp paid
    exact convert_order (le_trans term Kbound)
        (equiv_refl _)
        (polynomialIdentity 2 [K, cap]
          pv[0]
          ((pv[0] -ₚ (rc[1,2] *ₚ pv[1])) +ₚ (rc[1,2] *ₚ pv[1]))
          (by decide +kernel))
  have Tsmall : T ≤ᶜ (qr[1,2]*ᶜcap*ᶜs+ᶜeta) := by
    have sSquare : (s*ᶜs) ≤ᶜ s := by
      exact convert_order (mul_le_mul_nonnegative sNonneg sUnit)
          (equiv_refl _)
          (polynomialIdentity 1 [s]
            (pv[0] *ₚ rc[1,1])
            pv[0]
            (by decide +kernel))
    have scaled := mul_le_mul (mul_le_mul_nonnegative cap0 sSquare) Fhalf
      (mul_nonnegative cap0 (mul_nonnegative sNonneg sNonneg)) h0
    refine le_trans sharp ?_
    exact convert_order (add_le_add scaled (le_refl eta))
        (polynomialIdentity 4 [cap, s, F, eta]
          (((pv[0] *ₚ (pv[1] *ₚ pv[1])) *ₚ pv[2]) +ₚ pv[3])
          ((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ pv[3])
          (by decide +kernel))
        (polynomialIdentity 3 [cap, s, eta]
          (((pv[0] *ₚ pv[1]) *ₚ rc[1,2]) +ₚ pv[2])
          (((rc[1,2] *ₚ pv[0]) *ₚ pv[1]) +ₚ pv[2])
          (by decide +kernel))
  have small : (J*ᶜs) ≤ᶜ (qr[1,2]*ᶜcap+ᶜL+ᶜqr[4,1]*ᶜc2+ᶜeta) := by
    apply (add_le_add_right_iff _ _ (qr[1,2]*ᶜcap*ᶜs)).mp
    have bounded := add_le_add (add_le_add (add_le_add (le_refl (qr[1,2]*ᶜcap)) (le_refl L)) Tsmall) (le_refl (qr[4,1]*ᶜc2))

    exact convert_order (le_trans spend bounded)
        (polynomialIdentity 3 [K, s, cap]
          (pv[0] *ₚ pv[1])
          (((pv[0] -ₚ (rc[1,2] *ₚ pv[2])) *ₚ pv[1]) +ₚ ((rc[1,2] *ₚ pv[2]) *ₚ pv[1]))
          (by decide +kernel))
        (polynomialIdentity 4 [cap, L, s, eta]
          ((((rc[1,2] *ₚ pv[0]) +ₚ pv[1]) +ₚ (((rc[1,2] *ₚ pv[0]) *ₚ pv[2]) +ₚ pv[3])) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0])))
          (((((rc[1,2] *ₚ pv[0]) +ₚ pv[1]) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ pv[3]) +ₚ ((rc[1,2] *ₚ pv[0]) *ₚ pv[2]))
          (by decide +kernel))
  let rest := qr[3,1]*ᶜL+ᶜqr[10,1]*ᶜc2
  have rest0 := add_le_add (mul_nonnegative i3 L0) (mul_nonnegative i10 c2Nonneg)
  have restNonneg : zero ≤ᶜ rest := by
    exact convert_order rest0
      (polynomialIdentity 0 []
        (rc[0,1] +ₚ rc[0,1])
        rc[0,1]
        (by decide +kernel))
      (equiv_refl _)
  have cover : (qr[2,1]*ᶜL+ᶜqr[4,1]*ᶜc2+ᶜqr[1,2]*ᶜcap)*ᶜs0 ≤ᶜ
       (qr[1,2]*ᶜL+ᶜqr[3,4]*ᶜc2) := by
    have s2 := mul_le_mul_nonnegative i2 (le_trans s0cap capSmall)
    have s4 := mul_le_mul_nonnegative i4 (le_trans s0cap capSmall)
    have boundL : (qr[2,1]*ᶜs0) ≤ᶜ qr[1,2] := le_trans s2 (by
      apply le_trans (y := qr[2,1000])
      · exact convert_order (le_refl qr[2,1000])
          (polynomialIdentity 0 []
            rc[2,1000]
            (rc[2,1] *ₚ rc[1,1000])
            (by decide +kernel))
          (equiv_refl _)
      · rat_order)
    have boundSq : (qr[4,1]*ᶜs0+ᶜqr[1,2]) ≤ᶜ qr[3,4] := le_trans
      (add_le_add s4 (le_refl qr[1,2])) (by
        apply le_trans (y := qr[504,1000])
        · exact convert_order (le_refl qr[504,1000])
            (polynomialIdentity 0 []
              rc[504,1000]
              ((rc[4,1] *ₚ rc[1,1000]) +ₚ rc[1,2])
              (by decide +kernel))
            (equiv_refl _)
        · rat_order)
    have linear := mul_le_mul_nonnegative L0 boundL
    have quadr := mul_le_mul_nonnegative c2Nonneg boundSq
    have capSlope := mul_le_mul_nonnegative (mul_nonnegative h0 cap0) s0cap
    have enlarge := add_le_add
      (add_le_add (le_refl (qr[2,1]*ᶜL*ᶜs0)) (le_refl (qr[4,1]*ᶜc2*ᶜs0)))
      capSlope

    apply le_trans (y := qr[2,1]*ᶜL*ᶜs0+ᶜqr[4,1]*ᶜ(cap*ᶜcap)*ᶜs0+ᶜqr[1,2]*ᶜcap*ᶜcap)
    · exact convert_order enlarge
        (polynomialIdentity 3 [L, s0, cap]
          ((((rc[2,1] *ₚ pv[0]) *ₚ pv[1]) +ₚ ((rc[4,1] *ₚ (pv[2] *ₚ pv[2])) *ₚ pv[1])) +ₚ ((rc[1,2] *ₚ pv[2]) *ₚ pv[1]))
          ((((rc[2,1] *ₚ pv[0]) +ₚ (rc[4,1] *ₚ (pv[2] *ₚ pv[2]))) +ₚ (rc[1,2] *ₚ pv[2])) *ₚ pv[1])
          (by decide +kernel))
        (equiv_refl _)
    · exact convert_order (add_le_add linear quadr)
        (polynomialIdentity 3 [L, s0, cap]
          ((pv[0] *ₚ (rc[2,1] *ₚ pv[1])) +ₚ ((pv[2] *ₚ pv[2]) *ₚ ((rc[4,1] *ₚ pv[1]) +ₚ rc[1,2])))
          ((((rc[2,1] *ₚ pv[0]) *ₚ pv[1]) +ₚ ((rc[4,1] *ₚ (pv[2] *ₚ pv[2])) *ₚ pv[1])) +ₚ ((rc[1,2] *ₚ pv[2]) *ₚ pv[2]))
          (by decide +kernel))
        (polynomialIdentity 2 [L, cap]
          ((pv[0] *ₚ rc[1,2]) +ₚ ((pv[1] *ₚ pv[1]) *ₚ rc[3,4]))
          ((rc[1,2] *ₚ pv[0]) +ₚ (rc[3,4] *ₚ (pv[1] *ₚ pv[1])))
          (by decide +kernel))
  have etaQuarter : eta ≤ᶜ (qr[1,4]*ᶜc2) :=
    le_trans etaSmall (mul_le_mul_nonnegative_right c2Nonneg (by rat_order))
  have budgetRest := add_le_add cover etaQuarter
  have boundAnchor : (qr[2,1]*ᶜA0-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2-ᶜqr[1,2]*ᶜcap) ≤ᶜ J := by
    have diff := add_le_add Kbound (le_refl (neg (qr[1,2]*ᶜcap)))
    apply (le_congr ?_ (equiv_refl _)).mp diff
    have reverseAnchor := equiv_symm anchor
    exact add_congr (add_congr (add_congr reverseAnchor (equiv_refl (neg (qr[2,1]*ᶜL))))
      (equiv_refl (neg (qr[4,1]*ᶜc2)))) (equiv_refl (neg (qr[1,2]*ᶜcap)))
  have shift : (qr[1,2]*ᶜcap+ᶜL+ᶜqr[4,1]*ᶜc2+ᶜeta) ≤ᶜ (J*ᶜ(s0+ᶜrest)) := by
    -- The loss allowance is absorbed by the mass-dependent slack in the
    -- prefactor. The s0 term is retained before bounding the slack.
    apply le_trans (y := (qr[2,1]*ᶜA0-ᶜqr[2,1]*ᶜL-ᶜqr[4,1]*ᶜc2-ᶜqr[1,2]*ᶜcap)*ᶜs0+ᶜqr[1,2]*ᶜrest)
    · let cAdj := (qr[2,1]*ᶜL+ᶜqr[4,1]*ᶜc2+ᶜqr[1,2]*ᶜcap)*ᶜs0
      apply (add_le_add_right_iff _ _ cAdj).mp
      have base := add_le_add (le_refl (qr[1,2]*ᶜcap+ᶜL+ᶜqr[4,1]*ᶜc2)) budgetRest
      have form : Equiv (qr[1,2]*ᶜcap) ((qr[2,1]*ᶜA0)*ᶜs0) := equiv_symm anchoredOdds
      have result := (le_congr (equiv_refl _) (add_congr
        (add_congr (add_congr form (equiv_refl L)) (equiv_refl (qr[4,1]*ᶜc2)))
        (equiv_refl (qr[1,2]*ᶜL+ᶜqr[3,4]*ᶜc2+ᶜqr[1,4]*ᶜc2)))).mp base

      exact convert_order result
          (polynomialIdentity 4 [cap, L, s0, eta]
            ((((rc[1,2] *ₚ pv[0]) +ₚ pv[1]) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ (((((rc[2,1] *ₚ pv[1]) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ (rc[1,2] *ₚ pv[0])) *ₚ pv[2]) +ₚ pv[3]))
            (((((rc[1,2] *ₚ pv[0]) +ₚ pv[1]) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ pv[3]) +ₚ ((((rc[2,1] *ₚ pv[1]) +ₚ (rc[4,1] *ₚ (pv[0] *ₚ pv[0]))) +ₚ (rc[1,2] *ₚ pv[0])) *ₚ pv[2]))
            (by decide +kernel))
          (polynomialIdentity 4 [A0, s0, L, cap]
            (((((rc[2,1] *ₚ pv[0]) *ₚ pv[1]) +ₚ pv[2]) +ₚ (rc[4,1] *ₚ (pv[3] *ₚ pv[3]))) +ₚ (((rc[1,2] *ₚ pv[2]) +ₚ (rc[3,4] *ₚ (pv[3] *ₚ pv[3]))) +ₚ (rc[1,4] *ₚ (pv[3] *ₚ pv[3]))))
            (((((((rc[2,1] *ₚ pv[0]) -ₚ (rc[2,1] *ₚ pv[2])) -ₚ (rc[4,1] *ₚ (pv[3] *ₚ pv[3]))) -ₚ (rc[1,2] *ₚ pv[3])) *ₚ pv[1]) +ₚ (rc[1,2] *ₚ ((rc[3,1] *ₚ pv[2]) +ₚ (rc[10,1] *ₚ (pv[3] *ₚ pv[3]))))) +ₚ ((((rc[2,1] *ₚ pv[2]) +ₚ (rc[4,1] *ₚ (pv[3] *ₚ pv[3]))) +ₚ (rc[1,2] *ₚ pv[3])) *ₚ pv[1]))
            (by decide +kernel))
    · have bounded := add_le_add (mul_le_mul_nonnegative_right s00 boundAnchor)
        (mul_le_mul_nonnegative_right restNonneg Jhalf)
      exact convert_order bounded
          (equiv_refl _)
          (polynomialIdentity 4 [K, cap, s0, L]
            (((pv[0] -ₚ (rc[1,2] *ₚ pv[1])) *ₚ pv[2]) +ₚ ((pv[0] -ₚ (rc[1,2] *ₚ pv[1])) *ₚ ((rc[3,1] *ₚ pv[3]) +ₚ (rc[10,1] *ₚ (pv[1] *ₚ pv[1])))))
            ((pv[0] -ₚ (rc[1,2] *ₚ pv[1])) *ₚ (pv[2] +ₚ ((rc[3,1] *ₚ pv[3]) +ₚ (rc[10,1] *ₚ (pv[1] *ₚ pv[1])))))
            (by decide +kernel))
  have Sbound : s ≤ᶜ (s0+ᶜrest) :=
    (mul_le_mul_positive_iff J ⟨1,2,by decide,by decide⟩ Jhalf _ _).mp (le_trans small shift)
  refine ⟨?_,?_⟩
  · unfold rest c2 at Sbound
    exact convert_order Sbound
        (equiv_refl _)
        (polynomialIdentity 3 [s0, L, cap]
          (pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2]))))
          ((pv[0] +ₚ (rc[3,1] *ₚ pv[1])) +ₚ ((rc[10,1] *ₚ pv[2]) *ₚ pv[2]))
          (by decide +kernel))
  · let extra := qr[2,1]*ᶜs0*ᶜrest+ᶜqr[2,1]*ᶜ(qr[3,1]*ᶜL)*ᶜ(qr[3,1]*ᶜL)+ᶜ
      qr[2,1]*ᶜ(qr[10,1]*ᶜc2)*ᶜ(qr[10,1]*ᶜc2)
    have sqNonneg := square_nonnegative (qr[3,1]*ᶜL-ᶜqr[10,1]*ᶜc2)
    have sqBounds : (s*ᶜs) ≤ᶜ (s0*ᶜs0+ᶜextra) := by
      refine le_trans (square_le_square sNonneg Sbound) ?_

      exact convert_order (add_le_add (le_refl ((s0+ᶜrest)*ᶜ(s0+ᶜrest))) sqNonneg)
          (polynomialIdentity 3 [s0, L, cap]
            (((pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))) *ₚ (pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2]))))) +ₚ rc[0,1])
            ((pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))) *ₚ (pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))))
            (by decide +kernel))
          (polynomialIdentity 3 [s0, L, cap]
            (((pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))) *ₚ (pv[0] +ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2]))))) +ₚ (((rc[3,1] *ₚ pv[1]) -ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2]))) *ₚ ((rc[3,1] *ₚ pv[1]) -ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))))
            ((pv[0] *ₚ pv[0]) +ₚ ((((rc[2,1] *ₚ pv[0]) *ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))) +ₚ ((rc[2,1] *ₚ (rc[3,1] *ₚ pv[1])) *ₚ (rc[3,1] *ₚ pv[1]))) +ₚ ((rc[2,1] *ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2]))) *ₚ (rc[10,1] *ₚ (pv[2] *ₚ pv[2])))))
            (by decide +kernel))
    have extra0 : zero ≤ᶜ extra := by

      exact convert_order (add_le_add (add_le_add (mul_nonnegative (mul_nonnegative i2 s00) restNonneg)
        (mul_nonnegative (mul_nonnegative i2 (mul_nonnegative i3 L0)) (mul_nonnegative i3 L0)))
        (mul_nonnegative (mul_nonnegative i2 (mul_nonnegative i10 c2Nonneg)) (mul_nonnegative i10 c2Nonneg)))
          (polynomialIdentity 0 []
            ((rc[0,1] +ₚ rc[0,1]) +ₚ rc[0,1])
            rc[0,1]
            (by decide +kernel))
          (equiv_refl _)
    have mult : T ≤ᶜ (cap*ᶜs0*ᶜs0*ᶜF+ᶜqr[1,2]*ᶜcap*ᶜextra+ᶜeta) := by
      refine le_trans sharp ?_
      have scaled := mul_le_mul_nonnegative_right F0 (mul_le_mul_nonnegative cap0 sqBounds)
      have spent := mul_le_mul_nonnegative_right (mul_nonnegative cap0 extra0) Fhalf
      have combined := add_le_add (add_le_add (le_refl (cap*ᶜs0*ᶜs0*ᶜF)) spent) (le_refl eta)
      have first : (cap*ᶜs*ᶜs*ᶜF+ᶜeta) ≤ᶜ (cap*ᶜs0*ᶜs0*ᶜF+ᶜF*ᶜ(cap*ᶜextra)+ᶜeta) := by
        exact convert_order (add_le_add scaled (le_refl eta))
            (polynomialIdentity 4 [cap, s, F, eta]
              (((pv[0] *ₚ (pv[1] *ₚ pv[1])) *ₚ pv[2]) +ₚ pv[3])
              ((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ pv[3])
              (by decide +kernel))
            (polynomialIdentity 5 [cap, s0, L, F, eta]
              (((pv[0] *ₚ ((pv[1] *ₚ pv[1]) +ₚ ((((rc[2,1] *ₚ pv[1]) *ₚ ((rc[3,1] *ₚ pv[2]) +ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0])))) +ₚ ((rc[2,1] *ₚ (rc[3,1] *ₚ pv[2])) *ₚ (rc[3,1] *ₚ pv[2]))) +ₚ ((rc[2,1] *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))) *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0])))))) *ₚ pv[3]) +ₚ pv[4])
              (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[3]) +ₚ (pv[3] *ₚ (pv[0] *ₚ ((((rc[2,1] *ₚ pv[1]) *ₚ ((rc[3,1] *ₚ pv[2]) +ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0])))) +ₚ ((rc[2,1] *ₚ (rc[3,1] *ₚ pv[2])) *ₚ (rc[3,1] *ₚ pv[2]))) +ₚ ((rc[2,1] *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))) *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))))))) +ₚ pv[4])
              (by decide +kernel))
      refine le_trans first ?_
      exact convert_order combined
          (equiv_refl _)
          (polynomialIdentity 5 [cap, s0, F, L, eta]
            (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ (rc[1,2] *ₚ (pv[0] *ₚ ((((rc[2,1] *ₚ pv[1]) *ₚ ((rc[3,1] *ₚ pv[3]) +ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0])))) +ₚ ((rc[2,1] *ₚ (rc[3,1] *ₚ pv[3])) *ₚ (rc[3,1] *ₚ pv[3]))) +ₚ ((rc[2,1] *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))) *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))))))) +ₚ pv[4])
            (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ ((rc[1,2] *ₚ pv[0]) *ₚ ((((rc[2,1] *ₚ pv[1]) *ₚ ((rc[3,1] *ₚ pv[3]) +ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0])))) +ₚ ((rc[2,1] *ₚ (rc[3,1] *ₚ pv[3])) *ₚ (rc[3,1] *ₚ pv[3]))) +ₚ ((rc[2,1] *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))) *ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0])))))) +ₚ pv[4])
            (by decide +kernel))
    have replace := mul_le_mul_nonnegative_right (mul_nonnegative cap0 restNonneg) s0cap
    have errBound : (qr[1,2]*ᶜcap*ᶜextra) ≤ᶜ
      (qr[3,1]*ᶜc2*ᶜL+ᶜqr[9,1]*ᶜcap*ᶜL*ᶜL+ᶜqr[10,1]*ᶜc4+ᶜqr[100,1]*ᶜcap*ᶜc4) := by
      have carry := add_le_add (add_le_add replace (le_refl (qr[9,1]*ᶜcap*ᶜL*ᶜL))) (le_refl (qr[100,1]*ᶜcap*ᶜc4))

      exact convert_order carry
          (polynomialIdentity 3 [s0, cap, L]
            (((pv[0] *ₚ (pv[1] *ₚ ((rc[3,1] *ₚ pv[2]) +ₚ (rc[10,1] *ₚ (pv[1] *ₚ pv[1]))))) +ₚ (((rc[9,1] *ₚ pv[1]) *ₚ pv[2]) *ₚ pv[2])) +ₚ ((rc[100,1] *ₚ pv[1]) *ₚ ((pv[1] *ₚ pv[1]) *ₚ (pv[1] *ₚ pv[1]))))
            ((rc[1,2] *ₚ pv[1]) *ₚ ((((rc[2,1] *ₚ pv[0]) *ₚ ((rc[3,1] *ₚ pv[2]) +ₚ (rc[10,1] *ₚ (pv[1] *ₚ pv[1])))) +ₚ ((rc[2,1] *ₚ (rc[3,1] *ₚ pv[2])) *ₚ (rc[3,1] *ₚ pv[2]))) +ₚ ((rc[2,1] *ₚ (rc[10,1] *ₚ (pv[1] *ₚ pv[1]))) *ₚ (rc[10,1] *ₚ (pv[1] *ₚ pv[1])))))
            (by decide +kernel))
          (polynomialIdentity 2 [cap, L]
            (((pv[0] *ₚ (pv[0] *ₚ ((rc[3,1] *ₚ pv[1]) +ₚ (rc[10,1] *ₚ (pv[0] *ₚ pv[0]))))) +ₚ (((rc[9,1] *ₚ pv[0]) *ₚ pv[1]) *ₚ pv[1])) +ₚ ((rc[100,1] *ₚ pv[0]) *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))))
            (((((rc[3,1] *ₚ (pv[0] *ₚ pv[0])) *ₚ pv[1]) +ₚ (((rc[9,1] *ₚ pv[0]) *ₚ pv[1]) *ₚ pv[1])) +ₚ (rc[10,1] *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0])))) +ₚ ((rc[100,1] *ₚ pv[0]) *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))))
            (by decide +kernel))
    have absorption : (qr[3,1]*ᶜc2*ᶜL+ᶜqr[9,1]*ᶜcap*ᶜL*ᶜL) ≤ᶜ (cap*ᶜL) := by
      have sum := add_le_add (mul_le_mul_nonnegative i3 capSmall) (mul_le_mul_nonnegative i9 deficitSmall)
      have lessOne : (qr[3,1]*ᶜqr[1,1000]+ᶜqr[9,1]*ᶜqr[1,50]) ≤ᶜ one := by
        apply le_trans (y := qr[183,1000])
        · exact convert_order (le_refl qr[183,1000])
            (polynomialIdentity 0 []
              rc[183,1000]
              ((rc[3,1] *ₚ rc[1,1000]) +ₚ (rc[9,1] *ₚ rc[1,50]))
              (by decide +kernel))
            (equiv_refl _)
        · rat_order
      have squeeze := mul_le_mul_nonnegative (mul_nonnegative cap0 L0) (le_trans sum lessOne)

      exact convert_order squeeze
          (polynomialIdentity 2 [cap, L]
            ((pv[0] *ₚ pv[1]) *ₚ ((rc[3,1] *ₚ pv[0]) +ₚ (rc[9,1] *ₚ pv[1])))
            (((rc[3,1] *ₚ (pv[0] *ₚ pv[0])) *ₚ pv[1]) +ₚ (((rc[9,1] *ₚ pv[0]) *ₚ pv[1]) *ₚ pv[1]))
            (by decide +kernel))
          (polynomialIdentity 2 [cap, L]
            ((pv[0] *ₚ pv[1]) *ₚ rc[1,1])
            (pv[0] *ₚ pv[1])
            (by decide +kernel))
    have higher : (qr[100,1]*ᶜcap*ᶜc4+ᶜeta) ≤ᶜ c4 := by
      have plus := add_le_add (le_refl (qr[100,1]*ᶜcap*ᶜc4)) etaFifth

      apply le_trans (y := qr[101,1]*ᶜcap*ᶜ(cap*ᶜcap*ᶜ(cap*ᶜcap)))
      · exact convert_order plus
          (equiv_refl _)
          (polynomialIdentity 1 [cap]
            (((rc[100,1] *ₚ pv[0]) *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))) +ₚ ((((pv[0] *ₚ pv[0]) *ₚ pv[0]) *ₚ pv[0]) *ₚ pv[0]))
            ((rc[101,1] *ₚ pv[0]) *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0])))
            (by decide +kernel))
      · have row : (qr[101,1]*ᶜcap) ≤ᶜ one := le_trans
          (mul_le_mul_nonnegative (show zero ≤ᶜ qr[101,1] by rat_order) capSmall) (by
            apply le_trans (y := qr[101,1000])
            · exact convert_order (le_refl qr[101,1000])
                (polynomialIdentity 0 []
                  rc[101,1000]
                  (rc[101,1] *ₚ rc[1,1000])
                  (by decide +kernel))
                (equiv_refl _)
            · rat_order)
        exact convert_order (mul_le_mul_nonnegative_right c4Nonneg row)
            (equiv_refl _)
            (polynomialIdentity 1 [cap]
              (rc[1,1] *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0])))
              ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))
              (by decide +kernel))
    have remain := add_le_add (add_le_add (le_refl (cap*ᶜs0*ᶜs0*ᶜF)) absorption)
      (add_le_add (le_refl (qr[10,1]*ᶜc4)) higher)
    have pay := add_le_add (add_le_add (le_refl (cap*ᶜs0*ᶜs0*ᶜF)) errBound) (le_refl eta)

    apply le_trans mult
    apply le_trans (y := cap*ᶜs0*ᶜs0*ᶜF+ᶜ(qr[3,1]*ᶜ(cap*ᶜcap)*ᶜL+ᶜqr[9,1]*ᶜcap*ᶜL*ᶜL)+ᶜ
      (qr[10,1]*ᶜ(cap*ᶜcap*ᶜ(cap*ᶜcap))+ᶜ(qr[100,1]*ᶜcap*ᶜ(cap*ᶜcap*ᶜ(cap*ᶜcap))+ᶜeta)))
    · exact convert_order pay
        (equiv_refl _)
        (polynomialIdentity 5 [cap, s0, F, L, eta]
          (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ (((((rc[3,1] *ₚ (pv[0] *ₚ pv[0])) *ₚ pv[3]) +ₚ (((rc[9,1] *ₚ pv[0]) *ₚ pv[3]) *ₚ pv[3])) +ₚ (rc[10,1] *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0])))) +ₚ ((rc[100,1] *ₚ pv[0]) *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))))) +ₚ pv[4])
          (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ (((rc[3,1] *ₚ (pv[0] *ₚ pv[0])) *ₚ pv[3]) +ₚ (((rc[9,1] *ₚ pv[0]) *ₚ pv[3]) *ₚ pv[3]))) +ₚ ((rc[10,1] *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))) +ₚ (((rc[100,1] *ₚ pv[0]) *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))) +ₚ pv[4])))
          (by decide +kernel))
    · exact convert_order remain
        (equiv_refl _)
        (polynomialIdentity 4 [cap, s0, F, L]
          (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ (pv[0] *ₚ pv[3])) +ₚ ((rc[10,1] *ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))) +ₚ ((pv[0] *ₚ pv[0]) *ₚ (pv[0] *ₚ pv[0]))))
          (((((pv[0] *ₚ pv[1]) *ₚ pv[1]) *ₚ pv[2]) +ₚ ((((rc[11,1] *ₚ pv[0]) *ₚ pv[0]) *ₚ pv[0]) *ₚ pv[0])) +ₚ (pv[0] *ₚ pv[3]))
          (by decide +kernel))

/-- The nonnegative rational masses are embedded in constructed reals
only for the analytic inequalities. The proposals retain their exact
finite ticket laws. -/
def readMass (q : QProb) : ConstructiveReal := ofSignedRatio q.toSignedRatio

theorem readMass_equiv {p q : QProb} (same : QProb.Equiv p q) :
    Equiv (readMass p) (readMass q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

theorem readMass_le {p q : QProb} (order : QProb.LE p q) : readMass p ≤ᶜ readMass q :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

theorem readMass_nonnegative (p : QProb) : zero ≤ᶜ readMass p := readMass_le (QProb.zero_le _)

theorem readMass_add (p q : QProb) : Equiv (readMass (QProb.add p q)) (readMass p+ᶜreadMass q) := by
  simp only [readMass,QProb.toSignedRatio_add]
  exact equiv_symm (ofSignedRatio_add _ _)

theorem readMass_mul (p q : QProb) : Equiv (readMass (QProb.mul p q)) (readMass p*ᶜreadMass q) := by
  simp only [readMass,QProb.toSignedRatio_mul]
  exact equiv_symm (ofSignedRatio_mul _ _)

theorem readMass_scale (k : Nat) (q : QProb) :
    Equiv (readMass (QProb.scale k q)) (readMass (QProb.ofNat k)*ᶜreadMass q) := by
  refine equiv_trans (readMass_equiv ?_) (readMass_mul (QProb.ofNat k) q)
  simp only [QProb.Equiv,QProb.scale,QProb.mul,QProb.ofNat,Nat.one_mul]

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
