import Thesis.Probability.Distros.SharedSeedFixedRateSecant

/-!
# Summing the tail entropy discrepancies

The two-sided discrepancy budget has a positive charge of at most
twice the tail rejection and a negative charge of at most the tail
rejection. The positive secant is at most 12/5, and the negative
secant costs at most one. These give the uniform six-rejection charge.
Parity residuals may be smaller than half a cell, so their reference
score is dropped and is never subjected to that half-cell argument.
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

private abbrev natValue (n : Nat) : ConstructiveReal := readMass (QProb.ofNat n)

private theorem read_nat_mono {a b : Nat} (ordered : a ≤ b) :
    natValue a ≤ᶜ natValue b := by
  apply readMass_le
  change a*1 ≤ b*1
  simpa only [Nat.mul_one] using ordered

private theorem read_nat_sum (xs : List A) (f : A → Nat) :
    Equiv (listSum (xs.map (fun x => natValue (f x)))) (natValue (xs.map f).sum) := by
  induction xs with
  | nil => exact equiv_refl _
  | cons x tail ih =>
    change Equiv (natValue (f x)+ᶜ listSum (tail.map (fun x => natValue (f x))))
      (natValue (f x + (tail.map f).sum))
    refine equiv_trans (add_congr (equiv_refl _) ih) (equiv_trans
      (equiv_symm (readMass_add (QProb.ofNat (f x)) (QProb.ofNat (tail.map f).sum)))
      (readMass_equiv ?_))
    simp only [QProb.Equiv,QProb.ofNat,QProb.add,Nat.mul_one]

private theorem read_nat_product (a b : Nat) :
    Equiv (natValue (a*b)) (natValue a *ᶜ natValue b) :=
  equiv_trans (readMass_equiv (by simp only [QProb.Equiv,QProb.ofNat,QProb.mul,Nat.mul_one]))
    (readMass_mul (QProb.ofNat a) (QProb.ofNat b))

private theorem sum_scale (xs : List A) (factor : ConstructiveReal) (f : A → Nat) :
    Equiv (listSum (xs.map (fun x => factor*ᶜnatValue (f x)))) (factor*ᶜnatValue (xs.map f).sum) := by
  refine equiv_trans ?_ (mul_congr (equiv_refl factor) (read_nat_sum xs f))
  simpa only [List.map_map,Function.comp_def] using
    equiv_symm (mul_listSum factor (xs.map (fun x => natValue (f x))))

set_option maxHeartbeats 550000 in
private theorem score_transfer_cell (base b q : Nat) (basePos : 0 < base) (outside : Bool)
    (bCap : b ≤ base) (qCap : q ≤ 6*base) (half : outside = true → base ≤ 2*b) :
    massScoreNats base q basePos ≤ᶜ
      ((if outside then massScoreNats base b basePos else zero)+ᶜ
        qr[12,5]*ᶜnatValue (q-b)+ᶜnatValue (b-q)) := by
  let Q := massScoreNats base q basePos
  let B := massScoreNats base b basePos
  let over := qr[12,5]*ᶜ natValue (q-b)
  let under := natValue (b-q)
  let ref := if outside then B else zero
  by_cases order : b ≤ q
  · have step := massScoreNats_overload base b q basePos bCap order qCap
    have capChange : B ≤ᶜ ref := by
      cases outside
      · exact massScoreNats_nonpositive base b basePos bCap
      · exact le_refl _
    have lift := add_le_add (add_le_add step capChange) (readMass_nonnegative (QProb.ofNat (b-q)))
    exact (le_congr
      (polynomialIdentity 2 [Q,B] ((pv[0]-ₚpv[1])+ₚpv[1]+ₚrc[0,1]) pv[0] (by decide +kernel))
      (polynomialIdentity 3 [over,ref,under]
        (pv[0]+ₚpv[1]+ₚpv[2]) (pv[1]+ₚpv[0]+ₚpv[2]) (by decide +kernel))).mp lift
  · have down := Nat.le_of_not_ge order
    have safe : Q ≤ᶜ (ref+ᶜunder) := by
      cases outside
      · exact le_trans (massScoreNats_nonpositive base q basePos (Nat.le_trans down bCap))
          (le_trans (readMass_nonnegative (QProb.ofNat (b-q)))
            ((le_congr (equiv_refl under) (zero_add under)).mpr (le_refl under)))
      · exact massScoreNats_underload base b q basePos (half rfl) down
    have over0 := mul_nonnegative
      (show zero ≤ᶜ qr[12,5] by apply (ofSignedRatio_le_iff _ _).mpr; decide +kernel)
      (readMass_nonnegative (QProb.ofNat (q-b)))
    exact (le_congr (add_zero _) (polynomialIdentity 3 [ref,under,over]
      (pv[0]+ₚpv[1]+ₚpv[2]) (pv[0]+ₚpv[2]+ₚpv[1]) (by decide +kernel))).mp
      (add_le_add safe over0)

set_option maxHeartbeats 600000 in
/-- The selected readout's total relative score is bounded by the
outside residual scores plus six tail-rejection masses. The argument
uses only eventwise caps and the two aggregate discrepancy budgets. -/
theorem modal_scores_le_residual (cells : List A) (outside : A → Bool)
    (base R : Nat) (basePos : 0 < base) (q b : A → Nat)
    (capped : ∀ x ∈ cells, b x ≤ base ∧ q x ≤ 6*base)
    (half : ∀ x ∈ cells, outside x = true → base ≤ 2*b x)
    (over : (cells.map (fun x => q x-b x)).sum ≤ 2*R)
    (under : (cells.map (fun x => b x-q x)).sum ≤ R) :
    listSum (cells.map (fun x => massScoreNats base (q x) basePos)) ≤ᶜ
      (listSum (cells.map (fun x => if outside x then massScoreNats base (b x) basePos else zero)) +ᶜ
        qr[6,1]*ᶜnatValue R) := by
  let residual := fun x => if outside x then massScoreNats base (b x) basePos else zero
  let up := fun x => qr[12,5]*ᶜnatValue (q x-b x)
  let down := fun x => natValue (b x-q x)
  let result := listSum (cells.map residual)
  let U := natValue (cells.map (fun x => q x-b x)).sum
  let D := natValue (cells.map (fun x => b x-q x)).sum
  let r := natValue R
  let f := qr[12,5]
  have pointwise := listSum_map_mono cells (fun x => massScoreNats base (q x) basePos)
    (fun x => residual x+ᶜup x+ᶜdown x) (fun x seen =>
      score_transfer_cell base (b x) (q x) basePos (outside x)
        (capped x seen).1 (capped x seen).2 (half x seen))
  have split := equiv_trans (listSum_map_add cells (fun x => residual x+ᶜup x) down)
    (add_congr (equiv_trans (listSum_map_add cells residual up) (add_congr (equiv_refl result)
      (sum_scale cells f (fun x => q x-b x)))) (read_nat_sum cells (fun x => b x-q x)))
  have f0 : zero ≤ᶜ f := by apply (ofSignedRatio_le_iff _ _).mpr; decide +kernel
  have upBound : (f*ᶜU) ≤ᶜ (f*ᶜ(qr[2,1]*ᶜr)) :=
    (le_congr (equiv_refl _) (mul_congr (equiv_refl f) (read_nat_product 2 R))).mp
      (mul_le_mul_nonnegative f0 (read_nat_mono over))
  have downBound : D ≤ᶜ r := read_nat_mono under
  have small := add_le_add upBound downBound
  have coefficient : qr[29,5] ≤ᶜ qr[6,1] := by
    apply (ofSignedRatio_le_iff _ _).mpr
    decide +kernel
  have pay : (f*ᶜU+ᶜD) ≤ᶜ (qr[6,1]*ᶜr) := le_trans
    ((le_congr (equiv_refl _) (polynomialIdentity 1 [r]
      (rc[12,5]*ₚ(rc[2,1]*ₚpv[0])+ₚpv[0]) (rc[29,5]*ₚpv[0]) (by decide +kernel))).mp small)
    (mul_le_mul_nonnegative_right (readMass_nonnegative (QProb.ofNat R)) coefficient)
  have joined := (le_congr (equiv_refl _)
    (equiv_trans split (add_assoc result (f*ᶜU) D))).mp pointwise
  exact le_trans joined (add_le_add (le_refl result) pay)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
