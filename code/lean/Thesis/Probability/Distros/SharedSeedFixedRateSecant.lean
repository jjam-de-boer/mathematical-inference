import Thesis.Probability.Distros.SharedSeedFixedRateScore
import Thesis.Probability.Distros.SharedSeedFixedRateTangent

/-!
# A one-sided secant for residual mass perturbations

An overload at a cell can move from any residual mass up to the modal
cap. Using the chord from the residual mass to the cap and applying it
again at the reference mass retains the negative score at the residual
point. This yields the uniform slope 12/5 in nats at the six-cell cap.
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

private theorem nat_sub {a b : Nat} (ordered : b ≤ a) :
    Equiv (natValue (a-b)) (natValue a -ᶜ natValue b) := by
  apply equiv_trans ?_ (ofSignedRatio_sub _ _ |> equiv_symm)
  apply (ofSignedRatio_equiv_iff _ _).mpr
  simp only [SignedRatio.Equiv,SignedRatio.sub,SignedRatio.add,SignedRatio.neg,
    QProb.ofNat,QProb.toSignedRatio,Nat.mul_one,Int.natCast_one,Int.mul_one,Int.natCast_sub ordered]
  rfl

private theorem nat_mul (a b : Nat) :
    Equiv (natValue (a*b)) (natValue a *ᶜnatValue b) := by
  apply equiv_trans ?_ (readMass_mul (QProb.ofNat a) (QProb.ofNat b))
  apply readMass_equiv
  simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.mul_one]

private theorem nat_nonnegative (n : Nat) : zero ≤ᶜ natValue n :=
  readMass_nonnegative _

private theorem nat_scale_score (x : ExactLog) (n : Nat) :
    Equiv ((ExactLog.scaleNat n x).interpret *ᶜ lnTwo)
      (natValue n *ᶜ (x.interpret *ᶜ lnTwo)) := by
  exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_scaleNat n x)
    (ConstructiveReal.scaleNat_mul n x.interpret)) (equiv_refl _)) (mul_assoc _ _ _)

/-- The relative score is expressed in nats but retains the common ticket
scale. Division by that scale comes after summing the residual ledger. -/
def massScoreNats (base w : Nat) (basePos : 0 < base) : ConstructiveReal :=
  (massScore base w basePos).interpret *ᶜ lnTwo

private theorem lnTwo_nonnegative : zero ≤ᶜ lnTwo :=
  le_trans (readMass_nonnegative (⟨2,3,by decide⟩ : QProb)) lnTwo_certified.1

theorem massScoreNats_chord (base lo x hi : Nat) (basePos : 0 < base)
    (lower : lo ≤ x) (upper : x ≤ hi) :
    (natValue (hi-lo) *ᶜ massScoreNats base x basePos) ≤ᶜ
      (natValue (hi-x) *ᶜ massScoreNats base lo basePos +ᶜ
        natValue (x-lo) *ᶜ massScoreNats base hi basePos) := by
  let v := fun w => massScore base w basePos
  have bound := mul_le_mul_nonnegative_right lnTwo_nonnegative
    (ExactLog.interpret_mono (massScore_chord base basePos lo x hi lower upper))
  have lhs := nat_scale_score (v x) (hi-lo)
  have rhs := equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl lnTwo))
    (equiv_trans (add_mul _ _ lnTwo) (add_congr
      (nat_scale_score (v lo) (hi-x)) (nat_scale_score (v hi) (x-lo))))
  exact (le_congr lhs rhs).mp bound

theorem massScoreNats_base (base : Nat) (basePos : 0 < base) :
    Equiv (massScoreNats base base basePos) zero := by
  have same := ExactLog.equiv_trans (massScore_eq_excess base base basePos (Nat.le_refl base))
    (by rw [Nat.sub_self]; exact Thesis.Probability.ExactLog.excessScore_zero base basePos)
  exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_congr same)
    (ExactLog.interpret_ofSignedRatio SignedRatio.zero)) (equiv_refl _)) (zero_mul _)

private theorem score_six (base : Nat) (positive : 0 < base) :
    (massScoreNats base (6*base) positive) ≤ᶜ (qr[12,1] *ᶜ natValue base) := by
  have live : 0 < 6*base := Nat.mul_pos (by decide) positive
  have logs : ExactLog.Equiv (ExactLog.log ⟨6*base,base,live,positive⟩)
      (ExactLog.log (PositiveRatio.ofNat 6 (by decide))) := by
    apply (ExactLog.log_equiv_log_iff _ _).mpr
    change (6*base)*1 = 6*base
    rw [Nat.mul_one]
  have eval := equiv_trans (nat_scale_score (ExactLog.log ⟨6*base,base,live,positive⟩) (6*base))
    (mul_congr (nat_mul 6 base) (mul_congr (ExactLog.interpret_congr logs) (equiv_refl lnTwo)))
  have read : Equiv (massScoreNats base (6*base) positive)
      ((qr[6,1]*ᶜnatValue base)*ᶜlogNats (PositiveRatio.ofNat 6 (by decide))) := by
    rw [massScoreNats, massScore, dif_pos live]
    exact eval
  apply (le_congr read (equiv_refl _)).mpr
  exact (le_congr (equiv_refl _) (polynomialIdentity 1 [natValue base]
    ((rc[6,1]*ₚpv[0])*ₚrc[2,1]) (rc[12,1]*ₚpv[0]) (by decide +kernel))).mp
      (mul_le_mul_nonnegative
        ((le_congr (equiv_refl _) (nat_mul 6 base)).mp (nat_nonnegative (6*base))) logSix_le_two)

set_option maxHeartbeats 600000 in
private theorem chord_secant_from_base (D E J F Q U : ConstructiveReal)
    (E0 : zero ≤ᶜ E) (J0 : zero ≤ᶜ J)
    (above : D*ᶜQ ≤ᶜ ((D-ᶜE)*ᶜF+ᶜE*ᶜU))
    (anchor : zero ≤ᶜ (J*ᶜF+ᶜ(D-ᶜJ)*ᶜU)) :
    (D*ᶜ(J*ᶜ(Q-ᶜF))) ≤ᶜ (D*ᶜ(E*ᶜU)) := by
  let padding := neg (D*ᶜ(J*ᶜF))
  -- Add the nonnegative payment from the anchor on the upper side.
  have extra : zero ≤ᶜ (E*ᶜ(J*ᶜF+ᶜ(D-ᶜJ)*ᶜU)) :=
    (le_congr (mul_zero E) (equiv_refl _)).mp (mul_le_mul_nonnegative E0 anchor)
  have payment := add_le_add (mul_le_mul_nonnegative J0 above) extra
  have expanded := add_le_add payment (le_refl padding)
  exact (le_congr
    (polynomialIdentity 6 [D,E,J,F,Q,U]
      (pv[2]*ₚ(pv[0]*ₚpv[4]) +ₚ rc[0,1] +ₚ .neg (pv[0]*ₚ(pv[2]*ₚpv[3])))
      (pv[0]*ₚ(pv[2]*ₚ(pv[4]-ₚpv[3]))) (by decide +kernel))
    (polynomialIdentity 6 [D,E,J,F,Q,U]
      (pv[2]*ₚ((pv[0]-ₚpv[1])*ₚpv[3]+ₚpv[1]*ₚpv[5]) +ₚ
        pv[1]*ₚ(pv[2]*ₚpv[3]+ₚ(pv[0]-ₚpv[2])*ₚpv[5]) +ₚ .neg (pv[0]*ₚ(pv[2]*ₚpv[3])))
      (pv[0]*ₚ(pv[1]*ₚpv[5])) (by decide +kernel))).mp expanded

set_option maxHeartbeats 650000 in
/-- At an overloaded cell, the relative score grows by at most twelve
fifths of the discrepancy in ticket units. The anchor residual can
be zero, and the upper point can attain the six-cell cap. -/
theorem massScoreNats_overload (base b q : Nat) (positive : 0 < base)
    (bBase : b ≤ base) (bq : b ≤ q) (cap : q ≤ 6*base) :
    (massScoreNats base q positive -ᶜ massScoreNats base b positive) ≤ᶜ
      (qr[12,5] *ᶜ natValue (q-b)) := by
  let top := 6*base
  let D := natValue (top-b)
  let E := natValue (q-b)
  let J := natValue (top-base)
  let F := massScoreNats base b positive
  let Q := massScoreNats base q positive
  let U := massScoreNats base top positive
  have dpos : 0 < top-b := by omega
  have jpos : 0 < top-base := by omega
  have a : top-q = (top-b)-(q-b) := by omega
  have bdiff : base-b = (top-b)-(top-base) := by omega
  have chord := massScoreNats_chord base b q top positive bq cap
  have upper : (D*ᶜQ) ≤ᶜ ((D-ᶜE)*ᶜF+ᶜE*ᶜU) := by
    rw [a] at chord
    exact (le_congr (equiv_refl _) (add_congr
      (mul_congr (nat_sub (by omega)) (equiv_refl F)) (equiv_refl _))).mp chord
  have anchor := massScoreNats_chord base b base top positive bBase (by omega)
  have anchor' : zero ≤ᶜ (J*ᶜF+ᶜ(D-ᶜJ)*ᶜU) := by
    rw [bdiff] at anchor
    exact (le_congr (equiv_trans (mul_congr (equiv_refl D) (massScoreNats_base base positive))
      (mul_zero _)) (add_congr (equiv_refl _) (mul_congr (nat_sub (by omega)) (equiv_refl U)))).mp anchor
  have enlarged := chord_secant_from_base D E J F Q U
    (nat_nonnegative (q-b)) (nat_nonnegative (top-base)) upper anchor'
  have removeTop := (mul_le_mul_positive_iff D (PositiveRatio.ofNat (top-b) dpos)
    (le_refl _) _ _).mp enlarged
  have tail := le_trans removeTop (mul_le_mul_nonnegative (nat_nonnegative (q-b)) (score_six base positive))
  have Jfive : Equiv J (qr[5,1]*ᶜnatValue base) := by
    change Equiv (natValue (top-base)) _
    rw [show top-base = 5*base by omega]
    exact nat_mul 5 base
  apply (mul_le_mul_positive_iff J (PositiveRatio.ofNat (top-base) jpos)
    (le_refl _) _ _).mp
  exact (le_congr (equiv_refl _) (equiv_symm (equiv_trans
    (mul_congr Jfive (equiv_refl _))
    (polynomialIdentity 2 [natValue base,E]
      ((rc[5,1]*ₚpv[0])*ₚ(rc[12,5]*ₚpv[1]))
      (pv[1]*ₚ(rc[12,1]*ₚpv[0])) (by decide +kernel))))).mp tail

/-- A zero numerator has score zero even when its reference is positive. -/
theorem massScoreNats_zero (base : Nat) (basePos : 0 < base) :
    Equiv (massScoreNats base 0 basePos) zero := by
  simp only [massScoreNats,massScore,Nat.lt_irrefl]
  exact equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero)
    (equiv_refl _)) (zero_mul _)

private theorem score_scaled_log (base w : Nat) (basePos : 0 < base) (live : 0 < w) :
    Equiv (massScoreNats base w basePos)
      (natValue w *ᶜ logNats ⟨w,base,live,basePos⟩) := by
  rw [massScoreNats,massScore,dif_pos live]
  exact nat_scale_score _ _

/-- At or below the reference cap, the signed score is nonpositive. -/
theorem massScoreNats_nonpositive (base q : Nat) (basePos : 0 < base)
    (bound : q ≤ base) : massScoreNats base q basePos ≤ᶜ zero := by
  by_cases live : 0 < q
  · have step := logNats_mono (a := ⟨q,base,live,basePos⟩) (b := PositiveRatio.one) (by
      change q*1 ≤ 1*base
      simpa only [Nat.mul_one,Nat.one_mul] using bound)
    have logOne : Equiv (logNats PositiveRatio.one) zero :=
      equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero)
        (equiv_refl _)) (zero_mul _)
    have slope := (le_congr (equiv_refl _) logOne).mp step
    exact (le_congr (equiv_symm (score_scaled_log base q basePos live)) (mul_zero _)).mp
      (mul_le_mul_nonnegative (nat_nonnegative q) slope)
  · have null : q = 0 := by omega
    subst q
    exact (le_congr (massScoreNats_zero base basePos) (equiv_refl _)).mpr (le_refl _)

/-- Away from the parity block the residual is at least half the cell
cap. A decrease from such a residual can increase the signed score
by at most one nat per displaced ticket, including a drop to zero. -/
theorem massScoreNats_underload (base b q : Nat) (basePos : 0 < base)
    (half : base ≤ 2*b) (qb : q ≤ b) :
    massScoreNats base q basePos ≤ᶜ
      (massScoreNats base b basePos +ᶜ natValue (b-q)) := by
  have bPos : 0 < b := by omega
  let L := logNats ⟨b,base,bPos,basePos⟩
  let B := natValue b
  let Q := natValue q
  have anchor := score_scaled_log base b basePos bPos
  have lower : neg one ≤ᶜ L := by
    have order : PositiveRatio.LE ⟨1,2,by decide,by decide⟩ ⟨b,base,bPos,basePos⟩ := by
      change 1*base ≤ b*2
      omega
    have halfLog : Equiv (logNats ⟨1,2,by decide,by decide⟩) (neg lnTwo) := by
      have e : ExactLog.Equiv (ExactLog.log ⟨1,2,by decide,by decide⟩)
          (ExactLog.ofSignedRatio ⟨-1,1,by decide⟩) := by decide +kernel
      exact equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_congr e)
        (ExactLog.interpret_ofSignedRatio _)) (equiv_refl _))
        (polynomialIdentity 1 [lnTwo] ((rc[0,1]-ₚrc[1,1])*ₚpv[0]) (.neg pv[0]) (by decide +kernel))
    exact le_trans ((neg_le_neg_iff _ _).mpr (le_trans lnTwo_certified.2 (by
      apply (ofSignedRatio_le_iff _ _).mpr
      decide +kernel))) ((le_congr halfLog (equiv_refl L)).mp (logNats_mono order))
  have baseQ : massScoreNats base q basePos ≤ᶜ (Q*ᶜL) := by
    by_cases qPos : 0 < q
    · exact (le_congr (equiv_symm (score_scaled_log base q basePos qPos)) (equiv_refl _)).mp
        (mul_le_mul_nonnegative (nat_nonnegative q)
          (logNats_mono (a := ⟨q,base,qPos,basePos⟩) (b := ⟨b,base,bPos,basePos⟩)
            (Nat.mul_le_mul_right _ qb)))
    · have null : q = 0 := by omega
      subst q
      exact (le_congr (massScoreNats_zero base basePos) (zero_mul _)).mpr (le_refl _)
  have D0 : zero ≤ᶜ (B-ᶜQ) :=
    (le_congr (equiv_refl _) (nat_sub qb)).mp (nat_nonnegative (b-q))
  have pay := mul_le_mul_nonnegative D0 lower
  have lifted := add_le_add pay (le_refl (Q*ᶜL+ᶜ(B-ᶜQ)))
  have rearranged : (Q*ᶜL) ≤ᶜ (B*ᶜL+ᶜ(B-ᶜQ)) :=
    (le_congr
      (polynomialIdentity 3 [B,Q,L]
        ((pv[0]-ₚpv[1])*ₚ (.neg rc[1,1]) +ₚ (pv[1]*ₚpv[2]+ₚ(pv[0]-ₚpv[1])))
        (pv[1]*ₚpv[2]) (by decide +kernel))
      (polynomialIdentity 3 [B,Q,L]
        ((pv[0]-ₚpv[1])*ₚpv[2] +ₚ (pv[1]*ₚpv[2]+ₚ(pv[0]-ₚpv[1])))
        (pv[0]*ₚpv[2]+ₚ(pv[0]-ₚpv[1])) (by decide +kernel))).mp lifted
  exact le_trans baseQ ((le_congr (equiv_refl _) (add_congr
    (equiv_symm anchor) (equiv_symm (nat_sub qb)))).mp rearranged)

/-- The residual score carries back the mass removed by the selected
label. Multiplying both sides by the cell numerator avoids dividing
by an arbitrary real. The charged second-order error is the square
of the removed mass, and this includes the entirely depleted cell. -/
theorem massScoreNats_residual (base b : Nat) (basePos : 0 < base) (bounded : b ≤ base) :
    let cap := natValue base
    let used := natValue (base-b)
    (cap*ᶜmassScoreNats base b basePos) ≤ᶜ (used*ᶜused-ᶜcap*ᶜused) := by
  intro cap used
  by_cases live : 0 < b
  · let Q : QProb := ⟨b,base,basePos⟩
    let q := readMass Q
    let h := logNats ⟨b,base,live,basePos⟩
    let B := natValue b
    have right := massLogRatio_tangent QProb.one Q (by decide) bounded (by decide) live
    have logOne : Equiv (logNats (positiveMass QProb.one (by decide))) zero :=
      equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero)
        (equiv_refl _)) (zero_mul _)
    have negative : (one-ᶜq) ≤ᶜ (neg h) :=
      (le_congr (equiv_refl _) (equiv_trans
        (mul_congr (equiv_refl one) (add_congr logOne (equiv_refl (neg h))))
        (equiv_trans (one_mul _) (zero_add _)))).mp right
    have upper : h ≤ᶜ (q-ᶜone) := by
      apply (neg_le_neg_iff _ _).mp
      exact (le_congr
        (polynomialIdentity 1 [q] (rc[1,1]-ₚpv[0]) (.neg (pv[0]-ₚrc[1,1]))
          (by decide +kernel)) (equiv_refl _)).mp negative
    have actual := mul_le_mul_nonnegative (nat_nonnegative base)
      (mul_le_mul_nonnegative (nat_nonnegative b) upper)
    have normalize : Equiv (cap*ᶜq) B := by
      refine equiv_trans (equiv_symm (readMass_mul (QProb.ofNat base) Q)) (readMass_equiv ?_)
      change (base*b)*1 = b*(1*base)
      simp only [Nat.mul_one,Nat.mul_comm]
    have distribute : Equiv (cap*ᶜ(B*ᶜ(q-ᶜone))) (B*ᶜ(cap*ᶜq-ᶜcap)) :=
      polynomialIdentity 3 [cap,B,q] (pv[0]*ₚ(pv[1]*ₚ(pv[2]-ₚrc[1,1])))
        (pv[1]*ₚ(pv[0]*ₚpv[2]-ₚpv[0])) (by decide +kernel)
    have exactUsed := nat_sub bounded
    have charge : Equiv (B*ᶜ(B-ᶜcap)) (used*ᶜused-ᶜcap*ᶜused) :=
      equiv_trans (polynomialIdentity 2 [B,cap] (pv[0]*ₚ(pv[0]-ₚpv[1]))
        ((pv[1]-ₚpv[0])*ₚ(pv[1]-ₚpv[0])-ₚpv[1]*ₚ(pv[1]-ₚpv[0]))
        (by decide +kernel)) (add_congr
        (mul_congr (equiv_symm exactUsed) (equiv_symm exactUsed))
        (neg_congr (mul_congr (equiv_refl cap) (equiv_symm exactUsed))))
    exact (le_congr
      (mul_congr (equiv_refl cap) (equiv_symm (score_scaled_log base b basePos live)))
      (equiv_trans distribute (equiv_trans
        (mul_congr (equiv_refl B) (add_congr normalize (equiv_refl (neg cap)))) charge))).mp actual
  · have null : b = 0 := by omega
    subst b
    have lhs := equiv_trans (mul_congr (equiv_refl cap) (massScoreNats_zero base basePos))
      (mul_zero cap)
    have same : Equiv used cap := by change Equiv (natValue (base-0)) (natValue base); rw [Nat.sub_zero]; exact equiv_refl _
    have rhs := equiv_trans (add_congr (mul_congr same same) (neg_congr (mul_congr (equiv_refl cap) same)))
      (polynomialIdentity 1 [cap] (pv[0]*ₚpv[0]-ₚpv[0]*ₚpv[0]) rc[0,1] (by decide +kernel))
    exact (le_congr lhs rhs).mpr (le_refl _)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
