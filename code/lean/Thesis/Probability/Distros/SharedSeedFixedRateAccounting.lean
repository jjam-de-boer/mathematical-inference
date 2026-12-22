import Thesis.Probability.Distros.SharedSeedFixedRateEntropyUnits

/-!
# Entropy debits from outside coverage and tail rejection

A score bound above yields an entropy bound below. The sign reversal
comes from the exact score decomposition on the common denominator.
The outside contribution is recovered to first order, with only the
quadratic residual allowance and the tail rejection charged against it.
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

set_option maxHeartbeats 600000 in
private theorem entropy_missing_le_score (D h g tail H w S : ConstructiveReal)
    (D0 : zero ≤ᶜ D)
    (readout : (h+ᶜtail) ≤ᶜ H) (identity : Equiv (D*ᶜtail+ᶜS) (D*ᶜ(one-ᶜw)*ᶜg)) :
    (D*ᶜ(h+ᶜ(one-ᶜw)*ᶜg-ᶜH)) ≤ᶜ S := by
  let common := neg (D*ᶜtail+ᶜS)
  have read := mul_le_mul_nonnegative D0 readout
  have move := add_le_add read (le_refl common)
  have left : Equiv ((D*ᶜ(h+ᶜtail))+ᶜcommon) (D*ᶜh-ᶜS) :=
    polynomialIdentity 4 [D,h,tail,S]
      (pv[0]*ₚ(pv[1]+ₚpv[2])+ₚ .neg (pv[0]*ₚpv[2]+ₚpv[3]))
      (pv[0]*ₚpv[1]-ₚpv[3]) (by decide +kernel)
  have right : Equiv (D*ᶜH+ᶜcommon) (D*ᶜH-ᶜD*ᶜ(one-ᶜw)*ᶜg) :=
    add_congr (equiv_refl _) (neg_congr identity)
  have supplied := (le_congr left right).mp move
  let padding := neg (D*ᶜH)+ᶜD*ᶜ(one-ᶜw)*ᶜg+ᶜS
  have added := add_le_add supplied (le_refl padding)
  exact (le_congr
    (polynomialIdentity 6 [D,h,g,H,w,S]
      (pv[0]*ₚpv[1]-ₚpv[5]+ₚ(.neg (pv[0]*ₚpv[3])+ₚpv[0]*ₚ(rc[1,1]-ₚpv[4])*ₚpv[2]+ₚpv[5]))
      (pv[0]*ₚ(pv[1]+ₚ(rc[1,1]-ₚpv[4])*ₚpv[2]-ₚpv[3])) (by decide +kernel))
    (polynomialIdentity 5 [D,H,w,g,S]
      (pv[0]*ₚpv[1]-ₚpv[0]*ₚ(rc[1,1]-ₚpv[2])*ₚpv[3]+ₚ
        (.neg (pv[0]*ₚpv[1])+ₚpv[0]*ₚ(rc[1,1]-ₚpv[2])*ₚpv[3]+ₚpv[4]))
      pv[4] (by decide +kernel))).mp added

set_option maxHeartbeats 600000 in
/-- Combine entropy data processing with the exact score identity and
the two bounds on the sum of residual scores. Both normalization
factors are positive integer ticket counts. The conclusion compares
unconditional entropy in nats with an unconditional mass ledger. -/
theorem entropy_tail_accounting
    (den base : Nat) (denPos : 0 < den) (basePos : 0 < base)
    (h g tail H w S V : ConstructiveReal) (U R : Nat)
    (readout : (h+ᶜtail) ≤ᶜ H)
    (identity : Equiv (natValue den*ᶜtail+ᶜS) (natValue den*ᶜ(one-ᶜw)*ᶜg))
    (scoreBound : S ≤ᶜ (V+ᶜqr[6,1]*ᶜnatValue R))
    (recovered : (natValue base*ᶜV) ≤ᶜ
      (natValue U*ᶜnatValue U-ᶜnatValue base*ᶜnatValue U)) :
    let T := readMass ⟨U,den,denPos⟩
    let debt := readMass ⟨U*U,base*den,Nat.mul_pos basePos denPos⟩
    let rejection := readMass ⟨R,den,denPos⟩
    (h+ᶜ(one-ᶜw)*ᶜg+ᶜT-ᶜdebt-ᶜqr[6,1]*ᶜrejection) ≤ᶜ H := by
  intro T debt rejection
  let B := natValue base
  let D := natValue den
  let u := natValue U
  let r := natValue R
  let C := natValue (base*den)
  have B0 : zero ≤ᶜ B := readMass_nonnegative _
  have D0 : zero ≤ᶜ D := readMass_nonnegative _
  have Dcover := mul_le_mul_nonnegative B0
    (entropy_missing_le_score D h g tail H w S D0 readout identity)
  have score := mul_le_mul_nonnegative B0 scoreBound
  have upper := le_trans Dcover (le_trans score (le_trans
    ((le_congr (equiv_refl _) (mul_add _ _ _)).mp (le_refl _))
    (add_le_add recovered (le_refl (B*ᶜ(qr[6,1]*ᶜr))))))
  have count : Equiv C (B*ᶜD) :=
    equiv_trans (readMass_equiv (by simp only [QProb.Equiv,QProb.ofNat,QProb.mul,Nat.mul_one]))
      (readMass_mul (QProb.ofNat base) (QProb.ofNat den))
  have CT : Equiv (C*ᶜT) (B*ᶜu) := equiv_trans (mul_congr count (equiv_refl T))
    (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl B) (denominator_mul_mass ⟨U,den,denPos⟩)))
  have CR : Equiv (C*ᶜrejection) (B*ᶜr) := equiv_trans (mul_congr count (equiv_refl rejection))
    (equiv_trans (mul_assoc _ _ _) (mul_congr (equiv_refl B) (denominator_mul_mass ⟨R,den,denPos⟩)))
  have CD : Equiv (C*ᶜdebt) (u*ᶜu) :=
    equiv_trans (denominator_mul_mass ⟨U*U,base*den,Nat.mul_pos basePos denPos⟩)
      (equiv_trans (readMass_equiv (by simp only [QProb.Equiv,QProb.ofNat,QProb.mul,Nat.mul_one]))
        (readMass_mul (QProb.ofNat U) (QProb.ofNat U)))
  have upper' : (C*ᶜ(h+ᶜ(one-ᶜw)*ᶜg-ᶜH)) ≤ᶜ
      (C*ᶜdebt-ᶜC*ᶜT+ᶜqr[6,1]*ᶜ(C*ᶜrejection)) := by
    refine (le_congr (equiv_trans (equiv_symm (mul_assoc _ _ _))
      (mul_congr (equiv_symm count) (equiv_refl _))) ?_).mp upper
    exact equiv_trans (polynomialIdentity 3 [B,u,r]
      (pv[1]*ₚpv[1]-ₚpv[0]*ₚpv[1]+ₚpv[0]*ₚ(rc[6,1]*ₚpv[2]))
      (pv[1]*ₚpv[1]-ₚpv[0]*ₚpv[1]+ₚrc[6,1]*ₚ(pv[0]*ₚpv[2]))
      (by decide +kernel))
      (add_congr (add_congr (equiv_symm CD) (neg_congr (equiv_symm CT)))
        (mul_congr (equiv_refl _) (equiv_symm CR)))
  let positive := PositiveRatio.ofNat (base*den) (Nat.mul_pos basePos denPos)
  have lower : ofSignedRatio positive.toSignedRatio ≤ᶜ C := by
    change C ≤ᶜ C
    exact le_refl _
  have canceled := (mul_le_mul_positive_iff C positive lower _ _).mp
    ((le_congr (equiv_refl _) (polynomialIdentity 4 [C,debt,T,rejection]
      (pv[0]*ₚpv[1]-ₚpv[0]*ₚpv[2]+ₚrc[6,1]*ₚ(pv[0]*ₚpv[3]))
      (pv[0]*ₚ(pv[1]-ₚpv[2]+ₚrc[6,1]*ₚpv[3])) (by decide +kernel))).mp upper')
  let padding := H+ᶜT-ᶜdebt-ᶜqr[6,1]*ᶜrejection
  exact (le_congr
    (polynomialIdentity 7 [h,w,g,H,T,debt,rejection]
      (pv[0]+ₚ(rc[1,1]-ₚpv[1])*ₚpv[2]-ₚpv[3]+ₚ(pv[3]+ₚpv[4]-ₚpv[5]-ₚrc[6,1]*ₚpv[6]))
      (pv[0]+ₚ(rc[1,1]-ₚpv[1])*ₚpv[2]+ₚpv[4]-ₚpv[5]-ₚrc[6,1]*ₚpv[6]) (by decide +kernel))
    (polynomialIdentity 4 [debt,T,rejection,H]
      (pv[0]-ₚpv[1]+ₚrc[6,1]*ₚpv[2]+ₚ(pv[3]+ₚpv[1]-ₚpv[0]-ₚrc[6,1]*ₚpv[2]))
      pv[3] (by decide +kernel))).mp (add_le_add canceled (le_refl padding))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
