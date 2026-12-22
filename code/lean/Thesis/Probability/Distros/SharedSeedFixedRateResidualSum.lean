import Thesis.Probability.Distros.SharedSeedFixedRateSecant

/-!
# Sum recovered outside mass before dividing by the cell cap

Each residual cell contributes the negative of its missing mass, plus
a quadratic allowance. The sum of the allowances is at most the
square of the total missing mass. This is the source of the positive
outside-mass contribution in the entropy bound.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

private abbrev natValue (n : Nat) : ConstructiveReal := readMass (QProb.ofNat n)

private theorem add_tickets (a b : Nat) :
    Equiv (natValue (a+b)) (natValue a+ᶜnatValue b) :=
  equiv_trans (readMass_equiv (by simp only [QProb.Equiv,QProb.ofNat,QProb.add,Nat.mul_one]))
    (readMass_add (QProb.ofNat a) (QProb.ofNat b))

private theorem sum_square_allowance (cap u v : ConstructiveReal) (u0 : zero ≤ᶜ u)
    (v0 : zero ≤ᶜ v) :
    (u*ᶜu-ᶜcap*ᶜu+ᶜ(v*ᶜv-ᶜcap*ᶜv)) ≤ᶜ ((u+ᶜv)*ᶜ(u+ᶜv)-ᶜcap*ᶜ(u+ᶜv)) := by
  let old := u*ᶜu-ᶜcap*ᶜu+ᶜ(v*ᶜv-ᶜcap*ᶜv)
  have pay := mul_nonnegative (mul_nonnegative (readMass_nonnegative (QProb.ofNat 2)) u0) v0
  exact (le_congr (add_zero old)
    (polynomialIdentity 3 [cap,u,v]
      (pv[1]*ₚpv[1]-ₚpv[0]*ₚpv[1]+ₚ(pv[2]*ₚpv[2]-ₚpv[0]*ₚpv[2])+ₚrc[2,1]*ₚpv[1]*ₚpv[2])
      ((pv[1]+ₚpv[2])*ₚ(pv[1]+ₚpv[2])-ₚpv[0]*ₚ(pv[1]+ₚpv[2])) (by decide +kernel))).mp
      (add_le_add (le_refl old) pay)

set_option maxHeartbeats 550000 in
/-- The selected component's total outside accepted mass, expressed
in tickets, supplies the first-order recovered entropy term. -/
theorem residual_scores_quadratic (base : Nat) (positive : 0 < base)
    (cells : List A) (residual : A → Nat) (bounded : ∀ x ∈ cells, residual x ≤ base) :
    let cap := natValue base
    let used := natValue ((cells.map (fun x => base-residual x)).sum)
    (cap*ᶜlistSum (cells.map (fun x => massScoreNats base (residual x) positive))) ≤ᶜ
      (used*ᶜused-ᶜcap*ᶜused) := by
  induction cells with
  | nil =>
    change (natValue base*ᶜzero) ≤ᶜ (zero*ᶜzero-ᶜnatValue base*ᶜzero)
    exact (le_congr (mul_zero _) (polynomialIdentity 1 [natValue base]
      (rc[0,1]*ₚrc[0,1]-ₚpv[0]*ₚrc[0,1]) rc[0,1] (by decide +kernel))).mpr (le_refl _)
  | cons x tail ih =>
    let c := natValue base
    let u := natValue (base-residual x)
    let v := natValue ((tail.map (fun y => base-residual y)).sum)
    let f := massScoreNats base (residual x) positive
    let g := listSum (tail.map (fun y => massScoreNats base (residual y) positive))
    let used := natValue ((x::tail).map (fun y => base-residual y)).sum
    have head := massScoreNats_residual base (residual x) positive (bounded x List.mem_cons_self)
    have rest := ih (fun y h => bounded y (List.mem_cons_of_mem _ h))
    have step := add_le_add head rest
    have merge : Equiv used (u+ᶜv) := add_tickets (base-residual x) ((tail.map (fun y => base-residual y)).sum)
    change (c*ᶜ(f+ᶜg)) ≤ᶜ (used*ᶜused-ᶜc*ᶜused)
    exact le_trans ((le_congr (equiv_symm (mul_add _ _ _)) (equiv_refl _)).mp step)
      ((le_congr (equiv_refl _) (add_congr (mul_congr (equiv_symm merge) (equiv_symm merge))
        (neg_congr (mul_congr (equiv_refl _) (equiv_symm merge))))).mp
        (sum_square_allowance c u v (readMass_nonnegative _) (readMass_nonnegative _)))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
