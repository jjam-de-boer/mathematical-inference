import Thesis.Probability.Distros.SharedSeedFixedRateTransfer

/-!
# The gate budget for a clique proposal

A Bernoulli coordinate with odds t uses denominator 1+t in its zero
mass. Expanding the independent vertex normalization leads to the
product of these factors. When total odds are at most one half, the
product stays below 1+s+2s². The reserved quadratic slack in the
clique witness's odds pays for this normalization.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProduct

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

private def budget (s : ConstructiveReal) : ConstructiveReal := one+ᶜs+ᶜqr[2,1]*ᶜs*ᶜs

private theorem budget_step (t s : ConstructiveReal)
    (t0 : zero ≤ᶜ t) (s0 : zero ≤ᶜ s) (half : s ≤ᶜ qr[1,2]) :
    ((one+ᶜt)*ᶜbudget s) ≤ᶜ budget (t+ᶜs) := by
  have two0 : zero ≤ᶜ qr[2,1] := readMass_nonnegative ⟨2,1,by decide⟩
  have tail : zero ≤ᶜ (qr[3,1]-ᶜqr[2,1]*ᶜs) := by
    apply (zero_le_sub_iff _ _).mpr
    have order := mul_le_mul_nonnegative two0 half
    exact le_trans order (by
      apply (le_congr
        (polynomialIdentity 0 [] (rc[2,1]*ₚrc[1,2]) rc[1,1] (by decide +kernel))
        (equiv_refl _)).mpr
      apply (ofSignedRatio_le_iff _ _).mpr
      decide +kernel)
  have increase := add_le_add (mul_nonnegative (mul_nonnegative t0 s0) tail)
    (mul_nonnegative (mul_nonnegative two0 t0) t0)
  apply (zero_le_sub_iff _ _).mp
  exact (le_congr (add_zero _) (polynomialIdentity 2 [t,s]
    ((pv[0]*ₚpv[1] )*ₚ(rc[3,1]-ₚrc[2,1]*ₚpv[1])+ₚrc[2,1]*ₚpv[0]*ₚpv[0])
    ((rc[1,1]+ₚ(pv[0]+ₚpv[1])+ₚrc[2,1]*ₚ(pv[0]+ₚpv[1])*ₚ(pv[0]+ₚpv[1]))-ₚ
      (rc[1,1]+ₚpv[0] )*ₚ(rc[1,1]+ₚpv[1]+ₚrc[2,1]*ₚpv[1]*ₚpv[1]))
    (by decide +kernel))).mp increase

private def totalOdds (n : Nat) (terms : Fin n → QProb) : QProb :=
  QProb.listSum ((List.finRange n).map terms)

private theorem odds_sum_last (n : Nat) (terms : Fin (n+1) → QProb) :
    QProb.Equiv (totalOdds (n+1) terms)
      (QProb.add (terms (Fin.last n)) (totalOdds n (fun i => terms i.castSucc))) := by
  unfold totalOdds
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  refine QProb.equiv_trans (QProb.listSum_append _ _) ?_
  simp only [List.map_cons,List.map_nil,QProb.listSum,Function.comp_def]
  exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_zero _)) (QProb.add_comm _ _)

/-- The product of vertex normalization factors is controlled by the
total odds. All odds are rational, including zero on vertices outside
the chosen clique. -/
theorem odds_normalizer_le_quadratic (n : Nat) (terms : Fin n → QProb)
    (half : QProb.LE (totalOdds n terms) ⟨1,2,by decide⟩) :
    readMass (qProduct n (fun i => QProb.add QProb.one (terms i))) ≤ᶜ
      budget (readMass (totalOdds n terms)) := by
  induction n with
  | zero =>
    exact (le_congr (equiv_refl _) (polynomialIdentity 0 []
      (rc[1,1]+ₚrc[0,1]+ₚrc[2,1]*ₚrc[0,1]*ₚrc[0,1]) rc[1,1] (by decide +kernel))).mpr (le_refl _)
  | succ n ih =>
    let t := terms (Fin.last n)
    let rest := fun i : Fin n => terms i.castSucc
    let s := totalOdds n rest
    let p := qProduct n (fun i => QProb.add QProb.one (rest i))
    have sum := odds_sum_last n terms
    have small : QProb.LE s ⟨1,2,by decide⟩ :=
      QProb.le_trans (QProb.le_add_right s t) (QProb.le_congr sum (QProb.equiv_refl _) half)
    have earlier :=  ih rest small
    have left := equiv_trans (readMass_mul (QProb.add QProb.one t) p)
      (mul_congr (readMass_add QProb.one t) (equiv_refl (readMass p)))
    have total := equiv_trans (readMass_equiv sum) (readMass_add t s)
    have right := add_congr (add_congr (equiv_refl one) total)
      (mul_congr (mul_congr (equiv_refl qr[2,1]) total) total)
    have factor0 : zero ≤ᶜ (one+ᶜreadMass t) := (le_congr (equiv_refl _)
      (readMass_add QProb.one t)).mp (readMass_nonnegative (QProb.add QProb.one t))
    exact (le_congr left right).mpr (le_trans (mul_le_mul_nonnegative factor0 earlier)
      (budget_step (readMass t) (readMass s) (readMass_nonnegative t)
        (readMass_nonnegative s) (readMass_le small)))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
