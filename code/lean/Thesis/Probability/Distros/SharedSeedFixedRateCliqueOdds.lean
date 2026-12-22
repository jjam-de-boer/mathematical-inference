import Thesis.Probability.Distros.SharedSeedFixedRateCliqueBudget

/-!
# Rational odds for the clique witness

The clique uses slightly less than the reference odds. The missing
quadratic part pays for independent vertex normalization and changes
the leading edge mass only at fourth order in the cell probability.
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

/-- The literal positive-denominator representation of s₀−2s₀².
The natural subtraction is exact because 4M is at least four. -/
def cliqueOdds : QProb :=
  let d := (referenceOdds graph).den
  ⟨d-2,d*d,Nat.mul_pos (referenceOdds graph).den_pos (referenceOdds graph).den_pos⟩

theorem cliqueOdds_le_reference : QProb.LE (cliqueOdds graph) (referenceOdds graph) := by
  let d := 4*anchorCount graph
  change (d-2)*d ≤ 1*(d*d)
  exact Nat.le_trans (Nat.mul_le_mul_right d (Nat.sub_le _ _)) (by rw [Nat.one_mul]; exact Nat.le_refl _)

theorem cliqueOdds_exact :
    let s0 := readMass (referenceOdds graph)
    Equiv (readMass (cliqueOdds graph)) (s0-ᶜqr[2,1]*ᶜ(s0*ᶜs0)) := by
  intro s0
  let d := (referenceOdds graph).den
  let dPos := (referenceOdds graph).den_pos
  let small := cliqueOdds graph
  let initial := referenceOdds graph
  let debit := QProb.scale 2 (QProb.mul initial initial)
  have two : 2 ≤ d := by
    have positive : 0 < 2 ^ parityFree graph := Nat.pow_pos (by decide)
    change 0 < anchorCount graph at positive
    change 2 ≤ 4*anchorCount graph
    omega
  have eq : QProb.Equiv (QProb.add small debit) initial := by
    refine QProb.equiv_trans (QProb.add_mk_same_den (d*d) (Nat.mul_pos dPos dPos) (d-2) 2) ?_
    change ((d-2)+2)*d = 1*(d*d)
    rw [Nat.sub_add_cancel two,Nat.one_mul]
  have val := equiv_trans (equiv_symm (readMass_add small debit)) (readMass_equiv eq)
  have squareValue : Equiv (readMass debit) (qr[2,1]*ᶜ(s0*ᶜs0)) :=
    equiv_trans (readMass_scale 2 (QProb.mul initial initial))
      (mul_congr (equiv_refl _) (readMass_mul initial initial))
  exact equiv_trans (polynomialIdentity 2 [readMass small,readMass debit]
    pv[0] (pv[0]+ₚpv[1]-ₚpv[1]) (by decide +kernel))
    (add_congr val (neg_congr squareValue))

/-- The clique odds and their square consume at most the baseline
odds budget. This is the comparison used before thinning the nominal
vertex product down to its exact parity mass. -/
theorem cliqueOdds_normalizer_budget :
    let s0 := readMass (referenceOdds graph)
    let s := readMass (cliqueOdds graph)
    (s+ᶜqr[2,1]*ᶜ(s*ᶜs)) ≤ᶜ s0 := by
  intro s0 s
  have square := square_le_square (readMass_nonnegative (cliqueOdds graph))
    (readMass_le (cliqueOdds_le_reference graph))
  have fit := add_le_add (le_refl s) (mul_le_mul_nonnegative (readMass_nonnegative ⟨2,1,by decide⟩) square)
  exact le_trans fit ((le_congr (add_congr (cliqueOdds_exact graph) (equiv_refl _))
    (equiv_refl _)).mpr ((le_congr
      (polynomialIdentity 1 [s0]
        (pv[0]-ₚrc[2,1]*ₚ(pv[0]*ₚpv[0])+ₚrc[2,1]*ₚ(pv[0]*ₚpv[0])) pv[0] (by decide +kernel))
      (equiv_refl _)).mpr (le_refl _)))

/-- The loss of quadratic edge transfer caused by the reserved odds
slack is at most four times the cube of the reference odds. -/
theorem cliqueOdds_square_loss :
    let s0 := readMass (referenceOdds graph)
    let s := readMass (cliqueOdds graph)
    (s0*ᶜs0-ᶜs*ᶜs) ≤ᶜ (qr[4,1]*ᶜs0*ᶜs0*ᶜs0) := by
  intro s0 s
  have exactS := cliqueOdds_exact graph
  have s4 := square_nonnegative (s0*ᶜs0)
  have pay := mul_nonnegative (readMass_nonnegative ⟨4,1,by decide⟩) s4
  have difference := add_le_add (le_refl (qr[4,1]*ᶜs0*ᶜs0*ᶜs0-ᶜqr[4,1]*ᶜ((s0*ᶜs0)*ᶜ(s0*ᶜs0)))) pay
  have toBounds := (le_congr
    (polynomialIdentity 1 [s0]
      (rc[4,1]*ₚpv[0]*ₚpv[0]*ₚpv[0]-ₚrc[4,1]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0]))+ₚrc[0,1])
      (pv[0]*ₚpv[0]-ₚ(pv[0]-ₚrc[2,1]*ₚ(pv[0]*ₚpv[0]))*ₚ(pv[0]-ₚrc[2,1]*ₚ(pv[0]*ₚpv[0])))
      (by decide +kernel))
    (polynomialIdentity 1 [s0]
      (rc[4,1]*ₚpv[0]*ₚpv[0]*ₚpv[0]-ₚrc[4,1]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0]))+ₚ
        rc[4,1]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0]))) (rc[4,1]*ₚpv[0]*ₚpv[0]*ₚpv[0])
      (by decide +kernel))).mp difference
  exact (le_congr (add_congr (equiv_refl _) (neg_congr (mul_congr exactS exactS))) (equiv_refl _)).mpr toBounds

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
