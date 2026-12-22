import Thesis.Probability.Distros.SharedSeedFixedRateWitnessCost

/-!
# Sharp witness bound for any supplied nonempty clique

The slack used by the gate decreases the graph transfer only at fourth
order in the cell mass. An actual rational protocol therefore meets
the upper bound. No assumption of an attained entropy frontier is used.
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

variable {n : Nat} (graph : Graph (Fin n)) (clique : List (Fin n)) (positive : 0 < clique.length)

private theorem cliqueFactor_half : readMass (cliqueValue clique.length positive) ≤ᶜ qr[1,2] := by
  have rational : QProb.LE (cliqueValue clique.length positive) ⟨1,2,by decide⟩ := by
    change (clique.length-1)*2 ≤ 1*(2*clique.length)
    omega
  exact readMass_le rational

set_option maxHeartbeats 650000 in
private theorem witness_transfer_loss :
    let c := readMass (cellMass graph)
    let s0 := readMass (referenceOdds graph)
    let F := readMass (cliqueValue clique.length positive)
    (c*ᶜs0*ᶜs0*ᶜF-ᶜreadMass (witnessTransfer graph clique positive)) ≤ᶜ
      (qr[2,1]*ᶜ(c*ᶜc*ᶜc*ᶜc)) := by
  intro c s0 F
  let s := readMass (cliqueOdds graph)
  let t := witnessTransfer graph clique positive
  have asReal : Equiv (readMass t) (c*ᶜ((s*ᶜs)*ᶜF)) :=
    equiv_trans (readMass_mul (cellMass graph) _) (mul_congr (equiv_refl c)
      (equiv_trans (readMass_mul (QProb.mul (cliqueOdds graph) (cliqueOdds graph)) _) (mul_congr
        (readMass_mul (cliqueOdds graph) (cliqueOdds graph)) (equiv_refl F))))
  have c0 := readMass_nonnegative (cellMass graph)
  have s00 := readMass_nonnegative (referenceOdds graph)
  have F0 := readMass_nonnegative (cliqueValue clique.length positive)
  have loss := mul_le_mul_nonnegative (mul_nonnegative c0 F0) (cliqueOdds_square_loss graph)
  have full : (c*ᶜF*ᶜ(qr[4,1]*ᶜs0*ᶜs0*ᶜs0)) ≤ᶜ (qr[2,1]*ᶜ(c*ᶜc*ᶜc*ᶜc)) := by
    have four0 : zero ≤ᶜ qr[4,1] := readMass_nonnegative ⟨4,1,by decide⟩
    have sCube : (s0*ᶜs0*ᶜs0) ≤ᶜ (c*ᶜc*ᶜc) :=
      mul_le_mul (square_le_square s00 (readMass_le (referenceOdds_le_cellMass graph)))
        (readMass_le (referenceOdds_le_cellMass graph)) (mul_nonnegative s00 s00) c0
    have coef := mul_le_mul (cliqueFactor_half clique positive) sCube F0 (mul_nonnegative (mul_nonnegative c0 c0) c0)
    have scaled := mul_le_mul_nonnegative (mul_nonnegative four0 c0) coef
    exact (le_congr (polynomialIdentity 3 [c,s0,F]
      ((rc[4,1]*ₚpv[0])*ₚ(pv[2]*ₚ(pv[1]*ₚpv[1]*ₚpv[1])))
      ((pv[0]*ₚpv[2])*ₚ(rc[4,1]*ₚpv[1]*ₚpv[1]*ₚpv[1])) (by decide +kernel))
      (polynomialIdentity 1 [c] ((rc[4,1]*ₚpv[0])*ₚ(rc[1,2]*ₚ(pv[0]*ₚpv[0]*ₚpv[0])))
        (rc[2,1]*ₚ(pv[0]*ₚpv[0]*ₚpv[0]*ₚpv[0])) (by decide +kernel))).mp scaled
  have shaped := le_trans loss full
  exact (le_congr (equiv_trans (polynomialIdentity 4 [c,F,s0,s]
      (pv[0]*ₚpv[1]*ₚ(pv[2]*ₚpv[2]-ₚpv[3]*ₚpv[3]))
      (pv[0]*ₚpv[2]*ₚpv[2]*ₚpv[1]-ₚpv[0]*ₚ((pv[3]*ₚpv[3])*ₚpv[1])) (by decide +kernel))
    (add_congr (equiv_refl _) (neg_congr (equiv_symm asReal)))) (equiv_refl _)).mp shaped

/-- Certified upper bound for the actual rational witness on that clique.
The error is two fourth powers multiplied by the natural-log gap. -/
theorem cliqueWitness_entropy_upper (many : 2 ≤ n) (valid : graph.Clique clique) :
    let c := readMass (cellMass graph)
    let s0 := readMass (referenceOdds graph)
    let F := readMass (cliqueValue clique.length positive)
    ((cliqueWitness graph clique positive).cost.interpret*ᶜlnTwo) ≤ᶜ
      (baselineNats graph-ᶜlogGap graph*ᶜ(c*ᶜs0*ᶜs0*ᶜF)+ᶜqr[2,1]*ᶜlogGap graph*ᶜ(c*ᶜc*ᶜc*ᶜc)) := by
  intro c s0 F
  let ell := logGap graph
  let H := baselineNats graph
  let T := readMass (witnessTransfer graph clique positive)
  let Q := c*ᶜs0*ᶜs0*ᶜF
  let P := c*ᶜc*ᶜc*ᶜc
  have ell0 := le_trans (readMass_nonnegative (QProb.ofNat 6)) (logGap_ge_six graph many)
  have bound := mul_le_mul_nonnegative ell0 (witness_transfer_loss graph clique positive)
  have move := add_le_add (le_refl (H-ᶜell*ᶜQ)) bound
  exact le_trans (witness_entropy_by_transfer graph clique positive many valid)
    ((le_congr
      (polynomialIdentity 4 [H,ell,Q,T]
        (pv[0]-ₚpv[1]*ₚpv[2]+ₚpv[1]*ₚ(pv[2]-ₚpv[3]))
        (pv[0]-ₚpv[1]*ₚpv[3]) (by decide +kernel))
      (polynomialIdentity 4 [H,ell,Q,P]
        (pv[0]-ₚpv[1]*ₚpv[2]+ₚpv[1]*ₚ(rc[2,1]*ₚpv[3]))
        (pv[0]-ₚpv[1]*ₚpv[2]+ₚrc[2,1]*ₚpv[1]*ₚpv[3]) (by decide +kernel))).mp move)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
