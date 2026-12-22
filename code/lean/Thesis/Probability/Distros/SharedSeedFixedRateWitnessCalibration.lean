import Thesis.Probability.Distros.SharedSeedFixedRateWitnessWeights
import Thesis.Probability.Distros.SharedSeedFixedRateWitnessKernel
import Thesis.Probability.Distros.SharedSeedFixedRateCliqueBudget

/-!
# Calibrate the gate before adding deterministic correction labels

The heavy label is paid the baseline weight plus its exact accepted
edge mass. The gate probability is the required parity prefactor
divided by that weight. A quadratic bound on vertex normalization
proves that this rational gate probability lies in the unit interval.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProbRecord FiniteProduct MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

variable {n : Nat} (graph : Graph (Fin n)) (clique : List (Fin n)) (positive : 0 < clique.length)

/-- Exact unconditional mass transferred to the graph words. -/
def witnessTransfer : QProb :=
  QProb.mul (cellMass graph) (QProb.mul (QProb.mul (cliqueOdds graph) (cliqueOdds graph))
    (cliqueValue clique.length positive))

/-- The selected witness seed pays one third for rejection and supplies
every parity cell plus its exact graph transfer. -/
def witnessHeavy : QProb := QProb.add (anchorWeight graph) (witnessTransfer graph clique positive)

theorem witnessHeavy_live : 0 < (witnessHeavy graph clique positive).num := by
  let a := anchorWeight graph
  let t := witnessTransfer graph clique positive
  have above := Nat.mul_pos (anchorWeight_pos graph) t.den_pos
  exact Nat.lt_of_lt_of_le above (Nat.le_add_right _ _)

private def witnessPrefactor : QProb :=
  QProb.mul (QProb.scale 2 (parityCapacity graph)) (vertexNormalizer (witnessOdds graph clique positive))

/-- Keep probability with the exact rational normalization of the
vertex product. The witness below verifies this ratio before use. -/
def witnessKeep : QProb :=
  QProb.div (witnessPrefactor graph clique positive) (witnessHeavy graph clique positive)
    (witnessHeavy_live graph clique positive)

private theorem read_order {x y : QProb} (h : readMass x ≤ᶜ readMass y) : QProb.LE x y :=
  (SignedRatio.toSignedRatio_le_iff _ _).mp ((ofSignedRatio_le_iff _ _).mp h)

private theorem anchor_normalizer_budget :
    let a := readMass (parityCapacity graph)
    let s0 := readMass (referenceOdds graph)
    Equiv ((qr[2,1]*ᶜa)*ᶜ(one+ᶜs0)) (readMass (anchorWeight graph)) := by
  intro a s0
  let c := readMass (cellMass graph)
  let K := qr[2,1]*ᶜa
  have raw : Equiv (K+ᶜK*ᶜs0) (qr[2,3]-ᶜc+ᶜqr[1,2]*ᶜc) :=
    add_congr (twice_parityCapacity graph) (parityCapacity_mul_referenceOdds graph)
  have anchorHalf : Equiv a (qr[1,3]-ᶜqr[1,2]*ᶜc) :=
    equiv_trans (polynomialIdentity 1 [a] pv[0] (rc[1,2]*ₚ(rc[2,1]*ₚpv[0])) (by decide +kernel))
      (equiv_trans (mul_congr (equiv_refl qr[1,2]) (twice_parityCapacity graph))
        (polynomialIdentity 1 [c] (rc[1,2]*ₚ(rc[2,3]-ₚpv[0]))
          (rc[1,3]-ₚrc[1,2]*ₚpv[0]) (by decide +kernel)))
  exact equiv_trans (polynomialIdentity 2 [K,s0] (pv[0]*ₚ(rc[1,1]+ₚpv[1]))
    (pv[0]+ₚpv[0]*ₚpv[1]) (by decide +kernel)) (equiv_trans raw
    (equiv_trans (polynomialIdentity 1 [c] (rc[2,3]-ₚpv[0]+ₚrc[1,2]*ₚpv[0])
      (rc[1,3]+ₚ(rc[1,3]-ₚrc[1,2]*ₚpv[0])) (by decide +kernel))
      (equiv_trans (add_congr (equiv_refl qr[1,3]) (equiv_symm anchorHalf))
        (equiv_symm (anchorWeight_value graph)))))

set_option maxHeartbeats 650000 in
theorem witnessKeep_bounded (many : 2 ≤ n) (valid : graph.Clique clique) :
    QProb.LE (witnessKeep graph clique positive) QProb.one := by
  let t := witnessOdds graph clique positive
  let s := cliqueOdds graph
  let s0 := referenceOdds graph
  let A := parityCapacity graph
  let pref := witnessPrefactor graph clique positive
  have sHalf : QProb.LE s ⟨1,2,by decide⟩ := QProb.le_trans (cliqueOdds_le_reference graph)
    (QProb.le_trans (referenceOdds_le_cellMass graph)
      (QProb.le_trans (cellMass_le_thousandth graph many) (by decide +kernel)))
  have total := witnessOdds_sum graph clique positive valid
  have norm := odds_normalizer_le_quadratic n t (QProb.le_congr (QProb.equiv_symm total)
    (QProb.equiv_refl _) sHalf)
  have collapsed : readMass (vertexNormalizer t) ≤ᶜ
      (one+ᶜreadMass s+ᶜqr[2,1]*ᶜreadMass s*ᶜreadMass s) := by
    have read := readMass_equiv total
    exact (le_congr (equiv_refl _) (add_congr (add_congr (equiv_refl _) read)
      (mul_congr (mul_congr (equiv_refl _) read) read))).mp norm
  have limit := add_le_add (le_refl one) (cliqueOdds_normalizer_budget graph)
  have norm' : readMass (vertexNormalizer t) ≤ᶜ (one+ᶜreadMass s0) :=
    le_trans collapsed ((le_congr
      (polynomialIdentity 1 [readMass s]
        (rc[1,1]+ₚ(pv[0]+ₚrc[2,1]*ₚ(pv[0]*ₚpv[0])))
        (rc[1,1]+ₚpv[0]+ₚrc[2,1]*ₚpv[0]*ₚpv[0]) (by decide +kernel)) (equiv_refl _)).mp limit)
  have ticketLimit : QProb.LE pref (anchorWeight graph) := by
    apply read_order
    have read := equiv_trans (readMass_mul (QProb.scale 2 A) (vertexNormalizer t))
      (mul_congr (readMass_scale 2 A) (equiv_refl _))
    exact (le_congr (equiv_symm read) (anchor_normalizer_budget graph)).mp
      (mul_le_mul_nonnegative (mul_nonnegative
        (readMass_nonnegative (QProb.ofNat 2)) (readMass_nonnegative A)) norm')
  exact QProb.div_le_one_of_le pref (witnessHeavy graph clique positive) (witnessHeavy_live graph clique positive)
    (QProb.le_trans ticketLimit (QProb.le_add_left _ _))

/-- The product's weighted gate mass equals the parity prefactor times
the vertex normalization exactly, with no numerical enclosure. -/
theorem witnessKeep_calibrated :
    QProb.Equiv (QProb.mul (witnessHeavy graph clique positive) (witnessKeep graph clique positive))
      (QProb.mul (QProb.scale 2 (parityCapacity graph)) (vertexNormalizer (witnessOdds graph clique positive))) :=
  QProb.mul_div_cancel _ _ (witnessHeavy_live graph clique positive)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
