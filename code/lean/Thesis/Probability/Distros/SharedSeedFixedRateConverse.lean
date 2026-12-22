import Thesis.Probability.Distros.SharedSeedFixedRateConverseNumeric
import Thesis.Probability.Distros.SharedSeedFixedRateReference
import Thesis.Probability.Distros.SharedSeedAcceptanceThinning

/-!
# The all-seed bound at rejection budget one third

A cost below the baseline exposes a dominant seed label. Its odds,
outside transfer and entropy ledger are then the actual measured ones
of the thinned protocol. A witness above the baseline already obeys
the lower bound. Thinning fixes the rate without touching the seed law,
so the theorem applies to all protocols accepted by the oracle promise.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProbRecord MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

/-- The rational extremal edge objective of a clique of size k. -/
def cliqueValue (k : Nat) (positive : 0 < k) : QProb :=
  ⟨k-1,2*k,Nat.mul_pos (by decide) positive⟩

private theorem cliqueValue_half (k : Nat) (positive : 0 < k) :
    QProb.LE (cliqueValue k positive) ⟨1,2,by decide⟩ := by
  change (k-1)*2 ≤ 1*(2*k)
  omega

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

/-- Natural entropy lower bound for any graph with clique number at
most k. The fourth-order term is proof slack, separate from the
acceptance promise and from the later oracle tolerance. -/
def converseBound (k : Nat) (positive : 0 < k) : ConstructiveReal :=
  let c := readMass (cellMass graph)
  let s := readMass (referenceOdds graph)
  let F := readMass (cliqueValue k positive)
  baselineNats graph -ᶜ logGap graph*ᶜ(c*ᶜs*ᶜs*ᶜF) -ᶜ qr[12,1]*ᶜlogGap graph*ᶜ(c*ᶜc*ᶜc*ᶜc)

private theorem reflect_readMass_le {a b : QProb} (order : readMass a ≤ᶜ readMass b) :
    QProb.LE a b :=
  (SignedRatio.toSignedRatio_le_iff _ _).mp ((ofSignedRatio_le_iff _ _).mp order)

private theorem deficit_third :
    (readMass (parityCapacity graph)-ᶜreadMass (parityMass graph model z)) ≤ᶜ qr[1,3] := by
  let c := readMass (cellMass graph)
  let A0 := readMass (parityCapacity graph)
  have negZero : Equiv (neg zero) zero :=
    polynomialIdentity 0 [] (.neg rc[0,1]) rc[0,1] (by decide +kernel)
  have nonneg := readMass_nonnegative (parityMass graph model z)
  have step := (le_congr (equiv_refl _) (add_zero A0)).mp
    (add_le_add (le_refl A0) ((le_congr (equiv_refl _) negZero).mp
      ((neg_le_neg_iff _ _).mpr nonneg)))
  have double : (qr[2,1]*ᶜA0) ≤ᶜ qr[2,3] := by
    refine (le_congr (equiv_symm (twice_parityCapacity graph)) (add_zero _)).mp ?_
    have minus : (neg c) ≤ᶜ zero := (le_congr (equiv_refl _) negZero).mp
      ((neg_le_neg_iff _ _).mpr (readMass_nonnegative (cellMass graph)))
    exact add_le_add (le_refl qr[2,3]) minus
  have third := (mul_le_mul_positive_iff qr[2,1] ⟨2,1,by decide,by decide⟩ (le_refl _) A0 qr[1,3]).mp
    ((le_congr (equiv_refl _) (polynomialIdentity 0 [] rc[2,3] (rc[2,1]*ₚrc[1,3])
      (by decide +kernel))).mp double)
  exact le_trans step third

private theorem seed_live (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) : 0 < (model.seed.pmf z).num := by
  apply Nat.pos_of_ne_zero
  intro null
  rw [null,Nat.mul_zero] at large
  exact Nat.not_lt_zero _ large

set_option maxHeartbeats 650000 in
private theorem tailRejection_half_five (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    readMass (remainingRejection graph model z) ≤ᶜ (qr[5,2]*ᶜreadMass (cellMass graph)) := by
  let R := readMass (remainingRejection graph model z)
  let c := readMass (cellMass graph)
  have order := readMass_le (remainingRejection_bound graph model fit exactRate z listed large)
  have resized := (le_congr (readMass_scale 2 (remainingRejection graph model z))
    (readMass_scale 5 (cellMass graph))).mp order
  exact (mul_le_mul_positive_iff qr[2,1] ⟨2,1,by decide,by decide⟩ (le_refl _) R (qr[5,2]*ᶜc)).mp
    ((le_congr (equiv_refl _) (polynomialIdentity 1 [c] (rc[5,1]*ₚpv[0])
      (rc[2,1]*ₚ(rc[5,2]*ₚpv[0])) (by decide +kernel))).mp resized)

set_option maxHeartbeats 850000 in
private theorem selected_converse (many : 2 ≤ n) (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (k : Nat) (positive : 0 < k) (cliqueBound : ∀ xs, graph.Clique xs → xs.length ≤ k) :
    converseBound graph k positive ≤ᶜ (model.cost.interpret*ᶜlnTwo) := by
  let C := cellMass graph
  let c := readMass C
  let s := readMass (referenceOdds graph)
  let F := readMass (cliqueValue k positive)
  let T := readMass (outsideParity graph model z)
  let R := readMass (remainingRejection graph model z)
  let A0 := readMass (parityCapacity graph)
  let L := A0-ᶜreadMass (parityMass graph model z)
  let mass := model.seed.pmf z
  let w := readMass mass
  let w0 := readMass (anchorWeight graph)
  let H := model.cost.interpret*ᶜlnTwo
  let H0 := baselineNats graph
  let g := cellReferencePrice graph
  let ell := logGap graph
  let P := headEntropy mass g
  let debt := readMass (outsideDebit graph model z fit exactRate)
  have c0 := readMass_nonnegative C
  have cSmall := readMass_le (cellMass_le_thousandth graph many)
  have R0 := readMass_nonnegative (remainingRejection graph model z)
  have L0 : zero ≤ᶜ L := (zero_le_sub_iff _ _).mpr
    (readMass_le (parityMass_le_capacity graph model z fit exactRate listed))
  obtain ⟨_,_,transfer⟩ := selected_odds_and_transfer graph model z many fit exactRate listed large k positive cliqueBound
  have weight := selected_weight_identity graph model z exactRate listed
  have radius := mass_radius_numeric c s F T L R w A0 c0 cSmall
    (readMass_nonnegative (referenceOdds graph)) (readMass_le (referenceOdds_le_cellMass graph))
    (readMass_le (cliqueValue_half k positive)) R0 (deficit_third graph model z)
    (twice_parityCapacity graph) (selected_weight_lower graph model z large) weight transfer
  have Tsmall : QProb.LE (QProb.scale 2 (outsideParity graph model z)) C := by
    apply reflect_readMass_le
    exact (le_congr (equiv_symm (readMass_scale 2 (outsideParity graph model z)))
      (polynomialIdentity 1 [c] (rc[2,1]*ₚ(rc[1,2]*ₚpv[0])) pv[0] (by decide +kernel))).mp
        (mul_le_mul_nonnegative (readMass_nonnegative ⟨2,1,by decide⟩) radius.2.2)
  have account := selected_entropy_ledger graph model z fit exactRate listed large Tsmall
  have errors := entropy_errors_small c T L R debt (positiveMass C (by decide : 0 < 2)) (le_refl c)
    c0 cSmall (readMass_nonnegative (outsideParity graph model z)) L0 R0 radius.2.1
    (tailRejection_half_five graph model z fit exactRate listed large)
    ((le_congr (equiv_refl _) (polynomialIdentity 2 [c,L]
      (pv[0]*ₚpv[0]*ₚpv[0]+ₚpv[0]*ₚpv[1]) (pv[0]*ₚ(pv[0]*ₚpv[0]+ₚpv[1])) (by decide +kernel))).mp radius.1)
    (outsideDebit_value graph model z fit exactRate listed)
  have wUnit : mass.num ≤ mass.den := by
    have order := (model.seed.probVal_bounds (singletonEvent z)).2
    change mass.num*1 ≤ 1*mass.den at order
    simpa only [Nat.one_mul,Nat.mul_one] using order
  have delta : Equiv (w-ᶜw0) (T-ᶜL-ᶜR) := equiv_trans
    (add_congr weight (neg_congr (anchorWeight_value graph)))
    (polynomialIdentity 4 [A0,T,L,R]
      (rc[1,3]+ₚpv[0]+ₚpv[1]-ₚpv[2]-ₚpv[3]-ₚ(rc[1,3]+ₚpv[0]))
      (pv[1]-ₚpv[2]-ₚpv[3]) (by decide +kernel))
  have headBound := headEntropy_tangent_lower mass (anchorWeight graph) wUnit (anchorWeight_unit graph)
    (seed_live graph model z large) (anchorWeight_pos graph) (anchorWeight_half graph) g
  have adjusted := (le_congr (add_congr (add_congr (equiv_symm (baselineNats_value graph))
    (neg_congr (mul_congr (equiv_refl (ell+ᶜone)) delta)))
    (neg_congr (mul_congr (mul_congr (equiv_refl qr[2,1]) delta) delta))) (equiv_refl P)).mp headBound
  have result := sharp_converse_numeric c s F H H0 P ell T L R debt cSmall (logGap_ge_six graph many)
    L0 R0 account ((le_congr
      (polynomialIdentity 3 [H0,ell,T-ᶜL-ᶜR]
        (pv[0]-ₚ(pv[1]+ₚrc[1,1])*ₚpv[2]-ₚrc[2,1]*ₚpv[2]*ₚpv[2])
        (pv[0]-ₚ(pv[1]+ₚrc[1,1])*ₚpv[2]-ₚrc[2,1]*ₚ(pv[2]*ₚpv[2])) (by decide +kernel))
      (equiv_refl _)).mp adjusted) errors
    ((le_congr (equiv_refl _) (polynomialIdentity 4 [c,s,F,L]
      (pv[0]*ₚpv[1]*ₚpv[1]*ₚpv[2]+ₚrc[11,1]*ₚpv[0]*ₚpv[0]*ₚpv[0]*ₚpv[0]+ₚpv[0]*ₚpv[3])
      (pv[0]*ₚpv[1]*ₚpv[1]*ₚpv[2]+ₚrc[11,1]*ₚ((pv[0]*ₚpv[0])*ₚ(pv[0]*ₚpv[0]))+ₚpv[0]*ₚpv[3])
      (by decide +kernel))).mp transfer)
  exact (le_congr (polynomialIdentity 5 [H0,ell,c,s,F]
    (pv[0]-ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚpv[4])-ₚrc[12,1]*ₚpv[1]*ₚ((pv[2]*ₚpv[2])*ₚ(pv[2]*ₚpv[2])))
    (pv[0]-ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚpv[4])-ₚrc[12,1]*ₚpv[1]*ₚ(pv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2]))
    (by decide +kernel)) (equiv_refl _)).mp result

set_option maxHeartbeats 550000 in
/-- Lower bound at exactly two-thirds acceptance. The choice of dominant
label is only used when the seed cost lies below the common baseline. -/
theorem all_seed_fixed_rate (many : 2 ≤ n) (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (k : Nat) (positive : 0 < k) (cliqueBound : ∀ xs, graph.Clique xs → xs.length ≤ k) :
    converseBound graph k positive ≤ᶜ (model.cost.interpret*ᶜlnTwo) := by
  rcases ExactLog.le_total model.cost (anchorEntropy graph) with low | high
  · obtain ⟨z,listed,large⟩ := protocol_has_large_label graph model fit exactRate low
    exact selected_converse graph model z many fit exactRate listed large k positive cliqueBound
  · have lnTwo0 := le_trans (readMass_nonnegative (⟨2,3,by decide⟩ : QProb)) lnTwo_certified.1
    have upper := mul_le_mul_nonnegative_right lnTwo0 (ExactLog.interpret_mono high)
    apply le_trans ?_ upper
    let c := readMass (cellMass graph)
    let s := readMass (referenceOdds graph)
    let F := readMass (cliqueValue k positive)
    let ell := logGap graph
    have ell0 := le_trans (readMass_nonnegative (QProb.ofNat 6)) (logGap_ge_six graph many)
    have c0 := readMass_nonnegative (cellMass graph)
    have s0 := readMass_nonnegative (referenceOdds graph)
    have objective := mul_nonnegative (mul_nonnegative (mul_nonnegative c0 s0) s0) (readMass_nonnegative (cliqueValue k positive))
    have error := mul_nonnegative (mul_nonnegative (mul_nonnegative (mul_nonnegative
      (mul_nonnegative (readMass_nonnegative (QProb.ofNat 12)) ell0) c0) c0) c0) c0
    have rest := add_le_add (add_le_add (le_refl (baselineNats graph))
      ((neg_le_neg_iff _ _).mpr (mul_nonnegative ell0 objective)))
      ((neg_le_neg_iff _ _).mpr error)
    exact (le_congr
      (polynomialIdentity 5 [baselineNats graph,ell,c,s,F]
        (pv[0]+ₚ .neg (pv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚpv[4]))+ₚ
          .neg (rc[12,1]*ₚpv[1]*ₚpv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2]))
        (pv[0]-ₚpv[1]*ₚ(pv[2]*ₚpv[3]*ₚpv[3]*ₚpv[4])-ₚ
          rc[12,1]*ₚpv[1]*ₚ(pv[2]*ₚpv[2]*ₚpv[2]*ₚpv[2])) (by decide +kernel))
      (polynomialIdentity 1 [baselineNats graph]
        (pv[0]+ₚ .neg rc[0,1]+ₚ .neg rc[0,1]) pv[0] (by decide +kernel))).mp rest

/-- All feasible protocols at the original promise, accepting at least
two thirds, satisfy the fixed-rate lower bound with their original
unconditional seed entropy. -/
theorem all_seed_rejection_budget (many : 2 ≤ n) (fit : (code graph).Feasible model rate)
    (k : Nat) (positive : 0 < k) (cliqueBound : ∀ xs, graph.Clique xs → xs.length ≤ k) :
    converseBound graph k positive ≤ᶜ (model.cost.interpret*ᶜlnTwo) := by
  obtain ⟨thinned,_,seedCost,valid,exactRate⟩ :=
    (code graph).exists_thinned model rate (by decide) fit (words_gate_zero graph)
  have costs : ExactLog.Equiv thinned.cost model.cost := by
    exact (congrArg (fun x => ExactLog.Equiv thinned.cost x) seedCost).mp (ExactLog.equiv_refl _)
  exact (le_congr (equiv_refl _) (mul_congr (ExactLog.interpret_congr costs) (equiv_refl lnTwo))).mp
    (all_seed_fixed_rate graph thinned many valid exactRate k positive cliqueBound)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
