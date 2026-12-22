import Thesis.Probability.Distros.SharedSeedFixedRateAllowance
import Thesis.Probability.Distros.SharedSeedFixedRateOdds

/-!
# Odds and leakage bounds for the actual fixed-rate protocol

The arithmetic estimates take as inputs the parity deficit, the total
accepted mass off the parity block and the remaining labels' rejection.
Here these inputs are read from the exact codebook ledger. The budget on
vertex odds charges all proposals, including rejected nonedge words.
-/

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

private theorem sub_congr {a b c d : ConstructiveReal} (first : Equiv a b) (second : Equiv c d) :
    Equiv (a-ᶜc) (b-ᶜd) := add_congr first (neg_congr second)

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance allowanceWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

/-- Uniform parity capacity before accounting for any deficit. -/
def parityCapacity : QProb := QProb.scale (anchorCount graph) (cellMass graph)

/-- The reference odds budget `(1/3-A0)/(2*A0)` in its literal
presentation `1/(4*M)`. -/
def referenceOdds : QProb := ⟨1,4*anchorCount graph,Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩

/-- Acceptance outside the parity block. These cells include the graph
edges and the private fillers once each. -/
def outsideParity : QProb := QProb.add (graphMass graph model z) (fillerMass graph model z)

theorem parityMass_le_capacity (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) :
    QProb.LE (parityMass graph model z) (parityCapacity graph) := by
  let rows := (Parity.code (parityFree graph)).grid.cells
  let f := fun u => weightedCell graph model z (parityWord graph u)
  let c := cellMass graph
  have bound := QProb.listSum_map_mono rows f (fun _ => c) (fun u present =>
    weightedCell_le_cellMass graph model z fit exactRate listed _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem present))))
  have tally := QProb.listSum_mk_same_den c.den c.den_pos (rows.map (fun _ => c.num))
  rw [List.map_map,List.map_const',List.sum_replicate_nat] at tally
  change QProb.Equiv _ (QProb.scale rows.length c) at tally
  have cells : rows.length = anchorCount graph := Parity.code_size (parityFree graph)
  rw [cells] at tally
  exact QProb.le_congr (QProb.equiv_refl _) tally bound

/-- Twice the parity capacity and one uniform cell account for the entire exact-rate ledger. -/
theorem twice_parityCapacity :
    Equiv (qr[2,1]*ᶜreadMass (parityCapacity graph)) (qr[2,3]-ᶜreadMass (cellMass graph)) := by
  let c := cellMass graph
  have count : QProb.Equiv (QProb.add (QProb.mul ⟨2,1,by decide⟩ (parityCapacity graph)) c) rate := by
    refine QProb.equiv_trans (QProb.add_congr (p' := QProb.scale (2*anchorCount graph) c) ?_ (QProb.equiv_refl c)) ?_
    · change QProb.Equiv (QProb.mul ⟨2,1,by decide⟩ (QProb.scale (anchorCount graph) c))
        (QProb.scale (2*anchorCount graph) c)
      simp only [QProb.Equiv,QProb.scale,QProb.mul,Nat.one_mul,Nat.mul_assoc]
    · refine QProb.equiv_trans (QProb.add_mk_same_den c.den c.den_pos _ _) ?_
      change (((2*anchorCount graph)*2+2)*3) = 2*(3*(2*anchorCount graph+1))
      omega
  have terms := equiv_trans (equiv_symm (readMass_add (QProb.mul ⟨2,1,by decide⟩ (parityCapacity graph)) c)) (readMass_equiv count)
  have read := equiv_trans (add_congr (equiv_symm (readMass_mul ⟨2,1,by decide⟩ (parityCapacity graph))) (equiv_refl _)) terms
  have shifted := sub_congr read (equiv_refl (readMass c))
  exact equiv_trans (by
    change Equiv (qr[2,1]*ᶜreadMass (parityCapacity graph))
      (qr[2,1]*ᶜreadMass (parityCapacity graph)+ᶜreadMass c-ᶜreadMass c)
    exact polynomialIdentity 2 [readMass (parityCapacity graph), readMass c]
      (rc[2,1] *ₚ pv[0]) (rc[2,1] *ₚ pv[0] +ₚ pv[1] -ₚ pv[1]) (by decide +kernel)) shifted

/-- The unused half-cell at the baseline is exactly the anchor prefactor times the reference odds. -/
theorem parityCapacity_mul_referenceOdds :
    Equiv ((qr[2,1]*ᶜreadMass (parityCapacity graph))*ᶜreadMass (referenceOdds graph))
      (qr[1,2]*ᶜreadMass (cellMass graph)) := by
  let c := cellMass graph
  let A := parityCapacity graph
  let s := referenceOdds graph
  have same : QProb.Equiv (QProb.mul (QProb.mul ⟨2,1,by decide⟩ A) s)
      (QProb.mul ⟨1,2,by decide⟩ c) := by
    simp only [A,s,c,parityCapacity,referenceOdds,cellMass,QProb.Equiv,QProb.mul,
      QProb.scale,Nat.one_mul,Nat.mul_one]
    rw [show 4*anchorCount graph = 2*(2*anchorCount graph) by omega]
    ac_rfl
  have read := readMass_equiv same
  have left := equiv_trans (readMass_mul (QProb.mul ⟨2,1,by decide⟩ A) s)
    (mul_congr (readMass_mul ⟨2,1,by decide⟩ A) (equiv_refl _))
  exact equiv_trans (equiv_symm left) (equiv_trans read (readMass_mul ⟨1,2,by decide⟩ c))

/-- The reference odds fit in one uniform cell. The size condition gives enough parity words for this direction of comparison. -/
theorem referenceOdds_le_cellMass : QProb.LE (referenceOdds graph) (cellMass graph) := by
  have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
  change 200*(edgeCount graph+5) ≤ 3*(2*anchorCount graph+1) at radius
  change 1*(3*(2*anchorCount graph+1)) ≤ 2*(4*anchorCount graph)
  omega

/-- The uniform cell mass is at most one thousandth on every nontrivial CLIQUE query. -/
theorem cellMass_le_thousandth (many : 2 ≤ n) : QProb.LE (cellMass graph) ⟨1,1000,by decide⟩ := by
  have bounded := (cellMass_bounds graph).2 (by omega : 0 < n)
  refine QProb.le_trans bounded ?_
  change 1*1000 ≤ 1*(384*n*n)
  have m := Nat.mul_le_mul (Nat.mul_le_mul_left 384 many) many
  simpa only [Nat.one_mul] using Nat.le_trans (by decide : 1000 ≤ 384*2*2) m

private theorem read_power_five (p : QProb) :
    Equiv (readMass ⟨p.num^5,p.den^5,Nat.pow_pos p.den_pos⟩)
      (readMass p*ᶜreadMass p*ᶜreadMass p*ᶜreadMass p*ᶜreadMass p) := by
  let A := QProb.mul p p
  let B := QProb.mul A p
  let C := QProb.mul B p
  let D := QProb.mul C p
  have norm : QProb.Equiv ⟨p.num^5,p.den^5,Nat.pow_pos p.den_pos⟩ D := by
    simp only [A,B,C,D,QProb.Equiv,QProb.mul,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
  exact equiv_trans (readMass_equiv norm) (equiv_trans (readMass_mul C p) (mul_congr
    (equiv_trans (readMass_mul B p) (mul_congr
      (equiv_trans (readMass_mul A p) (mul_congr (readMass_mul p p) (equiv_refl _)))
      (equiv_refl _))) (equiv_refl _)))

set_option maxHeartbeats 600000 in
/-- Convert the selected label’s integer threshold to the real lower bound used in the entropy ledger. -/
theorem selected_weight_lower (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    let cap := readMass (cellMass graph)
    let w := readMass (model.seed.pmf z)
    (qr[2,3]-ᶜqr[4,1]*ᶜcap) ≤ᶜ w := by
  intro cap w
  let c := cellMass graph
  let N := codeSize graph
  let cut : QProb := ⟨(N-4)*2,3*N,c.den_pos⟩
  have order : QProb.LE cut (model.seed.pmf z) := by
    change ((N-4)*2)*model.seed.record.den ≤ (model.seed.pmf z).num*(3*N)
    rw [Nat.mul_assoc (N-4) 2 model.seed.record.den,Nat.mul_comm (model.seed.pmf z).num]
    exact Nat.le_of_lt large
  have enough : 4 ≤ N := by
    have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
    change 200*(edgeCount graph+5) ≤ 3*N at radius
    omega
  have identity : QProb.Equiv (QProb.add cut (QProb.scale 4 c)) rate := by
    refine QProb.equiv_trans (QProb.add_mk_same_den c.den c.den_pos _ _) ?_
    change ((N-4)*2+4*2)*3 = 2*(3*N)
    omega
  have linked := equiv_trans (add_congr (equiv_refl (readMass cut)) (equiv_symm (readMass_scale 4 c)))
    (equiv_trans (equiv_symm (readMass_add _ _)) (readMass_equiv identity))
  have shifted := sub_congr linked (equiv_refl (qr[4,1]*ᶜcap))
  have close : Equiv (readMass cut) (qr[2,3]-ᶜqr[4,1]*ᶜcap) := by
    refine equiv_trans ?_ shifted
    change Equiv (readMass cut) (readMass cut+ᶜqr[4,1]*ᶜcap-ᶜqr[4,1]*ᶜcap)
    exact (polynomialIdentity 2 [readMass cut, cap]
        pv[0]
        ((pv[0] +ₚ (rc[4,1] *ₚ pv[1])) -ₚ (rc[4,1] *ₚ pv[1]))
        (by decide +kernel))
  exact (le_congr close (equiv_refl _)).mp (readMass_le order)

set_option maxHeartbeats 600000 in
private theorem selected_rejection_identity (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) :
    let R := readMass (remainingRejection graph model z)
    Equiv (readMass ((code graph).labelRejection model z)) (qr[1,3]-ᶜR) := by
  intro R
  let r := readMass ((code graph).labelRejection model z)
  have total := equiv_trans (equiv_symm (readMass_add ((code graph).labelRejection model z)
    (remainingRejection graph model z))) (readMass_equiv
      (QProb.equiv_trans (rejection_split graph model z listed) (rejection_exact graph model exactRate)))
  refine equiv_trans ?_ (sub_congr total (equiv_refl R))
  change Equiv r ((r+ᶜR)-ᶜR)
  exact (polynomialIdentity 2 [readMass ((code graph).labelRejection model z), readMass (remainingRejection graph model z)]
      pv[0]
      ((pv[0] +ₚ pv[1]) -ₚ pv[1])
      (by decide +kernel))

set_option maxHeartbeats 600000 in
private theorem selected_acceptance_identity :
    let A := readMass (parityMass graph model z)
    let T := readMass (outsideParity graph model z)
    Equiv
      (readMass (QProb.mul (model.seed.pmf z) ((model.component z).probVal (code graph).accept)))
      (A+ᶜT) := by
  intro A T
  have raw := readMass_equiv (weightedAcceptance_split graph model z)
  have association := readMass_equiv (QProb.add_assoc (parityMass graph model z)
    (graphMass graph model z) (fillerMass graph model z))
  exact equiv_trans raw (equiv_trans association (readMass_add (parityMass graph model z) (outsideParity graph model z)))

set_option maxHeartbeats 600000 in
/-- The selected label receives its parity capacity minus its deficit, its outside accepted mass, and the total rejection minus the tail rejection. -/
theorem selected_weight_identity (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) :
    let w := readMass (model.seed.pmf z)
    let A0 := readMass (parityCapacity graph)
    let T := readMass (outsideParity graph model z)
    let L := readMass (parityCapacity graph)-ᶜreadMass (parityMass graph model z)
    let R := readMass (remainingRejection graph model z)
    Equiv w (qr[1,3]+ᶜA0+ᶜT-ᶜL-ᶜR) := by
  intro w A0 T L R
  let A := readMass (parityMass graph model z)
  have Lidentity : Equiv A (A0-ᶜL) := by
    change Equiv A (A0-ᶜ(A0-ᶜA))
    exact (polynomialIdentity 2 [A, A0]
        pv[0]
        (pv[1] -ₚ (pv[1] -ₚ pv[0]))
        (by decide +kernel))
  have accepted := selected_acceptance_identity graph model z
  have rejectHead := selected_rejection_identity graph model z exactRate listed
  let accept := (code graph).accept
  let prob := (model.component z).probVal accept
  let rej := (model.component z).probVal (complement accept)
  let wMass := model.seed.pmf z
  have sum := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_add_distrib wMass prob rej))
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ((⟨model.component z⟩ : Distro _).probVal_complement_balance accept)) (QProb.mul_one _))
  have read := equiv_trans (equiv_symm (readMass_equiv sum)) (readMass_add (QProb.mul wMass prob) (QProb.mul wMass rej))
  refine equiv_trans read (equiv_trans (add_congr (equiv_trans accepted (add_congr Lidentity (equiv_refl T))) rejectHead) ?_)
  change Equiv ((A0-ᶜL+ᶜT)+ᶜ(qr[1,3]-ᶜR)) _
  exact (polynomialIdentity 4 [A0, A, T, R]
      (((pv[0] -ₚ (pv[0] -ₚ pv[1])) +ₚ pv[2]) +ₚ (rc[1,3] -ₚ pv[3]))
      ((((rc[1,3] +ₚ pv[0]) +ₚ pv[2]) -ₚ (pv[0] -ₚ pv[1])) -ₚ pv[3])
      (by decide +kernel))

set_option maxHeartbeats 600000 in
private theorem selected_prefactor_bound (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    let cap := readMass (cellMass graph)
    let A0 := readMass (parityCapacity graph)
    let L := readMass (parityCapacity graph)-ᶜreadMass (parityMass graph model z)
    let K := readMass (anchorPrefactor graph model z)
    (qr[2,1]*ᶜ(A0-ᶜL)) ≤ᶜ (K+ᶜqr[4,1]*ᶜcap*ᶜcap) := by
  intro cap A0 L K
  let c := cellMass graph
  let A := readMass (parityMass graph model z)
  have Lidentity : Equiv A (A0-ᶜL) := by
    change Equiv A (A0-ᶜ(A0-ᶜA))
    exact (polynomialIdentity 2 [A, A0]
        pv[0]
        (pv[1] -ₚ (pv[1] -ₚ pv[0]))
        (by decide +kernel))
  have step := readMass_le (anchorPrefactor_controls_parity graph model z fit exactRate listed large)
  have left := equiv_trans (readMass_scale 2 (parityMass graph model z)) (mul_congr (equiv_refl _) Lidentity)
  have right := equiv_trans (readMass_add (anchorPrefactor graph model z) (QProb.scale 4 (QProb.mul c c)))
    (add_congr (equiv_refl _) (equiv_trans (readMass_scale 4 (QProb.mul c c))
      (mul_congr (equiv_refl _) (readMass_mul c c))))
  have target := (le_congr left right).mp step
  change (qr[2,1]*ᶜ(A0-ᶜL)) ≤ᶜ (K+ᶜqr[4,1]*ᶜ(cap*ᶜcap)) at target
  exact convert_order target
      (equiv_refl _)
      (polynomialIdentity 2 [K, cap]
        (pv[0] +ₚ (rc[4,1] *ₚ (pv[1] *ₚ pv[1])))
        (pv[0] +ₚ ((rc[4,1] *ₚ pv[1]) *ₚ pv[1]))
        (by decide +kernel))

set_option maxHeartbeats 600000 in
private theorem selected_odds_budget (live : 0 < (anchorPrefactor graph model z).num) :
    let K := readMass (anchorPrefactor graph model z)
    let s := readMass (oddsSum graph model z live)
    let w := readMass (model.seed.pmf z)
    (K*ᶜ(one+ᶜs)) ≤ᶜ w := by
  intro K s w
  have step := readMass_le (vertexOdds_budget graph model z live)
  have left := equiv_trans (readMass_mul (anchorPrefactor graph model z) _)
    (mul_congr (equiv_refl K) (readMass_add QProb.one (oddsSum graph model z live)))
  exact (le_congr left (equiv_refl w)).mp step

set_option maxHeartbeats 600000 in
private theorem selected_leakage_bound (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (live : 0 < (anchorPrefactor graph model z).num) (k : Nat) (kPos : 0 < k) (cliqueBound : ∀ xs, graph.Clique xs → xs.length ≤ k) :
    let cap := readMass (cellMass graph)
    let e := (⟨2^5,(3*codeSize graph)^5,Nat.pow_pos (cellMass graph).den_pos⟩ : QProb)
    let eta := readMass e
    let T := readMass (outsideParity graph model z)
    let s := readMass (oddsSum graph model z live)
    let F := readMass ⟨k-1,2*k,Nat.mul_pos (by decide) kPos⟩
    T ≤ᶜ (cap*ᶜs*ᶜs*ᶜF+ᶜeta) := by
  intro cap e eta T s F
  let c := cellMass graph
  have smallFiller := weightedFiller_le graph model z fit exactRate listed
    (QProb.le_trans (by decide) (weightedAcceptance_large graph model z exactRate listed large))
  let f : QProb := ⟨k-1,2*k,Nat.mul_pos (by decide) kPos⟩
  let od := oddsSum graph model z live
  have high := graphMass_le_odds graph model z fit exactRate listed live k kPos cliqueBound
  have right := equiv_trans (readMass_add (QProb.mul c (QProb.mul f (QProb.mul od od))) e)
    (add_congr (equiv_trans (readMass_mul c (QProb.mul f (QProb.mul od od))) (mul_congr (equiv_refl _)
      (equiv_trans (readMass_mul f (QProb.mul od od)) (mul_congr (equiv_refl _) (readMass_mul od od))))) (equiv_refl _))
  have score := (le_congr (equiv_refl T) right).mp (readMass_le (QProb.add_le_add high smallFiller))
  change T ≤ᶜ (cap*ᶜ(F*ᶜ(s*ᶜs))+ᶜeta) at score
  exact convert_order score
      (equiv_refl _)
      (polynomialIdentity 4 [cap, F, s, eta]
        ((pv[0] *ₚ (pv[1] *ₚ (pv[2] *ₚ pv[2]))) +ₚ pv[3])
        ((((pv[0] *ₚ pv[2]) *ₚ pv[2]) *ₚ pv[1]) +ₚ pv[3])
        (by decide +kernel))

private theorem selected_prefactor_quarter (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    : QProb.LE ⟨1,4,by decide⟩ (anchorPrefactor graph model z) :=
  QProb.le_trans (parityMass_quarter graph model z fit exactRate listed large)
    (parityMass_le_prefactor graph model z)

private theorem selected_prefactor_positive (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    : 0 < (anchorPrefactor graph model z).num := by
  have Kquarter := selected_prefactor_quarter graph model z fit exactRate listed large
  apply Nat.pos_of_ne_zero
  intro null
  change 1*(anchorPrefactor graph model z).den ≤ (anchorPrefactor graph model z).num*4 at Kquarter
  rw [null,Nat.zero_mul,Nat.one_mul] at Kquarter
  exact (Nat.not_le_of_gt (anchorPrefactor graph model z).den_pos) Kquarter

private theorem selected_coarse_leakage (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    : let e : QProb := ⟨2^5,(3*codeSize graph)^5,Nat.pow_pos (cellMass graph).den_pos⟩
      readMass (outsideParity graph model z) ≤ᶜ (qr[1,100]+ᶜreadMass e) := by
  intro e
  have smallFiller := weightedFiller_le graph model z fit exactRate listed
    (QProb.le_trans (by decide) (weightedAcceptance_large graph model z exactRate listed large))
  have smallGraph : QProb.LE (graphMass graph model z) ⟨1,100,by decide⟩ := by
    have coarse := graphMass_le_count graph model z fit exactRate listed
    refine QProb.le_trans coarse ?_
    have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
    change 200*(edgeCount graph+5) ≤ 3*codeSize graph at radius
    change (edgeCount graph*2)*100 ≤ 1*(3*codeSize graph)
    omega
  exact (le_congr (equiv_refl (readMass (outsideParity graph model z)))
    (readMass_add ⟨1,100,by decide⟩ e)).mp
    (readMass_le (QProb.add_le_add smallGraph smallFiller))

set_option maxHeartbeats 700000 in
/-- The analytic odds and leakage allowances for a dominant component in
an exactly thinned feasible protocol. Every hypothesis of the arithmetic
estimate is supplied by the actual component ledger. -/
theorem selected_odds_and_transfer (many : 2 ≤ n)
    (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (k : Nat) (kPos : 0 < k) (cliqueBound : ∀ xs, graph.Clique xs → xs.length ≤ k) :
    let cap := readMass (cellMass graph)
    let s0 := readMass (referenceOdds graph)
    let L := readMass (parityCapacity graph)-ᶜreadMass (parityMass graph model z)
    let F := readMass ⟨k-1,2*k,Nat.mul_pos (by decide) kPos⟩
    ∃ live : 0 < (anchorPrefactor graph model z).num,
      (readMass (oddsSum graph model z live) ≤ᶜ (s0+ᶜqr[3,1]*ᶜL+ᶜqr[10,1]*ᶜcap*ᶜcap)) ∧
        (readMass (outsideParity graph model z) ≤ᶜ
          (cap*ᶜs0*ᶜs0*ᶜF+ᶜqr[11,1]*ᶜcap*ᶜcap*ᶜcap*ᶜcap+ᶜcap*ᶜL)) := by
  intro cap s0 L F
  let c := cellMass graph
  let e : QProb := ⟨2^5,(3*codeSize graph)^5,Nat.pow_pos c.den_pos⟩
  let eta := readMass e
  let K := readMass (anchorPrefactor graph model z)
  let R := readMass (remainingRejection graph model z)
  let T := readMass (outsideParity graph model z)
  let A0 := readMass (parityCapacity graph)
  let w := readMass (model.seed.pmf z)
  have live := selected_prefactor_positive graph model z fit exactRate listed large
  refine ⟨live,?_⟩
  let s := readMass (oddsSum graph model z live)
  have L0 : zero ≤ᶜ L := (zero_le_sub_iff _ _).mpr (readMass_le
    (parityMass_le_capacity graph model z fit exactRate listed))
  have fitLarge := selected_weight_lower graph model z large
  have weight := selected_weight_identity graph model z exactRate listed
  have Prefactor := selected_prefactor_bound graph model z fit exactRate listed large
  have allOdds := selected_odds_budget graph model z live
  have coarse := selected_coarse_leakage graph model z fit exactRate listed large
  have sharp := selected_leakage_bound graph model z fit exactRate listed large live k kPos cliqueBound
  have Fhalf : F ≤ᶜ qr[1,2] := readMass_le (show QProb.LE ⟨k-1,2*k,Nat.mul_pos (by decide) kPos⟩ ⟨1,2,by decide⟩ from by
    change (k-1)*2 ≤ 1*(2*k)
    omega)
  exact odds_allowance_numeric cap A0 K s0 s L T R eta F w
    (readMass_nonnegative c) (readMass_le (cellMass_le_thousandth graph many))
    (readMass_nonnegative (referenceOdds graph)) (readMass_le (referenceOdds_le_cellMass graph))
    (readMass_nonnegative (oddsSum graph model z live)) L0
    (readMass_nonnegative (remainingRejection graph model z))
    (readMass_nonnegative (⟨k-1,2*k,Nat.mul_pos (by decide) kPos⟩ : QProb)) Fhalf
    ((le_congr (equiv_refl eta) (read_power_five c)).mp (le_refl eta))
    (twice_parityCapacity graph) (parityCapacity_mul_referenceOdds graph) fitLarge weight (readMass_le (selected_prefactor_quarter graph model z fit exactRate listed large))
    Prefactor allOdds coarse sharp

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
