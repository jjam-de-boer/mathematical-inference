import Thesis.Probability.Distros.SharedSeedFixedRateConcentration
import Thesis.Probability.Distros.SharedSeedDistanceGeometry
import Thesis.Probability.Distros.SharedSeedModalOdds
import Thesis.Probability.FinitePowerProduct

/-!
# Distance from a filler controls how much mass it can receive

A Bernoulli product pays at least a factor of one half per mismatch from
its raw modal word. The private filler blocks make every filler far from
all other accepted words. A high-mass component therefore cannot use
one filler as its modal center and cheaply supply the other accepted
cells at the same time.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct Distance MotzkinStraus

local instance fillerWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- A Hamming ball satisfies the ordinary triangle bound without using
any positivity or independence assumptions. -/
theorem distance_triangle (a b c : Word n) : distance a c ≤ distance b a + distance b c := by
  have split := distance_overlap b a c
  omega

/-- Rational form of the dyadic bound on a raw singleton. Zero-mass
words and deterministic components satisfy the same inequality. -/
def inversePowerTwo (k : Nat) : QProb := ⟨1,2^k,Nat.pow_pos (by decide)⟩

private theorem product_mono (n : Nat) (p q : Fin n → QProb) (le : ∀ i, QProb.LE (p i) (q i)) :
    QProb.LE (qProduct n p) (qProduct n q) := by
  induction n with
  | zero => exact QProb.le_refl _
  | succ n ih =>
    exact QProb.mul_le_mul (le _) (ih _ _ (fun i => le i.castSucc))

private theorem product_of_halves (n : Nat) (test : Fin n → Bool) :
    QProb.Equiv (qProduct n (fun i => if test i then inversePowerTwo 1 else QProb.one))
      (inversePowerTwo ((List.finRange n).countP test)) := by
  induction n with
  | zero => change QProb.Equiv QProb.one (inversePowerTwo 0); decide
  | succ n ih =>
    rw [qProduct,List.finRange_succ_last]
    simp only [List.countP_append,List.countP_map,List.countP_cons,List.countP_nil,Function.comp_def]
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (ih _)) ?_
    cases flag : test (Fin.last n)
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      exact QProb.one_mul _
    · simp only [if_true]
      simp only [inversePowerTwo,QProb.Equiv,QProb.mul,Nat.pow_succ,Nat.one_mul,Nat.mul_comm 2]

/-- Every mismatching coordinate has its minor probability, at most
one half. Multiplying these coordinate bounds gives the dyadic estimate
even when the raw mode is rejected. -/
theorem component_singleton_le_distance [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (w : Word n) :
    QProb.LE ((model.component z).probVal (singletonEvent w))
      (inversePowerTwo (distance (model.modalWord z) w)) := by
  let mode := model.modalWord z
  let test := fun i => mode i != w i
  let row := fun i => QProb.bernoulliRecord (model.chance z i) (model.bounded z i)
  have point (i : Fin n) : QProb.LE ((row i).probVal (singletonEvent (w i)))
      (if test i then inversePowerTwo 1 else QProb.one) := by
    cases mismatch : test i
    · simp only [Bool.false_eq_true,if_false]
      exact (row i).probVal_le_one _
    · simp only [if_true]
      have flip : w i = !mode i := by
        change (mode i != w i) = true at mismatch
        cases h : mode i <;> cases j : w i <;>
          simp only [h,j] at mismatch ⊢ <;> first | rfl | cases mismatch
      rw [flip]
      exact QProb.le_congr
        (QProb.equiv_symm (modalBit_error (model.chance z i) (model.bounded z i)))
        (QProb.equiv_refl _)
        (minorMass_le_half (model.chance z i) (model.bounded z i))
  have factored := model.component_word z w
  have words := product_of_halves n test
  rw [List.countP_eq_length_filter] at words
  exact QProb.le_congr (QProb.equiv_symm factored) words
    (product_mono n _ _ point)

variable {n : Nat} (graph : Graph (Fin n))

/-- Each private block is two segments of `fillerHalf` positions.
The common split of the segments reflects the layout's equal halves. -/
def fillerSlot (j : Fin (fillerCount graph)) (i : Fin (fillerHalf graph)) : Fin (fillerWidth graph) :=
  ⟨j.val * fillerHalf graph + i.val, by
    have step := Nat.mul_le_mul_right (fillerHalf graph) (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at step
    unfold fillerWidth
    omega⟩

def fillerCoordinate (second : Bool) (j : Fin (fillerCount graph)) (i : Fin (fillerHalf graph)) :
    Fin (dimension graph) :=
  let slot := fillerSlot graph j i
  let middle : Fin (fillerWidth graph+fillerWidth graph) :=
    if second then Fin.natAdd (fillerWidth graph) slot else slot.castAdd (fillerWidth graph)
  (Fin.natAdd (parityFree graph+1+n) middle).castAdd 1

/-- All the listed coordinates belong to this filler's private block. -/
def fillerBlock (j : Fin (fillerCount graph)) : List (Fin (dimension graph)) :=
  ((List.finRange (fillerHalf graph)).map (fillerCoordinate graph false j)) ++
    ((List.finRange (fillerHalf graph)).map (fillerCoordinate graph true j))

theorem fillerBlock_length (j : Fin (fillerCount graph)) :
    (fillerBlock graph j).length = 2*fillerHalf graph := by
  simp only [fillerBlock,List.length_append,List.length_map,List.length_finRange,Nat.two_mul]

theorem fillerBlock_distinct (j : Fin (fillerCount graph)) :
    (fillerBlock graph j).Nodup := by
  have inject (second : Bool) (i k : Fin (fillerHalf graph))
      (same : fillerCoordinate graph second j i = fillerCoordinate graph second j k) : i = k := by
    apply Fin.ext
    have read := congrArg Fin.val same
    cases second <;> simp only [fillerCoordinate,fillerSlot,if_true,if_false,Bool.false_eq_true,
      Fin.val_castAdd,Fin.val_natAdd] at read <;> omega
  rw [fillerBlock,List.nodup_append]
  refine ⟨ConstructivePermutation.nodup_map_of_injective_on _ _
    (fun i _ k _ same => inject false i k same) (finRange_nodup _),
    ConstructivePermutation.nodup_map_of_injective_on _ _
      (fun i _ k _ same => inject true i k same) (finRange_nodup _), ?_⟩
  intro x hx y hy same
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy
  have read := congrArg Fin.val same
  have slot := (fillerSlot graph j i).isLt
  simp only [fillerCoordinate,if_true,if_false,Bool.false_eq_true,Fin.val_castAdd,Fin.val_natAdd] at read
  omega

/-- A position in block `k` reads one in filler `j` exactly when
the two block indices agree. Both copies obey the same arithmetic rule. -/
theorem fillerWord_coordinate (j k : Fin (fillerCount graph)) (second : Bool)
    (i : Fin (fillerHalf graph)) :
    fillerWord graph j (fillerCoordinate graph second k i) = decide (k = j) := by
  cases second <;> simp only [fillerWord,fillerCoordinate,Bool.false_eq_true,if_false,if_true,
    join_left,join_right] <;>
    change decide (((k.val*fillerHalf graph+i.val)/fillerHalf graph) = j.val) = decide (k = j)
  all_goals
    rw [Nat.mul_comm k.val,Nat.mul_add_div (fillerHalf_pos graph),Nat.div_eq_of_lt i.isLt,Nat.add_zero]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩

private theorem parityWord_filler (u : Word (parityFree graph+1)) (second : Bool)
    (j : Fin (fillerCount graph)) (i : Fin (fillerHalf graph)) :
    parityWord graph u (fillerCoordinate graph second j i) = false := by
  simp only [parityWord,fillerCoordinate,join_left,join_right,GraphCode.zeroWord]

private theorem edgeWord_filler (p : Fin n × Fin n) (second : Bool)
    (j : Fin (fillerCount graph)) (i : Fin (fillerHalf graph)) :
    edgeWord graph p (fillerCoordinate graph second j i) = false := by
  simp only [edgeWord,fillerCoordinate,join_left,join_right,GraphCode.zeroWord]

/-- Every filler differs from every other accepted word on its whole
private block. Other fillers have no support on it, and neither the
parity words nor the graph words use any filler coordinate. -/
theorem filler_separated (j : Fin (fillerCount graph)) (w : Word (dimension graph))
    (seen : w ∈ words graph) (different : w ≠ fillerWord graph j) :
    2*fillerHalf graph ≤ distance w (fillerWord graph j) := by
  rw [← fillerBlock_length graph j]
  apply ConstructivePermutation.length_le_of_nodup_subset (fillerBlock_distinct graph j)
  intro k inBlock
  have readings (second : Bool) (i : Fin (fillerHalf graph)) :
      fillerCoordinate graph second j i ∈ differences w (fillerWord graph j) := by
    have filled := fillerWord_coordinate graph j j second i
    rw [decide_eq_true rfl] at filled
    have empty : w (fillerCoordinate graph second j i) = false := by
      simp only [words,List.mem_append,List.mem_map] at seen
      rcases seen with (⟨u,_,rfl⟩ | ⟨p,_,rfl⟩) | ⟨f,_,rfl⟩
      · exact parityWord_filler graph u second j i
      · exact edgeWord_filler graph p second j i
      · have other : j ≠ f := fun same => different (same ▸ rfl)
        exact (fillerWord_coordinate graph f j second i).trans (decide_eq_false other)
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp only [filled,empty]; decide⟩
  rcases List.mem_append.mp inBlock with first | second
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp first
    exact readings false i
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp second
    exact readings true i

/-- A raw mode inside a radius strictly smaller than half the block
length around one filler is at distance greater than half that length
from every other accepted word. This argument also applies if the raw
mode itself is omitted from the code. -/
theorem filler_isolates (center : Word (dimension graph)) (j : Fin (fillerCount graph))
    (near : distance center (fillerWord graph j) < fillerHalf graph)
    (w : Word (dimension graph)) (seen : w ∈ words graph) (different : w ≠ fillerWord graph j) :
    fillerHalf graph ≤ distance center w := by
  have far := filler_separated graph j w seen different
  have travel := distance_triangle w center (fillerWord graph j)
  omega

set_option maxHeartbeats 600000 in
/-- The conservative filler length pays for all accepted words. In
particular, increasing the number of potential filler contributions
cannot erase the cubic-scale graph signal. -/
theorem filler_budget :
    QProb.LE (QProb.scale (codeSize graph) (inversePowerTwo (fillerHalf graph)))
      ⟨2^5,(3*codeSize graph)^5,Nat.pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))⟩ := by
  let N := codeSize graph
  have two : 2 ≤ N := by
    have pos : 0 < anchorCount graph := Nat.pow_pos (by decide)
    change 2 ≤ 2*anchorCount graph+1
    omega
  have power : N ≤ 2^(N-1).log2.succ := by
    have lt := Nat.lt_log2_self (n := N-1)
    omega
  have grows : N^12 ≤ 2^fillerHalf graph := by
    unfold fillerHalf
    rw [Nat.mul_comm 12,Nat.pow_mul]
    exact Nat.pow_le_pow_left power _
  have compared : N*(3*N)^5 ≤ 32*N^12 := by
    rw [Nat.mul_pow]
    have coeff : 3^5 ≤ 32*N^6 :=
      Nat.le_trans (by decide : 3^5 ≤ 32*2^6)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two _))
    calc
      _ = 3^5*N^6 := by rw [Nat.pow_succ N 5]; ac_rfl
      _ ≤ (32*N^6)*N^6 := Nat.mul_le_mul_right _ coeff
      _ = _ := by rw [Nat.mul_assoc,← Nat.pow_add]
  change (N*1)*(3*N)^5 ≤ 2^5*2^fillerHalf graph
  rw [Nat.mul_one]
  exact Nat.le_trans compared (Nat.mul_le_mul_left 32 grows)

section Model

variable {Z : Type u} [DecidableEq Z] (model : Protocol Z (dimension graph)) (z : Z)

/-- Unconditional proposal mass in a single component and singleton. -/
def weightedCell (w : Word (dimension graph)) : QProb :=
  QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent w))

private theorem sum_const_scale (list : List A) (q : QProb) :
    QProb.Equiv (QProb.listSum (list.map (fun _ => q))) (QProb.scale list.length q) := by
  induction list with
  | nil => simp only [List.map_nil,List.length_nil,QProb.Equiv,QProb.listSum,QProb.zero,QProb.scale,
      Nat.zero_mul]
  | cons _ rest ih =>
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl q) ih) ?_
    refine QProb.equiv_trans (QProb.add_mk_same_den q.den q.den_pos q.num (rest.length*q.num)) ?_
    simp only [List.length_cons,QProb.Equiv,QProb.scale,Nat.succ_mul,Nat.add_comm]

/-- The selected component has a substantial accepted share. This
subtracts at most the entire rejection budget from its unconditional
seed mass, so rejected modes and rejected nonedges take the same toll. -/
theorem weightedAcceptance_large
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num) :
    QProb.LE ⟨3,10,by decide⟩
      (QProb.mul (model.seed.pmf z) ((model.component z).probVal (code graph).accept)) := by
  let weight := model.seed.pmf z
  let r := (code graph).labelRejection model z
  let a := QProb.mul weight ((model.component z).probVal (code graph).accept)
  let allowance : QProb := ⟨1,3,by decide⟩
  let lower : QProb := ⟨3,10,by decide⟩
  let N := codeSize graph
  let cut : QProb := ⟨(N-4)*2,3*N,Nat.mul_pos (by decide) (Nat.succ_pos _)⟩
  have onset : QProb.LE cut weight := by
    change ((N-4)*2)*model.seed.record.den ≤ (model.seed.pmf z).num*(3*N)
    rw [Nat.mul_assoc (N-4) 2 model.seed.record.den,Nat.mul_comm (model.seed.pmf z).num]
    exact Nat.le_of_lt large
  have wide : 80 ≤ N := by
    have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
    change 200*(edgeCount graph+5) ≤ 3*N at radius
    omega
  have budget : QProb.LE (QProb.add lower allowance) cut := by
    change 19*(3*N) ≤ ((N-4)*2)*30
    omega
  have cap := (QProb.le_listSum_of_mem _ (List.mem_map_of_mem
    (f := (code graph).labelRejection model) listed))
  have rejectBound : QProb.LE r allowance :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans
      ((code graph).labelRejection_sum model) (rejection_exact graph model exactRate)) cap
  have partition := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_add_distrib weight _ _))
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ((⟨model.component z⟩ : Distro _).probVal_complement_balance (code graph).accept)) (QProb.mul_one weight))
  change QProb.Equiv (QProb.add a r) weight at partition
  have lift := QProb.le_trans budget (QProb.le_trans onset
    (QProb.le_congr partition (QProb.equiv_refl _)
      (QProb.add_le_add (QProb.le_refl a) rejectBound)))
  apply (SignedRatio.toSignedRatio_le_iff _ _).mp
  apply (SignedRatio.add_le_add_right_iff _ _ allowance.toSignedRatio).mp
  simpa only [QProb.toSignedRatio_add] using (SignedRatio.toSignedRatio_le_iff _ _).mpr lift

/-- At each accepted cell, a component can contribute at most the
entire unconditional mass. The proof sums over the actual seed grid. -/
theorem weightedCell_le_cellMass (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) (w : Word (dimension graph)) (seen : w ∈ words graph) :
    QProb.LE (weightedCell graph model z w) (cellMass graph) := by
  let f := fun y => weightedCell graph model y w
  have whole := QProb.equiv_trans (model.proposal_event (singletonEvent w))
    (QProb.equiv_refl (QProb.listSum (model.grid.cells.map f)))
  exact QProb.le_congr (QProb.equiv_refl _)
    (QProb.equiv_trans (QProb.equiv_symm whole) (cellMass_exact graph model fit exactRate w seen))
    (QProb.le_listSum_of_mem _ (List.mem_map_of_mem listed))

private theorem half_power_antitone {i j : Nat} (order : i ≤ j) :
    QProb.LE (inversePowerTwo j) (inversePowerTwo i) := by
  change 1*2^i ≤ 1*2^j
  exact Nat.mul_le_mul_left 1 (Nat.pow_le_pow_right (by decide) order)

theorem weightedCell_le_distance (w : Word (dimension graph)) :
    QProb.LE (weightedCell graph model z w)
      (inversePowerTwo (distance (model.modalWord z) w)) := by
  have small := QProb.mul_le_mul (model.seed.record.probVal_le_one (singletonEvent z))
    (component_singleton_le_distance model z w)
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) small

private theorem sum_selected_cell (w : Word (dimension graph)) (seen : w ∈ words graph) :
    QProb.Equiv (QProb.listSum ((words graph).map (fun v => if v = w then cellMass graph else QProb.zero)))
      (cellMass graph) := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum,List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr (words graph) _
    (fun v => if v = w then (cellMass graph).toSignedRatio else SignedRatio.zero) (fun v => ?_))
    (SignedRatio.listSum_list_select (words graph) w (fun _ => (cellMass graph).toSignedRatio) (words_nodup graph) seen)
  by_cases same : v = w
  · simp only [Function.comp_apply,if_pos same]
    exact SignedRatio.equiv_refl _
  · simp only [Function.comp_apply,if_neg same,QProb.toSignedRatio_zero]
    exact SignedRatio.equiv_refl _

private theorem wide_code : 80 ≤ codeSize graph := by
  have radius := ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.2.1
  change 200*(edgeCount graph+5) ≤ 3*codeSize graph at radius
  omega

set_option maxHeartbeats 600000 in
private theorem cell_plus_filler_small :
    ¬ QProb.LE ⟨1,4,by decide⟩
      (QProb.add (cellMass graph) (QProb.scale (codeSize graph) (inversePowerTwo (fillerHalf graph)))) := by
  let N := codeSize graph
  have wide := wide_code graph
  change 80 ≤ N at wide
  have tiny : QProb.LE ⟨2^5,(3*N)^5,Nat.pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))⟩ (cellMass graph) := by
    change 2^5*(3*N) ≤ 2*(3*N)^5
    have order : 2^4 ≤ (3*N)^4 := Nat.pow_le_pow_left (by omega) _
    calc
      2^5*(3*N) = 2*(2^4*(3*N)) := by rw [← Nat.mul_assoc 2 (2^4) (3*N)]
      _ ≤ 2*((3*N)^4*(3*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ order)
      _ = 2*(3*N)^5 := congrArg (fun x => 2*x) (Nat.pow_succ (3*N) 4).symm
  have both := QProb.add_le_add (QProb.le_refl (cellMass graph))
    (QProb.le_trans (filler_budget graph) tiny)
  have same := QProb.add_mk_same_den (3*N) (cellMass graph).den_pos 2 2
  have upper := QProb.le_congr (QProb.equiv_refl _) same both
  intro impossible
  have bad := QProb.le_trans impossible upper
  change 1*(3*N) ≤ 4*4 at bad
  omega

set_option maxHeartbeats 900000 in
/-- If the label supplies at least a quarter of all proposals to the
accepted code, its raw mode cannot be close to any filler. Each close
filler by itself receives at most one uniform cell mass, and every
other word would be too far from the same raw mode. -/
theorem filler_mode_far (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (substantial : QProb.LE ⟨1,4,by decide⟩
      (QProb.mul (model.seed.pmf z) ((model.component z).probVal (code graph).accept)))
    (j : Fin (fillerCount graph)) :
    fillerHalf graph ≤ distance (model.modalWord z) (fillerWord graph j) := by
  let anchor := fillerWord graph j
  let weight := model.seed.pmf z
  let r := model.component z
  let tiny := inversePowerTwo (fillerHalf graph)
  have seen : anchor ∈ words graph := List.mem_append_right _
    (List.mem_map_of_mem (List.mem_finRange j))
  by_cases near : distance (model.modalWord z) anchor < fillerHalf graph
  · have carrier := QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl weight) (r.probVal_membership_equiv_listSum _ (words_nodup graph)))
      (QProb.mul_listSum weight ((words graph).map (fun w => r.probVal (singletonEvent w))))
    rw [List.map_map] at carrier
    have upper := QProb.listSum_map_mono (words graph) (weightedCell graph model z)
      (fun v => QProb.add (if v = anchor then cellMass graph else QProb.zero) tiny)
      (fun w inCode => by
        change QProb.LE (weightedCell graph model z w)
          (QProb.add (if w = anchor then cellMass graph else QProb.zero) tiny)
        by_cases same : w = anchor
        · rw [if_pos same]
          exact QProb.le_trans (weightedCell_le_cellMass graph model z fit exactRate listed w inCode)
            (QProb.le_add_left (cellMass graph) tiny)
        · rw [if_neg same]
          refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))) ?_
          exact QProb.le_trans (weightedCell_le_distance graph model z w)
            (half_power_antitone (filler_isolates graph _ j near w inCode same)))
    have scale := sum_const_scale (words graph) tiny
    rw [words_length] at scale
    have collected := QProb.equiv_trans (QProb.listSum_map_add (words graph)
      (fun v => if v = anchor then cellMass graph else QProb.zero) (fun _ => tiny))
      (QProb.add_congr (sum_selected_cell graph anchor seen)
        scale)
    have acceptBound := QProb.le_congr (QProb.equiv_symm carrier) collected upper
    exact False.elim (cell_plus_filler_small graph (QProb.le_trans substantial acceptBound))
  · exact Nat.le_of_not_gt near

/-- All the label's filler contributions together are at most `λ^5`.
The argument counts only selected singleton masses; other rejected
proposals remain in the original rejection budget. -/
theorem weightedFiller_le (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (substantial : QProb.LE ⟨1,4,by decide⟩
      (QProb.mul (model.seed.pmf z) ((model.component z).probVal (code graph).accept))) :
    QProb.LE (QProb.listSum ((List.finRange (fillerCount graph)).map
      (fun j => weightedCell graph model z (fillerWord graph j))))
      ⟨2^5,(3*codeSize graph)^5,Nat.pow_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))⟩ := by
  let indices := List.finRange (fillerCount graph)
  let upper := inversePowerTwo (fillerHalf graph)
  have each := QProb.listSum_map_mono indices (fun j => weightedCell graph model z (fillerWord graph j))
    (fun _ => upper) (fun j _ => QProb.le_trans (weightedCell_le_distance graph model z _)
      (half_power_antitone (filler_mode_far graph model z fit exactRate listed substantial j)))
  have count : indices.length ≤ codeSize graph := by
    simp only [indices,List.length_finRange,fillerCount,codeSize]
    omega
  have scaled : QProb.LE (QProb.scale indices.length upper) (QProb.scale (codeSize graph) upper) := by
    change (indices.length*1)*upper.den ≤ ((codeSize graph)*1)*upper.den
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count)
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (sum_const_scale _ _) each)
    (QProb.le_trans scaled (filler_budget graph))

end Model

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
