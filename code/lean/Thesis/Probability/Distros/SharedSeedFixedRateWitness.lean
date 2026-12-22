import Thesis.Probability.Distros.SharedSeedFixedRateWitnessCalibration
import Thesis.Probability.Distros.SharedSeedFixedRateRepair
import Thesis.Probability.Distros.SharedSeedFixedRateOutside

/-!
# An exact rational proposal at the fixed rejection rate

The selected component supplies one full cell on every parity word,
and supplies the clique edge masses without exceeding a cell cap.
All remaining accepted mass is supplied by deterministic labels.
The entire rejected mass is that of the selected product, including
its nonedge proposals and the proposals omitted by the gate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open FiniteProbRecord FiniteProduct MotzkinStraus

local instance cliqueWitnessWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) (clique : List (Fin n))
  (positive : 0 < clique.length)

private abbrev odds := witnessOdds graph clique positive
private abbrev keep := witnessKeep graph clique positive
private abbrev heavy := witnessHeavy graph clique positive
private abbrev raw := Code.productProposal (witnessBias graph (odds graph clique positive) (keep graph clique positive))
  (witnessBias_bounded graph (odds graph clique positive) (keep graph clique positive))

/-- Weighted raw probability of one literal codebook cell. -/
def witnessWeightedCell (w : Word (dimension graph)) : QProb :=
  QProb.mul (heavy graph clique positive) ((raw graph clique positive).probVal (singletonEvent w))

theorem witness_parity_cell (many : 2 ≤ n) (valid : graph.Clique clique) (u : Word (parityFree graph+1)) :
    QProb.Equiv (witnessWeightedCell graph clique positive (parityWord graph u)) (cellMass graph) :=
  QProb.equiv_trans (witness_calibrated_cell graph (odds graph clique positive) (keep graph clique positive)
    (heavy graph clique positive) (witnessKeep_bounded graph clique positive many valid)
    (witnessKeep_calibrated graph clique positive) u GraphCode.zeroWord)
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (wordOdds_zero (odds graph clique positive)))
      (QProb.mul_one _))

theorem witness_edge_cell (many : 2 ≤ n) (valid : graph.Clique clique)
    (i j : Fin n) (edge : (i,j) ∈ GraphCode.edges graph) :
    QProb.Equiv (witnessWeightedCell graph clique positive (edgeWord graph (i,j)))
      (QProb.mul (cellMass graph) (QProb.mul (odds graph clique positive i) (odds graph clique positive j))) :=
  QProb.equiv_trans (witness_calibrated_cell graph (odds graph clique positive) (keep graph clique positive)
    (heavy graph clique positive) (witnessKeep_bounded graph clique positive many valid)
    (witnessKeep_calibrated graph clique positive) GraphCode.zeroWord (GraphCode.pairWord i j))
    (QProb.mul_congr (QProb.equiv_refl _) (wordOdds_pair (odds graph clique positive) i j
      (Fin.ne_of_lt ((GraphCode.mem_edges graph i j).mp edge).1)))

theorem witness_filler_cell (j : Fin (fillerCount graph)) :
    QProb.Equiv (witnessWeightedCell graph clique positive (fillerWord graph j)) QProb.zero :=
  QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
    (witness_filler_rejected graph (odds graph clique positive) (keep graph clique positive) j))
    (by simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul])

private theorem reference_one : QProb.LE (referenceOdds graph) QProb.one := by
  have pos : 0 < 2 ^ parityFree graph := Nat.pow_pos (by decide)
  change 0 < anchorCount graph at pos
  change 1*1 ≤ 1*(4*anchorCount graph)
  omega

/-- Each deterministic correction has nonnegative mass. No product
atom at a rejected word is included in this cell cap argument. -/
theorem witness_cells_cap (many : 2 ≤ n) (valid : graph.Clique clique)
    (w : Word (dimension graph)) (seen : w ∈ words graph) :
    QProb.LE (witnessWeightedCell graph clique positive w) (cellMass graph) := by
  simp only [words,List.mem_append,List.mem_map] at seen
  rcases seen with (⟨u,_,rfl⟩ | ⟨⟨i,j⟩,active,rfl⟩) | ⟨j,_,rfl⟩
  · exact Nat.le_of_eq (witness_parity_cell graph clique positive many valid u)
  · have row (v : Fin n) := QProb.le_trans (witnessOdds_le_reference graph clique positive v) (reference_one graph)
    have bounded := QProb.mul_le_mul (QProb.le_refl (cellMass graph)) (QProb.mul_le_mul (row i) (row j))
    have endAt := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (cellMass graph))
      (QProb.mul_one QProb.one)) (QProb.mul_one (cellMass graph))
    exact QProb.le_congr (QProb.equiv_symm (witness_edge_cell graph clique positive many valid i j active))
      endAt bounded
  · exact QProb.le_congr (QProb.equiv_symm (witness_filler_cell graph clique positive j))
      (QProb.equiv_refl _) (QProb.zero_le _)

private theorem sum_const_scale (list : List A) (q : QProb) :
    QProb.Equiv (QProb.listSum (list.map (fun _ => q))) (QProb.scale list.length q) := by
  have raw := QProb.listSum_mk_same_den q.den q.den_pos (list.map (fun _ => q.num))
  rw [List.map_map,List.map_const',List.sum_replicate_nat] at raw
  exact raw

set_option maxHeartbeats 650000 in
/-- The selected product's total contribution to the outside cells is
precisely its rational edge transfer. All filler contributions vanish. -/
theorem witness_outside_transfer (many : 2 ≤ n) (valid : graph.Clique clique) :
    QProb.Equiv (QProb.listSum ((outsideWords graph).map (witnessWeightedCell graph clique positive)))
      (witnessTransfer graph clique positive) := by
  let f := witnessWeightedCell graph clique positive
  let e := GraphCode.edges graph
  let js := List.finRange (fillerCount graph)
  let c := cellMass graph
  have graphs := qprob_listSum_map_congr_on_mem e (fun s => f (edgeWord graph s))
    (fun s => QProb.mul c (QProb.mul (odds graph clique positive s.1) (odds graph clique positive s.2)))
    (fun ⟨i,j⟩ active => witness_edge_cell graph clique positive many valid i j active)
  have distributed := QProb.mul_listSum c (e.map (fun s =>
    QProb.mul (odds graph clique positive s.1) (odds graph clique positive s.2)))
  rw [List.map_map] at distributed
  have graphSum := QProb.equiv_trans graphs (QProb.equiv_trans (QProb.equiv_symm distributed)
    (QProb.mul_congr (QProb.equiv_refl c) (witnessOdds_edge_sum graph clique positive valid)))
  have fillers := qprob_listSum_map_congr_on_mem js (fun s => f (fillerWord graph s)) (fun _ => QProb.zero)
    (fun s _ => witness_filler_cell graph clique positive s)
  have empty : QProb.Equiv (QProb.scale js.length QProb.zero) QProb.zero := by
    simp only [QProb.Equiv,QProb.scale,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  have noFiller := QProb.equiv_trans fillers (QProb.equiv_trans (sum_const_scale _ _) empty)
  unfold outsideWords
  rw [List.map_append,List.map_map,List.map_map]
  exact QProb.equiv_trans (QProb.listSum_append _ _)
    (QProb.equiv_trans (QProb.add_congr graphSum noFiller) (QProb.add_zero _))

set_option maxHeartbeats 650000 in
private theorem witness_weighted_acceptance (many : 2 ≤ n) (valid : graph.Clique clique) :
    QProb.Equiv (QProb.mul (heavy graph clique positive) ((raw graph clique positive).probVal (code graph).accept))
      (QProb.add (parityCapacity graph) (witnessTransfer graph clique positive)) := by
  let q := heavy graph clique positive
  let r := raw graph clique positive
  let f := witnessWeightedCell graph clique positive
  let a := (Parity.code (parityFree graph)).grid.cells
  let c := cellMass graph
  have all := QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl q) (r.probVal_membership_equiv_listSum (words graph) (words_nodup graph)))
    (QProb.mul_listSum q ((words graph).map (fun w => r.probVal (singletonEvent w))))
  simp only [List.map_map,Function.comp_def] at all
  have divided : QProb.Equiv (QProb.listSum ((words graph).map f))
      (QProb.add (QProb.listSum ((parityWords graph).map f)) (QProb.listSum ((outsideWords graph).map f))) := by
    rw [words_partition,List.map_append]
    exact QProb.listSum_append _ _
  have anchors := qprob_listSum_map_congr_on_mem a (fun u => f (parityWord graph u)) (fun _ => c)
    (fun u _ => witness_parity_cell graph clique positive many valid u)
  have parityCount := sum_const_scale a c
  rw [Parity.code_size] at parityCount
  refine QProb.equiv_trans all (QProb.equiv_trans divided ?_)
  refine QProb.add_congr ?_ (witness_outside_transfer graph clique positive many valid)
  simp only [parityWords,List.map_map,Function.comp_def]
  exact QProb.equiv_trans anchors parityCount

set_option maxHeartbeats 550000 in
private theorem witness_weighted_rejection (many : 2 ≤ n) (valid : graph.Clique clique) :
    QProb.Equiv (QProb.mul (heavy graph clique positive)
      ((raw graph clique positive).probVal (complement (code graph).accept))) ⟨1,3,by decide⟩ := by
  let W := heavy graph clique positive
  let a := parityCapacity graph
  let b := witnessTransfer graph clique positive
  let r := raw graph clique positive
  let third : QProb := ⟨1,3,by decide⟩
  have both := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_add_distrib W _ _))
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl W)
      ((⟨r⟩ : Distro _).probVal_complement_balance (code graph).accept)) (QProb.mul_one _))
  have accepted := witness_weighted_acceptance graph clique positive many valid
  have combine := QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm accepted) (QProb.equiv_refl _)) both
  have baseline : QProb.Equiv (QProb.add a third) (anchorWeight graph) := by
    let N := codeSize graph
    let M := anchorCount graph
    change ((M*2)*3+1*(3*N))*(3*N) = (2*N-1)*((3*N)*3)
    have count : (M*2)*3+1*(3*N) = (2*N-1)*3 := by
      change M*2*3+1*(3*(2*M+1)) = (2*(2*M+1)-1)*3
      omega
    rw [count]
    ac_rfl
  have arranged : QProb.Equiv (QProb.add (QProb.add a b) third) W := by
    refine QProb.equiv_trans (QProb.add_assoc _ _ _) ?_
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl a) (QProb.add_comm _ _)) ?_
    refine QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc _ _ _)) ?_
    exact QProb.add_congr baseline (QProb.equiv_refl _)
  exact QProb.add_cancel_left (QProb.equiv_trans combine (QProb.equiv_symm arranged))

/-- A rational feasible clique witness, using precisely the declared
independent kernel and deterministic residual corrections. -/
def cliqueWitness : Protocol (Word (dimension graph)) (dimension graph) :=
  (code graph).correctedProduct (baselineCenter graph)
    (witnessBias graph (odds graph clique positive) (keep graph clique positive))
    (witnessBias_bounded graph (odds graph clique positive) (keep graph clique positive))
    (baselineCenter_in graph)

/-- The witness has exact rate, uniform accepted law, and the declared
correction masses on the original codebook. -/
theorem cliqueWitness_certified (many : 2 ≤ n) (valid : graph.Clique clique) :
    RepairCertified (code graph) (baselineCenter graph)
      (witnessBias graph (odds graph clique positive) (keep graph clique positive))
      (witnessBias_bounded graph (odds graph clique positive) (keep graph clique positive))
      (heavy graph clique positive) (cellMass graph) (cliqueWitness graph clique positive) := by
  apply corrected_at_fixed_rate (seen := baselineCenter_in graph)
  · exact witnessHeavy_live graph clique positive
  · exact Nat.zero_lt_two
  · exact witness_cells_cap graph clique positive many valid
  · exact witness_parity_cell graph clique positive many valid GraphCode.zeroWord
  · rw [code_size]
    change (codeSize graph*2)*3 = 2*(3*codeSize graph)
    ac_rfl
  · exact witness_weighted_rejection graph clique positive many valid

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
