import Thesis.Probability.Distros.SharedSeedFixedRateAnchor
import Thesis.Probability.Distros.SharedSeedFlipPairs
import Thesis.Probability.FiniteProductSupportLaw

/-!
# Vertex odds and the graph contribution

Positive mass on the all-zero vertex block permits odds relative to
zero. This does not require the raw modal vertex block to be zero.
Writing the edge masses with the same all-zero coefficient exposes
the Motzkin–Straus objective, while the independent product's total
mass accounts for every vertex proposal, accepted or rejected.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance oddsWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The graph objective read on the literal list of increasing edges.
The forward and reverse orientations are reconciled on the already
ordered finite vertex alphabet. -/
theorem graph_edge_objective {n : Nat} (graph : Graph (Fin n)) (odds : Fin n → QProb) :
    QProb.Equiv (QProb.listSum ((GraphCode.edges graph).map (fun p => QProb.mul (odds p.1) (odds p.2))))
      (graph.rationalObjective ((List.finRange n).map (fun i => (i,odds i)))) := by
  have increasing (n : Nat) : (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
    induction n with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      rw [List.finRange_succ]
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro b hb
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
        exact Nat.succ_pos i.val
      · exact List.Pairwise.map Fin.succ (fun _ _ h => Nat.succ_lt_succ h) ih
  have orientation (xs : List (Fin n)) (ordered : xs.Pairwise (· < ·)) (a b : Fin n)
      (seen : (a,b) ∈ graph.edgePairs xs) : a < b := by
    induction xs with
    | nil => cases seen
    | cons h t ih =>
      rw [Graph.edgePairs,List.mem_append] at seen
      rcases seen with first | tail
      · obtain ⟨second,mem,same⟩ := List.mem_map.mp first
        cases same
        exact (List.pairwise_cons.mp ordered).1 _ (List.mem_filter.mp mem).1
      · exact ih (List.pairwise_cons.mp ordered).2 tail
  have edgeNodup : (GraphCode.edges graph).Nodup := by
    unfold GraphCode.edges
    apply List.Pairwise.filter
    have flattened (xs : List (Fin n)) :
        (xs.flatMap fun a => (List.finRange n).map (fun b => (a,b))) =
          ConstructivePermutation.pairList xs (List.finRange n) := by
      induction xs with
      | nil => rfl
      | cons x rest ih => simp only [List.flatMap_cons,ConstructivePermutation.pairList,ih]
    rw [flattened]
    exact ConstructivePermutation.pairList_nodup _ _ (finRange_nodup n) (finRange_nodup n)
  have same := ConstructivePermutation.perm_of_nodup_mem_iff _ _ edgeNodup
    (graph.edgePairs_nodup (finRange_nodup n)) (by
      intro ⟨a,b⟩
      rw [GraphCode.mem_edges]
      constructor
      · intro ⟨ab,active⟩
        rcases graph.edgePairs_complete (List.mem_finRange a) (List.mem_finRange b) active with yes | no
        · exact yes
        · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt ab) (orientation _ (increasing n) b a no))
      · intro yes
        exact ⟨orientation _ (increasing n) a b yes,(graph.mem_edgePairs yes).2.2⟩)
  exact QProb.equiv_trans (QProb.listSum_perm (same.map _))
    (QProb.equiv_symm (graph.rationalObjective_edgePairs _ odds))

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

private def vertexChance (i : Fin n) : QProb := (vertexKernel graph model).chance z i
private def vertexZero (i : Fin n) : QProb := otherMass (vertexChance graph model z i)

private def vertexPMF (w : Word n) : QProb :=
  ((vertexKernel graph model).component z).probVal (singletonEvent w)

private theorem zero_factor :
    QProb.Equiv (vertexPMF graph model z GraphCode.zeroWord) (qProduct n (vertexZero graph model z)) :=
  QProb.equiv_trans ((vertexKernel graph model).component_word z GraphCode.zeroWord)
    (qProduct_congr n (fun i => bitLaw_pmf_false _ ((vertexKernel graph model).bounded z i)))

/-- The non-parity factor has positive numerator for the dominant
seed, so each vertex has positive probability of being zero. -/
theorem vertexZero_positive (live : 0 < (anchorPrefactor graph model z).num)
    (i : Fin n) : 0 < (vertexZero graph model z i).num := by
  have vertexLive : 0 < (vertexPMF graph model z GraphCode.zeroWord).num := by
    apply Nat.pos_of_ne_zero
    intro zero
    change 0 < (((model.seed.pmf z).num*(vertexPMF graph model z GraphCode.zeroWord).num)*_)*_ at live
    rw [zero,Nat.mul_zero,Nat.zero_mul,Nat.zero_mul] at live
    exact (Nat.not_lt_zero _) live
  have productLive := (QProb.equiv_num_pos_iff (zero_factor graph model z)).mp vertexLive
  exact (qProduct_num_pos_iff _ _).mp productLive i

/-- Rational true-to-false odds, defined whenever the component's
non-parity zero event is supported. -/
def vertexOdds (live : 0 < (anchorPrefactor graph model z).num) (i : Fin n) : QProb :=
  QProb.div (vertexChance graph model z i) (vertexZero graph model z i)
    (vertexZero_positive graph model z live i)

def oddsSum (live : 0 < (anchorPrefactor graph model z).num) : QProb :=
  QProb.listSum ((List.finRange n).map (vertexOdds graph model z live))

private theorem product_pair (weights : Fin n → QProb) (i j : Fin n) (apart : i ≠ j) :
    QProb.Equiv (qProduct n (fun k => if GraphCode.pairWord i j k then weights k else QProb.one))
      (QProb.mul (weights i) (weights j)) := by
  let left := fun k => if k = i then weights i else QProb.one
  let right := fun k => if k = j then weights j else QProb.one
  have split : ∀ k, QProb.Equiv
      (if GraphCode.pairWord i j k then weights k else QProb.one) (QProb.mul (left k) (right k)) := by
    intro k
    by_cases ki : k = i
    · subst k
      simp only [GraphCode.pairWord,true_or,decide_true,if_true,left,right,if_neg apart]
      exact QProb.equiv_symm (QProb.mul_one _)
    · by_cases kj : k = j
      · subst k
        simp only [GraphCode.pairWord,or_true,decide_true,if_true,left,right,if_neg ki]
        exact QProb.equiv_symm (QProb.one_mul _)
      · have neither : ¬ (k = i ∨ k = j) := fun h => h.elim ki kj
        simp only [GraphCode.pairWord,decide_eq_false neither,Bool.false_eq_true,if_false,left,right,if_neg ki,if_neg kj]
        exact QProb.equiv_symm (QProb.mul_one _)
  refine QProb.equiv_trans (qProduct_congr n split) ?_
  refine QProb.equiv_trans (qProduct_pointwise_mul n left right) ?_
  exact QProb.mul_congr (qProduct_singleton n i _) (qProduct_singleton n j _)

private theorem vertex_pair_factor (live : 0 < (anchorPrefactor graph model z).num) (i j : Fin n)
    (apart : i ≠ j) : QProb.Equiv (vertexPMF graph model z (GraphCode.pairWord i j))
      (QProb.mul (vertexPMF graph model z GraphCode.zeroWord)
        (QProb.mul (vertexOdds graph model z live i) (vertexOdds graph model z live j))) := by
  let p := vertexKernel graph model
  let word := GraphCode.pairWord i j
  let row := fun k => (bitLaw (p.chance z k) (p.bounded z k)).pmf (word k)
  let odds := vertexOdds graph model z live
  let multiplier := fun k => if word k then odds k else QProb.one
  let zeros := vertexZero graph model z
  have localFactor (k : Fin n) : QProb.Equiv (row k) (QProb.mul (zeros k) (multiplier k)) := by
    cases h : word k
    · simp only [row,multiplier,h,Bool.false_eq_true,if_false]
      exact QProb.equiv_trans (bitLaw_pmf_false _ (p.bounded z k)) (QProb.equiv_symm (QProb.mul_one _))
    · simp only [row,multiplier,h,if_true]
      exact QProb.equiv_trans (bitLaw_pmf_true _ (p.bounded z k))
        (QProb.equiv_symm (QProb.mul_div_cancel _ _ (vertexZero_positive graph model z live k)))
  refine QProb.equiv_trans (p.component_word z word) ?_
  refine QProb.equiv_trans (qProduct_congr n localFactor) ?_
  refine QProb.equiv_trans (qProduct_pointwise_mul n zeros multiplier) ?_
  exact QProb.mul_congr (QProb.equiv_symm (zero_factor graph model z)) (product_pair odds i j apart)

/-- All edges use exactly their two odds times the mass of the
all-zero word. It is the same coefficient for every edge. -/
theorem weighted_edge_factor (live : 0 < (anchorPrefactor graph model z).num)
    (i j : Fin n) (apart : i ≠ j) :
    QProb.Equiv (weightedCell graph model z (edgeWord graph (i,j)))
      (QProb.mul (weightedCell graph model z (parityWord graph GraphCode.zeroWord))
        (QProb.mul (vertexOdds graph model z live i) (vertexOdds graph model z live j))) := by
  have edge := weighted_cell_blocks graph model z GraphCode.zeroWord (GraphCode.pairWord i j)
    GraphCode.zeroWord GraphCode.zeroWord
  have central := weighted_cell_blocks graph model z GraphCode.zeroWord GraphCode.zeroWord
    GraphCode.zeroWord GraphCode.zeroWord
  refine QProb.equiv_trans edge ?_
  refine QProb.equiv_trans (QProb.mul_congr (QProb.mul_congr (QProb.mul_congr
    (QProb.equiv_refl _) (vertex_pair_factor graph model z live i j apart)) (QProb.equiv_refl _))
      (QProb.equiv_refl _)) ?_
  refine QProb.equiv_trans ?_ (QProb.mul_congr (QProb.equiv_symm central) (QProb.equiv_refl _))
  have regroup (w p v f g o : QProb) :
      QProb.Equiv (QProb.mul (QProb.mul (QProb.mul (QProb.mul w p) (QProb.mul v o)) f) g)
        (QProb.mul (QProb.mul (QProb.mul (QProb.mul (QProb.mul w p) v) f) g) o) := by
    simp only [QProb.Equiv,QProb.mul]
    ac_rfl
  exact regroup _ _ (vertexPMF graph model z GraphCode.zeroWord) _ _ _


set_option maxHeartbeats 600000 in
/-- Homogeneous Motzkin–Straus bound on the accepted graph mass of the
selected component. The product's total vertex odds appear without
division, so zero odds require no exceptional normalization. -/
theorem graphMass_le_odds (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) (live : 0 < (anchorPrefactor graph model z).num)
    (k : Nat) (kPos : 0 < k) (cliqueBound : ∀ xs, graph.Clique xs → xs.length ≤ k) :
    QProb.LE (graphMass graph model z) (QProb.mul (cellMass graph)
      (QProb.mul ⟨k-1,2*k,Nat.mul_pos (by decide) kPos⟩
        (QProb.mul (oddsSum graph model z live) (oddsSum graph model z live)))) := by
  let odds := vertexOdds graph model z live
  let o := fun (e : Fin n × Fin n) => QProb.mul (odds e.1) (odds e.2)
  let center := parityWord graph GraphCode.zeroWord
  let coeff := weightedCell graph model z center
  let edges := GraphCode.edges graph
  have seen : center ∈ words graph := List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem ((Parity.mem_cells GraphCode.zeroWord).mpr (odd_zero _))))
  have capped := weightedCell_le_cellMass graph model z fit exactRate listed center seen
  have pull := QProb.mul_listSum coeff (edges.map o)
  rw [List.map_map] at pull
  have sumEq := QProb.equiv_trans (qprob_listSum_map_congr_on_mem edges
    (fun e => weightedCell graph model z (edgeWord graph e)) (fun e => QProb.mul coeff (o e))
    (fun ⟨i,j⟩ mem => weighted_edge_factor graph model z live i j
      (Fin.ne_of_lt ((GraphCode.mem_edges graph i j).mp mem).1))) (QProb.equiv_symm pull)
  have graphEq := QProb.equiv_trans sumEq (QProb.mul_congr (QProb.equiv_refl _) (graph_edge_objective graph odds))
  have totals (xs : List (Fin n)) :
      Graph.rationalTotal (xs.map (fun i => (i,odds i))) = QProb.listSum (xs.map odds) := by
    simp only [Graph.rationalTotal,List.map_map,Function.comp_def]
  have bounded := graph.rational_homogeneous_bound ((List.finRange n).map (fun i => (i,odds i))) k kPos cliqueBound
  rw [totals] at bounded
  exact QProb.le_congr (QProb.equiv_symm graphEq) (QProb.equiv_refl _) (QProb.mul_le_mul capped bounded)

private theorem product_one_add_ge_sum (n : Nat) (terms : Fin n → QProb) :
    QProb.LE (QProb.add QProb.one (QProb.listSum ((List.finRange n).map terms)))
      (qProduct n (fun i => QProb.add QProb.one (terms i))) := by
  induction n with
  | zero => exact QProb.le_congr (QProb.equiv_symm (QProb.add_zero _)) (QProb.equiv_refl _) (QProb.le_refl _)
  | succ n ih =>
    let t := terms (Fin.last n)
    let S := QProb.listSum ((List.finRange n).map (fun i => terms i.castSucc))
    let P := qProduct n (fun i => QProb.add QProb.one (terms i.castSucc))
    let baseline := QProb.add QProb.one (QProb.add S t)
    have compiled : QProb.Equiv (QProb.listSum ((List.finRange (n+1)).map terms)) (QProb.add S t) := by
      rw [List.finRange_succ_last,List.map_append,List.map_map,List.map_cons,List.map_nil]
      exact QProb.equiv_trans (QProb.listSum_append _ _) (QProb.add_congr (QProb.equiv_refl _) (QProb.add_zero _))
    have expansion (t S : QProb) :
        QProb.Equiv (QProb.mul (QProb.add QProb.one t) (QProb.add QProb.one S))
          (QProb.add (QProb.add QProb.one (QProb.add S t)) (QProb.mul t S)) := by
      simp only [QProb.Equiv,QProb.mul,QProb.one,QProb.add,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
      ac_rfl
    have swell : QProb.LE baseline (QProb.mul (QProb.add QProb.one t) (QProb.add QProb.one S)) :=
      QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (expansion t S)) (QProb.le_add_left _ _)
    refine QProb.le_congr (QProb.equiv_symm (QProb.add_congr (QProb.equiv_refl _) compiled))
      (QProb.equiv_refl _) ?_
    change QProb.LE baseline (QProb.mul (QProb.add QProb.one t) P)
    exact QProb.le_trans swell (QProb.mul_le_mul (QProb.le_refl _) (ih _))

/-- Multiplying the zero-vertex mass by the complete odds polynomial
recovers the whole vertex law. This identity includes all nonedge
outcomes and every higher-cardinality vertex word. -/
theorem vertexOdds_normalization (live : 0 < (anchorPrefactor graph model z).num) :
    QProb.Equiv (QProb.mul (vertexPMF graph model z GraphCode.zeroWord)
      (qProduct n (fun i => QProb.add QProb.one (vertexOdds graph model z live i)))) QProb.one := by
  let zeros := vertexZero graph model z
  let odds := vertexOdds graph model z live
  let row := fun i => QProb.add QProb.one (odds i)
  have each (i : Fin n) : QProb.Equiv (QProb.mul (zeros i) (row i)) QProb.one := by
    let chance := vertexChance graph model z i
    have norm : QProb.Equiv (QProb.add (zeros i) chance) QProb.one := by
      refine QProb.equiv_trans (QProb.add_mk_same_den chance.den chance.den_pos
        (chance.den-chance.num) chance.num) ?_
      change ((chance.den-chance.num)+chance.num)*1 = 1*chance.den
      have bounded : chance.num ≤ chance.den := num_le_den ((vertexKernel graph model).bounded z i)
      rw [Nat.sub_add_cancel bounded,Nat.mul_one,Nat.one_mul]
    exact QProb.equiv_trans (QProb.mul_add_distrib _ _ _)
      (QProb.equiv_trans (QProb.add_congr (QProb.mul_one _) (QProb.mul_div_cancel _ _
        (vertexZero_positive graph model z live i))) norm)
  refine QProb.equiv_trans (QProb.mul_congr (zero_factor graph model z) (QProb.equiv_refl _)) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (qProduct_pointwise_mul n zeros row)) ?_
  exact QProb.equiv_trans (qProduct_congr n each) (qProduct_one n)

/-- All vertex odds use the same product budget. Rejected nonedges
cannot be erased by renormalizing the graph subevent. In particular
the selected seed weight bounds `K(1+sum t_i)`. -/
theorem vertexOdds_budget (live : 0 < (anchorPrefactor graph model z).num) :
    QProb.LE (QProb.mul (anchorPrefactor graph model z) (QProb.add QProb.one (oddsSum graph model z live)))
      (model.seed.pmf z) := by
  let weight := model.seed.pmf z
  let odds := vertexOdds graph model z live
  let k := anchorPrefactor graph model z
  let v := vertexPMF graph model z GraphCode.zeroWord
  let f := ((fillerKernel graph model).component z).probVal (singletonEvent GraphCode.zeroWord)
  let g := ((gateKernel graph model).component z).probVal (singletonEvent GraphCode.zeroWord)
  let X := qProduct n (fun i => QProb.add QProb.one (odds i))
  have all := product_one_add_ge_sum n odds
  have right : QProb.Equiv (QProb.mul k X) (QProb.mul (QProb.mul weight f) g) := by
    have collect (p w f g X : QProb) :
      QProb.Equiv (QProb.mul (QProb.mul (QProb.mul (QProb.mul w p) f) g) X)
        (QProb.mul (QProb.mul (QProb.mul w (QProb.mul p X)) f) g) := by
      simp only [QProb.Equiv,QProb.mul]
      ac_rfl
    refine QProb.equiv_trans (collect v weight f g X) ?_
    exact QProb.mul_congr (QProb.mul_congr (QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl _) (vertexOdds_normalization graph model z live))
        (QProb.mul_one _)) (QProb.equiv_refl _)) (QProb.equiv_refl _)
  have unitF : QProb.LE f QProb.one := FiniteProbRecord.probVal_le_one _ _
  have unitG : QProb.LE g QProb.one := FiniteProbRecord.probVal_le_one _ _
  have upper := QProb.mul_le_mul (QProb.mul_le_mul (QProb.le_refl weight) unitF) unitG
  refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) right
    (QProb.mul_le_mul (QProb.le_refl k) all)) ?_
  exact QProb.le_congr (QProb.equiv_refl _)
    (QProb.equiv_trans (QProb.mul_one _) (QProb.mul_one _)) upper

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
