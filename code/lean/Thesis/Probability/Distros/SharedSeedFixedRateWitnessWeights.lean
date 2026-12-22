import Thesis.Probability.Distros.SharedSeedFixedRateConverse
import Thesis.Probability.Distros.SharedSeedFixedRateCliqueOdds
import Thesis.Probability.Distros.SharedSeedDistanceTwo

/-!
# Equal clique odds on the full vertex alphabet

Every clique vertex receives the same rational direction weight.
Vertices outside the clique are kept as zero-weight coordinates.
Filtering them from the graph objective recovers the rational
Motzkin–Straus witness on the clique itself.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal FiniteProbRecord FiniteProduct MotzkinStraus

variable {n : Nat} (graph : Graph (Fin n)) (clique : List (Fin n))
  (positive : 0 < clique.length)

def cliqueDirection (i : Fin n) : QProb :=
  if i ∈ clique then ⟨1,clique.length,positive⟩ else QProb.zero

private theorem direction_le_one (i : Fin n) : QProb.LE (cliqueDirection clique positive i) QProb.one := by
  by_cases inside : i ∈ clique
  · rw [cliqueDirection, if_pos inside]
    change 1*1 ≤ 1*clique.length
    omega
  · rw [cliqueDirection, if_neg inside]
    exact QProb.zero_le _

private def selectedVertices : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (i ∈ clique))

private theorem selected_perm (valid : graph.Clique clique) :
    (selectedVertices clique).Perm clique := by
  apply ConstructivePermutation.perm_of_nodup_mem_iff _ _
    ((finRange_nodup n).filter _) (graph.clique_nodup valid)
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

private theorem direction_sum_filter (vertices : List (Fin n)) :
    QProb.Equiv (QProb.listSum (vertices.map (cliqueDirection clique positive)))
      ⟨(vertices.filter (fun i => decide (i ∈ clique))).length,clique.length,positive⟩ := by
  induction vertices with
  | nil => simp only [List.map_nil,List.filter_nil,List.length_nil,QProb.Equiv,QProb.listSum,QProb.zero,Nat.zero_mul]
  | cons i tail ih =>
    by_cases inside : i ∈ clique
    · simp only [List.map_cons,QProb.listSum,List.filter_cons,decide_eq_true inside,if_true,
        List.length_cons,cliqueDirection,if_pos inside]
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih)
        (QProb.equiv_trans (QProb.add_mk_same_den clique.length positive 1 _) (by
          simp only [QProb.Equiv,Nat.add_comm]))
    · simp only [List.map_cons,QProb.listSum,List.filter_cons,decide_eq_false inside,Bool.false_eq_true,
        if_false,cliqueDirection,if_neg inside]
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih)
        (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))

theorem direction_normalized (valid : graph.Clique clique) :
    QProb.Equiv (QProb.listSum ((List.finRange n).map (cliqueDirection clique positive))) QProb.one :=
  QProb.equiv_trans (direction_sum_filter clique positive (List.finRange n)) (by
    change (selectedVertices clique).length*1 = 1*clique.length
    rw [(selected_perm graph clique valid).length_eq,Nat.mul_one,Nat.one_mul])

theorem direction_objective (valid : graph.Clique clique) :
    QProb.Equiv (graph.rationalObjective ((List.finRange n).map
      (fun i => (i,cliqueDirection clique positive i)))) (cliqueValue clique.length positive) := by
  let v := cliqueDirection clique positive
  let selected := selectedVertices clique
  let entries := (List.finRange n).map (fun i => (i,v i))
  let keep := fun i : Fin n => decide (i ∈ clique)
  have same := selected_perm graph clique valid
  have lengthEq : selected.length = clique.length := same.length_eq
  have nonempty : 0 < selected.length := lengthEq ▸ positive
  have filtered : (entries.filter fun row => keep row.1) = selected.map (fun i => (i,v i)) := by
    simp only [entries,selected,selectedVertices,List.filter_map]
    rfl
  have listedWeights : selected.map (fun i => (i,v i)) = Graph.uniform selected nonempty := by
    apply List.map_congr_left
    intro i inside
    have old := same.mem_iff.mp inside
    change (i,cliqueDirection clique positive i) = _
    rw [cliqueDirection,if_pos old]
    change (i,(⟨1,clique.length,positive⟩ : QProb)) = (i,(⟨1,selected.length,nonempty⟩ : QProb))
    simp only [lengthEq]
  have strip := Distance.objective_filter_zero graph entries keep (fun row seen absent => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    have off : i ∉ clique := of_decide_eq_false absent
    change QProb.Equiv (cliqueDirection clique positive i) QProb.zero
    rw [cliqueDirection,if_neg off]
    exact QProb.equiv_refl _)
  rw [filtered,listedWeights] at strip
  have attains := (graph.uniform_attains selected nonempty (graph.clique_perm same.symm valid)).2
  exact QProb.equiv_trans (QProb.equiv_symm strip) (by simpa only [cliqueValue,lengthEq] using attains)

/-- The chosen vertex odds are the uniform clique direction scaled by
the reduced reference odds. -/
def witnessOdds (i : Fin n) : QProb := QProb.mul (cliqueOdds graph) (cliqueDirection clique positive i)

theorem witnessOdds_sum (valid : graph.Clique clique) :
    QProb.Equiv (QProb.listSum ((List.finRange n).map (witnessOdds graph clique positive)))
      (cliqueOdds graph) := by
  let s := cliqueOdds graph
  have distribute := QProb.mul_listSum s ((List.finRange n).map (cliqueDirection clique positive))
  rw [List.map_map] at distribute
  exact QProb.equiv_trans (QProb.equiv_symm distribute)
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (direction_normalized graph clique positive valid))
      (QProb.mul_one _))

theorem witnessOdds_le_reference (i : Fin n) :
    QProb.LE (witnessOdds graph clique positive i) (referenceOdds graph) :=
  QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
    (QProb.mul_le_mul (QProb.le_refl _) (direction_le_one clique positive i))) (cliqueOdds_le_reference graph)

theorem witnessOdds_edge_sum (valid : graph.Clique clique) :
    QProb.Equiv (QProb.listSum ((GraphCode.edges graph).map (fun p =>
      QProb.mul (witnessOdds graph clique positive p.1) (witnessOdds graph clique positive p.2))))
      (QProb.mul (QProb.mul (cliqueOdds graph) (cliqueOdds graph)) (cliqueValue clique.length positive)) := by
  have scaled := graph.rationalObjective_scale (cliqueOdds graph)
    ((List.finRange n).map (fun i => (i,cliqueDirection clique positive i)))
  simp only [Graph.scaleWeights,List.map_map,Function.comp_def] at scaled
  exact QProb.equiv_trans (graph_edge_objective graph (witnessOdds graph clique positive))
    (QProb.equiv_trans scaled (QProb.mul_congr (QProb.equiv_refl _) (direction_objective graph clique positive valid)))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
