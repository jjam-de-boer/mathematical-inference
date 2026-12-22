import Thesis.Probability.Distros.SharedSeedCubicProfile
import Thesis.Probability.Distros.SharedSeedLagrangianValue
import Thesis.Probability.Distros.SharedSeedDistancePowerExpansion
import Thesis.Probability.Distros.SharedSeedCliqueWitnessOdds

/-!
# The degree-two coefficient is the original clique coefficient

Identifying the unordered incidences is enough to compare the
polynomials once each accepted word is counted once. The existing
rational Motzkin–Straus theorem then gives both the upper bound and
the normalized clique witness.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct MotzkinStraus

local instance distanceTwoWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem monomial_perm {n : Nat} (weights : Weights n) {xs ys : List (Fin n)} (same : xs.Perm ys) :
    QProb.Equiv (monomial weights xs) (monomial weights ys) := by
  induction same with
  | nil => exact QProb.equiv_refl _
  | cons i _ ih => exact QProb.mul_congr (QProb.equiv_refl _) ih
  | swap i j rest =>
    simp only [monomial,QProb.Equiv,QProb.mul]
    ac_rfl
  | trans _ _ left right => exact QProb.equiv_trans left right

private theorem edge_apart (code : Code n) (c : Word n) (i j : Fin n)
    (edge : (code.flipGraph c).edge i j = true) : i ≠ j := by
  intro same
  subst j
  rw [(code.flipGraph c).loopless i] at edge
  cases edge

private theorem zero_mul_qprob (p : QProb) : QProb.Equiv (QProb.mul QProb.zero p) QProb.zero := by
  simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.zero_mul]

private theorem distance_two_words (code : Code n) (c : Word n) :
    (code.grid.cells.filter (fun v => decide (distance c v = 2))).Perm (code.twoFlipWords c) := by
  apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ (List.Pairwise.filter _ code.grid.distinct)
    (code.twoFlipWords_nodup c)
  intro w
  constructor
  · intro row
    obtain ⟨accepted,size⟩ := List.mem_filter.mp row
    have length : (differences c w).length = 2 := of_decide_eq_true size
    obtain ⟨i,j,read⟩ : ∃ i j, differences c w = [i,j] := by
      cases h : differences c w with
      | nil => rw [h] at length; cases length
      | cons i rest =>
        cases rest with
        | nil => rw [h] at length; cases length
        | cons j suffix =>
          rw [h] at length
          have nil : suffix.length = 0 := by simp only [List.length_cons] at length; omega
          cases List.eq_nil_of_length_eq_zero nil
          exact ⟨i,j,rfl⟩
    have inEdge : [i,j] ∈ hyperedges code c 2 := by
      rw [← read]
      exact List.mem_map_of_mem row
    have edge := hypergraph_edge_in_graph code c i j [i,j] inEdge (List.Perm.refl _)
    have apart := edge_apart code c i j edge
    have same := word_eq_of_difference_members c w (doubleFlip c i j) (fun k => by
      rw [read]
      exact (doubleFlip_differences c i j apart).mem_iff.symm)
    rw [same]
    exact code.twoFlipWords_contains c i j apart ((code.accepts_iff _).mpr (same ▸ accepted))
  · intro row
    obtain ⟨⟨i,j⟩,pairIn,rfl⟩ := List.mem_map.mp row
    have edge := ((code.flipGraph c).mem_edgePairs pairIn).2.2
    have accepted : code.accept (doubleFlip c i j) = true := by
      simpa only [Code.flipGraph,if_neg (edge_apart code c i j edge)] using edge
    exact List.mem_filter.mpr ⟨(code.accepts_iff _).mp accepted,
      decide_eq_true (doubleFlip_differences c i j (edge_apart code c i j edge)).length_eq⟩

/-- At every accepted centre the degree-two objective equals the original
flip-graph objective on the same weights, with zero weights retained. -/
theorem degree_two_objective (code : Code n) (c : Word n) (weights : Weights n) :
    QProb.Equiv (objective (hyperedges code c 2) weights)
      ((code.flipGraph c).rationalObjective ((List.finRange n).map fun i => (i,weights.prob i))) := by
  unfold objective hyperedges
  rw [List.map_map]
  refine QProb.equiv_trans (QProb.listSum_perm ((distance_two_words code c).map _)) ?_
  unfold Code.twoFlipWords Code.twoFlipWordsOn
  rw [List.map_map]
  refine QProb.equiv_trans (qprob_listSum_map_congr_on_mem _ _ _ (fun pair listed => ?_))
    (QProb.equiv_symm ((code.flipGraph c).rationalObjective_edgePairs _ weights.prob))
  obtain ⟨i,j⟩ := pair
  have edge := ((code.flipGraph c).mem_edgePairs listed).2.2
  exact QProb.equiv_trans (monomial_perm weights (doubleFlip_differences c i j (edge_apart code c i j edge)))
    (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _))

private theorem total_one (weights : Weights n) :
    QProb.Equiv (Graph.rationalTotal ((List.finRange n).map fun i => (i,weights.prob i))) QProb.one := by
  unfold Graph.rationalTotal
  rw [List.map_map]
  let nums := (List.finRange n).map weights.num
  have sum := QProb.listSum_mk_same_den weights.den weights.positive nums
  rw [List.map_map] at sum
  exact QProb.equiv_trans sum (by
    change nums.sum*1 = 1*weights.den
    rw [weights.total,Nat.mul_one,Nat.one_mul])

/-- Entries of zero weight may be removed from the rational edge objective. -/
theorem objective_filter_zero {V : Type u} (graph : Graph V) (entries : Graph.Weights V)
    (keep : V → Bool) (zero : ∀ row ∈ entries, keep row.1 = false → QProb.Equiv row.2 QProb.zero) :
    QProb.Equiv (graph.rationalObjective (entries.filter (fun row => keep row.1))) (graph.rationalObjective entries) := by
  have neighbors (v : V) (xs : Graph.Weights V)
      (vanish : ∀ row ∈ xs, keep row.1 = false → QProb.Equiv row.2 QProb.zero) :
      QProb.Equiv (graph.rationalNeighbors v (xs.filter (fun row => keep row.1))) (graph.rationalNeighbors v xs) := by
    induction xs with
    | nil => exact QProb.equiv_refl _
    | cons row rest ih =>
      have next := ih (fun x inside => vanish x (List.mem_cons_of_mem _ inside))
      cases status : keep row.1
      · have dead := vanish row List.mem_cons_self status
        have first : QProb.Equiv (if graph.edge v row.1 then row.2 else QProb.zero) QProb.zero := by
          cases edge : graph.edge v row.1 <;> simp only [Bool.false_eq_true,if_false,if_true]
          · exact QProb.equiv_refl _
          · exact dead
        simp only [List.filter_cons,status,Bool.false_eq_true,if_false,Graph.rationalNeighbors]
        exact QProb.equiv_trans next (QProb.equiv_symm (QProb.equiv_trans (QProb.add_congr first (QProb.equiv_refl _))
          (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))))
      · simp only [List.filter_cons,status,if_true,Graph.rationalNeighbors]
        exact QProb.add_congr (QProb.equiv_refl _) next
  induction entries with
  | nil => exact QProb.equiv_refl _
  | cons row rest ih =>
    have zeroRest := fun x (inside : x ∈ rest) => zero x (List.mem_cons_of_mem _ inside)
    have tail := ih zeroRest
    cases status : keep row.1
    · have dead := zero row List.mem_cons_self status
      simp only [List.filter_cons,status,Bool.false_eq_true,if_false,Graph.rationalObjective]
      exact QProb.equiv_trans tail (QProb.equiv_symm (QProb.equiv_trans
        (QProb.add_congr (QProb.equiv_trans (QProb.mul_congr dead (QProb.equiv_refl _)) (zero_mul_qprob _))
          (QProb.equiv_refl _))
        (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))))
    · simp only [List.filter_cons,status,if_true,Graph.rationalObjective]
      exact QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) (neighbors row.1 rest zeroRest)) tail

/-- The maximum degree-two objective is exactly the original Motzkin–Straus
factor. The upper direction bounds every rational vector. For the lower
direction the uniform weight on the selected largest clique attains the
factor, with the other coordinates set to zero. -/
theorem codeLagrangian_two (code : Code n) (many : 2 ≤ code.grid.cells.length)
    (initial : Word n) (listed : initial ∈ code.grid.cells) (pivot : Fin n) :
    Equiv (codeLagrangian code 2 initial listed pivot)
      (ofSignedRatio (code.maxCliqueFactor many).toSignedRatio) := by
  let L := codeLagrangian code 2 initial listed pivot
  let C := code.maxCliqueFactor many
  have characterization := codeLagrangian_is_least_upper_bound code 2 initial listed pivot
  have realLe {p q : QProb} (below : QProb.LE p q) :
      LE (ofSignedRatio p.toSignedRatio) (ofSignedRatio q.toSignedRatio) :=
    (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)
  constructor
  · apply characterization.2
    intro x inside weights
    let entries := (List.finRange n).map fun i => (i, weights.prob i)
    have graphBound := (code.flipGraph x).rational_homogeneous_bound entries code.maxFlipCliqueSize
      (code.maxFlipClique_positive many)
      (fun clique proof => Nat.le_trans ((code.localClique x).bounds clique proof) (code.localClique_bound x inside))
    have normalized := QProb.mul_congr (QProb.equiv_refl C)
      (QProb.equiv_trans (QProb.mul_congr (total_one weights) (total_one weights)) (QProb.one_mul _))
    exact realLe (QProb.le_congr (QProb.equiv_symm (degree_two_objective code x weights))
      (QProb.equiv_trans normalized (QProb.mul_one _)) graphBound)
  · let x := code.bestCenter
    let v := code.cliqueWeight many
    let graph := code.flipGraph x
    let vertices := code.witnessClique
    let keep := fun i => decide (i ∈ vertices)
    let selected := (List.finRange n).filter keep
    let entries := (List.finRange n).map fun i => (i,v i)
    have normalized : QProb.Equiv (oddsTotal v) QProb.one := code.cliqueWeight_sum many
    have live : 0 < (oddsTotal v).num := (QProb.equiv_num_pos_iff normalized).mpr Nat.zero_lt_one
    let weights := normalizeOdds v live
    have coordinate (i : Fin n) : QProb.Equiv (weights.prob i) (v i) :=
      QProb.equiv_trans (QProb.equiv_symm (QProb.one_mul _))
        (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm normalized) (QProb.equiv_refl _))
          (QProb.equiv_symm (normalizeOdds_recovers v live i)))
    have chosen : graph.Clique vertices := (code.localClique x).clique
    have same : selected.Perm vertices := by
      apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ ((finRange_nodup n).filter _) (graph.clique_nodup chosen)
      intro i
      simp only [keep,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    have filtered : (entries.filter fun row => keep row.1) = selected.map (fun i => (i,v i)) := by
      simp only [entries,selected,List.filter_map]
      rfl
    have clique : graph.Clique selected := graph.clique_perm same.symm chosen
    have count : selected.length = code.maxFlipCliqueSize := same.length_eq
    have nonempty : 0 < selected.length := count ▸ code.maxFlipClique_positive many
    have readWeights : selected.map (fun i => (i,v i)) = Graph.uniform selected nonempty := by
      apply List.map_congr_left
      intro i inside
      have there := same.mem_iff.mp inside
      change (i, code.cliqueWeight many i) = _
      rw [Code.cliqueWeight,if_pos there]
      change (i,(⟨1,code.maxFlipCliqueSize,code.maxFlipClique_positive many⟩ : QProb)) =
        (i,(⟨1,selected.length,nonempty⟩ : QProb))
      simp only [count]
    have strip : QProb.Equiv (graph.rationalObjective (entries.filter fun row => keep row.1))
        (graph.rationalObjective entries) := objective_filter_zero graph entries keep (fun row inside absent => by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp inside
      have off : i ∉ vertices := of_decide_eq_false absent
      change QProb.Equiv (code.cliqueWeight many i) QProb.zero
      rw [Code.cliqueWeight,if_neg off]
      exact QProb.equiv_refl _)
    have exactScore : QProb.Equiv (graph.rationalObjective entries) C := by
      rw [filtered,readWeights] at strip
      have attains := (graph.uniform_attains selected nonempty clique).2
      exact QProb.equiv_trans (QProb.equiv_symm strip) (by
        simpa only [C, Code.maxCliqueFactor, count] using attains)
    have sameScore : QProb.Equiv (objective (hyperedges code x 2) weights) C := by
      refine QProb.equiv_trans (degree_two_objective code x weights) ?_
      refine QProb.equiv_trans (graph.rationalObjective_edgePairs _ weights.prob) (QProb.equiv_trans ?_
        (QProb.equiv_trans (QProb.equiv_symm (graph.rationalObjective_edgePairs _ v)) exactScore))
      exact QProb.listSum_map_congr _ _ _ (fun pair => QProb.mul_congr (coordinate pair.1) (coordinate pair.2))
    exact le_trans (realLe (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm sameScore) (QProb.le_refl C)))
      (characterization.1 x code.bestCenter_in weights)

/-- The Code interface already rejects every one-coordinate flip of an
accepted word. Distinct supported words therefore have distance at least
two, including codes with no accepted pair at distance exactly two. -/
theorem code_separated_two (code : Code n) : SeparatedAt code 2 := by
  intro a aIn b bIn apart
  have membership (i : Fin n) : i ∈ differences a b ↔ a i ≠ b i := by
    simp [differences]
  cases h : differences a b with
  | nil =>
    apply False.elim
    apply apart
    funext i
    by_cases unlike : a i ≠ b i
    · have there := (membership i).mpr unlike
      rw [h] at there
      exact False.elim (List.not_mem_nil there)
    · exact Decidable.not_not.mp unlike
  | cons i rest =>
    cases rest with
    | nil =>
      have same : b = flipAt i a := by
        funext j
        by_cases hit : j = i
        · subst j
          have differs : a i ≠ b i := (membership i).mp (by rw [h]; exact List.mem_cons_self)
          rw [flipAt_here]
          cases ha : a i <;> cases hb : b i <;> simp_all
        · have equal : a j = b j := by
            by_cases differs : a j ≠ b j
            · have there := (membership j).mpr differs
              rw [h] at there
              exact False.elim (hit (List.mem_singleton.mp there))
            · exact Decidable.not_not.mp differs
          rw [flipAt_else _ _ _ hit]
          exact equal.symm
      have impossible := code.flip_rejected i a ((code.accepts_iff a).mpr aIn)
      have good := (code.accepts_iff b).mpr bIn
      rw [same,impossible] at good
      cases good
    | cons j tail =>
      change 2 ≤ (differences a b).length
      rw [h,List.length_cons,List.length_cons]
      omega

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_mul (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem qreal_eq {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

/-- When the exact one-flip profile is expanded to cubic order, the
higher-distance leading expression at distance two is the previously
proved cubic polynomial, with the same signed cubic coefficient. -/
theorem degree_two_frontier_polynomial (code : Code n) (many : 2 ≤ code.grid.cells.length)
    (center : Word n) (inside : center ∈ code.grid.cells) (pivot : Fin n) (d : QProb) :
    let N := code.grid.cells.length
    Equiv (add (code.oneFlipTaylor d) (mul (codeLagrangian code 2 center inside pivot)
      (qreal (QProb.scale (N^2) (oddsPower d 3))))) (code.cliqueSavingPolynomial many d) := by
  intro N
  let C := code.maxCliqueFactor many
  let B := mul (qreal d) (mul (qreal d) (qreal d))
  have cubic : Equiv B (qreal (oddsPower d 3)) := by
    refine equiv_trans (mul_congr (equiv_refl _) (qreal_mul _ _)) (equiv_trans (qreal_mul _ _) (qreal_eq ?_))
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.one,Nat.mul_one]
  have spread : QProb.Equiv (QProb.mul C (QProb.scale (N^2) (oddsPower d 3)))
      (QProb.mul (code.cliqueThird many) (oddsPower d 3)) := by
    simp only [Code.cliqueThird,C,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    change C.num*(N*N*(oddsPower d 3).num)*(C.den*(oddsPower d 3).den) =
      (N*N*C.num)*(oddsPower d 3).num*(C.den*(oddsPower d 3).den)
    ac_rfl
  have leading := equiv_trans (mul_congr (codeLagrangian_two code many center inside pivot) (equiv_refl _))
    (equiv_trans (qreal_mul _ _) (equiv_trans (qreal_eq spread)
      (equiv_trans (equiv_symm (qreal_mul _ _)) (mul_congr (equiv_refl _) (equiv_symm cubic)))))
  exact equiv_trans (add_congr (equiv_refl _) leading) (equiv_symm (code.cliqueSavingPolynomial_split many d))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
