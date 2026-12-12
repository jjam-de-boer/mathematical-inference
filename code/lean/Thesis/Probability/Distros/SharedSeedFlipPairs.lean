import Thesis.Probability.Distros.SharedSeedModalOdds
import Thesis.Probability.FiniteLinearResponse

/-!
Enumerate each unordered edge on a duplicate-free coordinate list
exactly once. The orientation is given by the list, so no additional
linear-order hypotheses enter the argument. Each authorized pair has
a distinct double-flip output at any modal word. The graph objective
on odds is therefore the exact factor of the two-flip mass.
-/

namespace Thesis.Probability.MotzkinStraus.Graph

open FiniteProbRecord

variable {V : Type u} (graph : Graph V)

/-- Every edge visits the slot where its first endpoint occurs earlier
in the declared enumeration. -/
def edgePairs : List V → List (V × V)
  | [] => []
  | first :: rest =>
    ((rest.filter (graph.edge first)).map (fun second => (first,second))) ++ edgePairs rest

theorem mem_edgePairs {values : List V} {i j : V} (member : (i,j) ∈ graph.edgePairs values) :
    i ∈ values ∧ j ∈ values ∧ graph.edge i j = true := by
  induction values with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
    rw [edgePairs, List.mem_append] at member
    rcases member with head | tail
    · obtain ⟨second, listed, same⟩ := List.mem_map.mp head
      cases same
      exact ⟨.head _, .tail _ (List.mem_filter.mp listed).1, (List.mem_filter.mp listed).2⟩
    · obtain ⟨one, two, yes⟩ := ih tail
      exact ⟨.tail _ one, .tail _ two, yes⟩

theorem edgePairs_complete {values : List V} {i j : V}
    (iIn : i ∈ values) (jIn : j ∈ values) (active : graph.edge i j = true) :
    (i,j) ∈ graph.edgePairs values ∨ (j,i) ∈ graph.edgePairs values := by
  have apart : i ≠ j := by
    intro same
    subst j
    rw [graph.loopless] at active
    cases active
  induction values with
  | nil => exact False.elim (List.not_mem_nil iIn)
  | cons first rest ih =>
    rcases List.mem_cons.mp iIn with firstI | tailI <;>
      rcases List.mem_cons.mp jIn with firstJ | tailJ
    · exact False.elim (apart (firstI.trans firstJ.symm))
    · subst first
      exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨tailJ,active⟩)))
    · subst first
      refine Or.inr (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨tailI,?_⟩)))
      rwa [graph.symmetric]
    · rcases ih tailI tailJ with forward | backward
      · exact Or.inl (List.mem_append_right _ forward)
      · exact Or.inr (List.mem_append_right _ backward)

theorem edgePairs_no_reverse {values : List V} (distinct : values.Nodup) {i j : V}
    (forward : (i,j) ∈ graph.edgePairs values) (backward : (j,i) ∈ graph.edgePairs values) : False := by
  induction values with
  | nil => exact List.not_mem_nil forward
  | cons head rest ih =>
    have parts := List.nodup_cons.mp distinct
    simp only [edgePairs, List.mem_append, List.mem_map, List.mem_filter, Prod.mk.injEq] at forward backward
    rcases forward with front | back <;> rcases backward with reverseFront | reverseBack
    · obtain ⟨f, ⟨_, yes⟩, _, k⟩ := front
      obtain ⟨_, _, h', _⟩ := reverseFront
      have same : head = f := h'.trans k.symm
      rw [← same, graph.loopless] at yes
      cases yes
    · obtain ⟨_, _, h, _⟩ := front
      exact parts.1 (h.symm ▸ (graph.mem_edgePairs reverseBack).2.1)
    · obtain ⟨_, _, h, _⟩ := reverseFront
      exact parts.1 (h.symm ▸ (graph.mem_edgePairs back).2.1)
    · exact ih parts.2 back reverseBack

theorem edgePairs_nodup {values : List V} (distinct : values.Nodup) :
    (graph.edgePairs values).Nodup := by
  induction values with
  | nil => exact List.nodup_nil
  | cons head rest ih =>
    have parts := List.nodup_cons.mp distinct
    rw [edgePairs, List.nodup_append]
    refine ⟨?_, ih parts.2, ?_⟩
    · apply List.Pairwise.map (R := fun x y : V => x ≠ y)
      · intro x y diff eq
        exact diff (congrArg Prod.snd eq)
      · exact parts.2.filter _
    · intro a listed b later equal
      subst b
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp listed
      exact parts.1 (graph.mem_edgePairs later).1

private theorem neighbor_filter (x : V) (values : List V) (weights : V → QProb) :
    QProb.Equiv (graph.rationalNeighbors x (values.map (fun v => (v, weights v))))
      (QProb.listSum ((values.filter (graph.edge x)).map weights)) := by
  induction values with
  | nil => exact QProb.equiv_refl _
  | cons y rest ih =>
    cases h : graph.edge x y
    · simp only [List.map_cons, rationalNeighbors, h, Bool.false_eq_true, if_false, List.filter_cons]
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih)
        (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))
    · simp only [List.map_cons, rationalNeighbors, h, if_true, List.filter_cons]
      exact QProb.add_congr (QProb.equiv_refl _) ih

/-- The rational objective is the sum of products over the actual edge
slots, including slots of zero weight. -/
theorem rationalObjective_edgePairs (values : List V) (weights : V → QProb) :
    QProb.Equiv (graph.rationalObjective (values.map (fun v => (v, weights v))))
      (QProb.listSum ((graph.edgePairs values).map (fun p => QProb.mul (weights p.1) (weights p.2)))) := by
  induction values with
  | nil => exact QProb.equiv_refl _
  | cons x rest ih =>
    simp only [List.map_cons, rationalObjective, edgePairs, List.map_append, List.map_map]
    refine QProb.equiv_trans (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _)
      (graph.neighbor_filter x rest weights)) ih) ?_
    have distributed := QProb.mul_listSum (weights x) ((rest.filter (graph.edge x)).map weights)
    rw [List.map_map] at distributed
    exact QProb.equiv_trans (QProb.add_congr distributed (QProb.equiv_refl _)) (QProb.equiv_symm (QProb.listSum_append _ _))

end Thesis.Probability.MotzkinStraus.Graph

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance flipPairsWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

theorem doubleFlip_changes (x : Word n) (i j k : Fin n) (apart : i ≠ j) :
    doubleFlip x i j k ≠ x k ↔ k = i ∨ k = j := by
  by_cases first : k = i
  · subst k
    simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ apart, true_or]
    cases x i <;> decide
  · by_cases second : k = j
    · subst k
      simp only [doubleFlip, flipAt_else _ _ _ first, flipAt_here, or_true]
      cases x j <;> decide
    · simp only [doubleFlip, flipAt_else _ _ _ first, flipAt_else _ _ _ second,
        ne_eq, not_true_eq_false, first, second, or_self]

private theorem doubleFlip_pair_eq {i j u v : Fin n} (x : Word n) (apart : i ≠ j) (other : u ≠ v)
    (same : doubleFlip x i j = doubleFlip x u v) : (i,j) = (u,v) ∨ (i,j) = (v,u) := by
  have first : i = u ∨ i = v := (doubleFlip_changes x u v i other).mp
    (same ▸ (doubleFlip_changes x i j i apart).mpr (Or.inl rfl))
  have second : j = u ∨ j = v := (doubleFlip_changes x u v j other).mp
    (same ▸ (doubleFlip_changes x i j j apart).mpr (Or.inr rfl))
  rcases first with a | b <;> rcases second with c | d
  · exact False.elim (apart (a.trans c.symm))
  · exact Or.inl (Prod.ext a d)
  · exact Or.inr (Prod.ext b c)
  · exact False.elim (apart (b.trans d.symm))

namespace Code

variable {n : Nat} (code : Code n)

/-- Accepted double flips of a word, restricted to edges on the declared coordinate list. -/
def twoFlipWordsOn (x : Word n) (coordinates : List (Fin n)) : List (Word n) :=
  ((code.flipGraph x).edgePairs coordinates).map (fun pair => doubleFlip x pair.1 pair.2)

def twoFlipWords (x : Word n) : List (Word n) := code.twoFlipWordsOn x (List.finRange n)

private theorem edgeApart {x : Word n} {u v : Fin n} (yes : (code.flipGraph x).edge u v = true) : u ≠ v := by
  intro same
  subst v
  rw [(code.flipGraph x).loopless] at yes
  cases yes

theorem twoFlipWordsOn_nodup (x : Word n) (coordinates : List (Fin n)) (distinct : coordinates.Nodup) :
    (code.twoFlipWordsOn x coordinates).Nodup := by
  let graph := code.flipGraph x
  let slots := graph.edgePairs coordinates
  have different (p q : Fin n × Fin n) (first : p ∈ slots) (second : q ∈ slots)
      (unlike : p ≠ q) : doubleFlip x p.1 p.2 ≠ doubleFlip x q.1 q.2 := by
    intro same
    rcases p with ⟨i,j⟩
    rcases q with ⟨u,v⟩
    have pi := code.edgeApart (graph.mem_edgePairs first).2.2
    have qi := code.edgeApart (graph.mem_edgePairs second).2.2
    rcases doubleFlip_pair_eq x pi qi same with direct | swapped
    · exact unlike direct
    · have opposed : (j,i) = (u,v) := Prod.ext (congrArg Prod.snd swapped) (congrArg Prod.fst swapped)
      exact graph.edgePairs_no_reverse distinct first (opposed ▸ second)
  exact ConstructivePermutation.nodup_map_of_injective_on
    (fun pair : Fin n × Fin n => doubleFlip x pair.1 pair.2) slots
    (fun p listed q included equal => Decidable.byContradiction (fun unlike => different p q listed included unlike equal))
    (graph.edgePairs_nodup distinct)

theorem twoFlipWords_nodup (x : Word n) : (code.twoFlipWords x).Nodup :=
  code.twoFlipWordsOn_nodup x (List.finRange n) (finRange_nodup n)

/-- Every declared edge gives a moved accepted word. This includes
arbitrary restricted coordinate lists used for clique witnesses. -/
theorem twoFlipWordsOn_accepted {x word : Word n} (coordinates : List (Fin n))
    (listed : word ∈ code.twoFlipWordsOn x coordinates) : code.accept word = true ∧ word ≠ x := by
  obtain ⟨⟨i,j⟩,active,rfl⟩ := List.mem_map.mp listed
  have edge := ((code.flipGraph x).mem_edgePairs active).2.2
  have apart := code.edgeApart edge
  have accepted : code.accept (doubleFlip x i j) = true := by
    simpa [flipGraph,apart] using edge
  exact ⟨accepted, fun same => (doubleFlip_changes x i j i apart).mpr (Or.inl rfl) (congrFun same i)⟩

theorem twoFlipWords_contains (x : Word n) (i j : Fin n) (apart : i ≠ j)
    (accepted : code.accept (doubleFlip x i j) = true) :
    doubleFlip x i j ∈ code.twoFlipWords x := by
  let graph := code.flipGraph x
  have edge : graph.edge i j = true := by simp [graph, flipGraph, apart, accepted]
  rcases graph.edgePairs_complete (List.mem_finRange i) (List.mem_finRange j) edge with forward | backward
  · exact List.mem_map_of_mem forward
  · rw [doubleFlip_commute]
    exact List.mem_map_of_mem backward

variable {Z : Type u} [DecidableEq Z] (model : Protocol Z n) (z : Z)

/-- Exact probability of reaching a graph edge from the modal word
in one independent-product proposal. No assumption on which local
odds are zero is necessary. -/
theorem twoFlip_mass_on (coordinates : List (Fin n)) (distinct : coordinates.Nodup) :
    let x := model.modalWord z
    let R := model.component z
    let odds := coordinates.map (fun i => (i, model.flipOdds z i))
    QProb.Equiv (R.probVal (membershipEvent (code.twoFlipWordsOn x coordinates)))
      (QProb.mul (R.probVal (singletonEvent x)) ((code.flipGraph x).rationalObjective odds)) := by
  let x := model.modalWord z
  let R := model.component z
  let graph := code.flipGraph x
  let odds := model.flipOdds z
  let center := R.probVal (singletonEvent x)
  let slots := graph.edgePairs coordinates
  let term := fun p : Fin n × Fin n => QProb.mul (odds p.1) (odds p.2)
  have event := R.probVal_membership_equiv_listSum (code.twoFlipWordsOn x coordinates)
    (code.twoFlipWordsOn_nodup x coordinates distinct)
  refine QProb.equiv_trans event ?_
  unfold twoFlipWordsOn
  rw [List.map_map]
  refine QProb.equiv_trans (qprob_listSum_map_congr_on_mem slots _
    (fun p => QProb.mul center (term p)) (fun p listed => ?_)) ?_
  · rcases p with ⟨i,j⟩
    exact model.doubleFlip_likelihood z i j (code.edgeApart (graph.mem_edgePairs listed).2.2)
  · have pull := QProb.mul_listSum center (slots.map term)
    rw [List.map_map] at pull
    exact QProb.equiv_trans (QProb.equiv_symm pull) (QProb.mul_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (graph.rationalObjective_edgePairs _ odds)))

/-- The full-coordinate specialization of the double-flip mass. -/
theorem twoFlip_mass :
    let x := model.modalWord z
    let R := model.component z
    let odds := (List.finRange n).map (fun i => (i, model.flipOdds z i))
    QProb.Equiv (R.probVal (membershipEvent (code.twoFlipWords x)))
      (QProb.mul (R.probVal (singletonEvent x)) ((code.flipGraph x).rationalObjective odds)) :=
  code.twoFlip_mass_on model z (List.finRange n) (finRange_nodup n)

/-- Exact edge factor of the maximal local clique. The ambient
coordinate list is inhabited for every nonsingleton code. -/
def maxCliqueFactor (many : 2 ≤ code.grid.cells.length) : QProb :=
  ⟨code.maxFlipCliqueSize - 1, 2 * code.maxFlipCliqueSize,
    Nat.mul_pos Nat.zero_lt_two (code.maxFlipClique_positive many)⟩

/-- Multiply the two-flip mass by the modal-word probability. The
result is at most the maximal clique factor times squared conditional
rejection. This form uses no reciprocal of a full product mass. -/
theorem twoFlip_mass_weighted_le (many : 2 ≤ code.grid.cells.length)
    (accepted : code.accept (model.modalWord z) = true) :
    let R := model.component z
    let x := model.modalWord z
    let r := R.probVal (complement code.accept)
    QProb.LE (QProb.mul (R.probVal (singletonEvent x))
      (R.probVal (membershipEvent (code.twoFlipWords x))))
      (QProb.mul (code.maxCliqueFactor many) (QProb.mul r r)) := by
  let R := model.component z
  let x := model.modalWord z
  let graph := code.flipGraph x
  let mass := R.probVal (singletonEvent x)
  let r := R.probVal (complement code.accept)
  let L := code.maxCliqueFactor many
  let entries := (List.finRange n).map (fun i => (i, model.flipOdds z i))
  let total := QProb.listSum ((List.finRange n).map (model.flipOdds z))
  have sameTotal : Graph.rationalTotal entries = total := by
    simp only [Graph.rationalTotal, entries, total, List.map_map]; rfl
  have edges := graph.rational_homogeneous_bound entries code.maxFlipCliqueSize (code.maxFlipClique_positive many)
    (fun clique proof => Nat.le_trans ((code.localClique x).bounds clique proof)
      (code.localClique_bound x ((code.accepts_iff x).mp accepted)))
  rw [sameTotal] at edges
  have p := QProb.le_congr (QProb.equiv_symm (code.twoFlip_mass model z)) (QProb.equiv_refl _)
    (QProb.mul_le_mul (QProb.le_refl mass) edges)
  have weighted := QProb.mul_le_mul (QProb.le_refl mass) p
  have singles := model.singleFlip_sum_le_rejection z code.accept code.flip_rejected accepted
  have squared := QProb.mul_le_mul (QProb.le_refl L) (QProb.mul_le_mul singles singles)
  have regroup : QProb.Equiv (QProb.mul mass (QProb.mul mass (QProb.mul L (QProb.mul total total))))
      (QProb.mul L (QProb.mul (QProb.mul mass total) (QProb.mul mass total))) := by
    simp only [QProb.Equiv, QProb.mul]
    ac_rfl
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) regroup weighted) squared

end Code
end Thesis.Probability.Distros.SharedSeedAcceptance
