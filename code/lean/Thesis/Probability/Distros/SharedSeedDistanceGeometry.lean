import Thesis.Probability.Distros.SharedSeedCodeCliques
import Thesis.Probability.FiniteLinearResponse

/-!
# Distance geometry and local flip hypergraphs of a binary code

Each edge of the local hypergraph is the list of coordinates on which one
accepted word differs from the center. Only words at the given distance
supply edges. In particular a code cannot encode arbitrary overlapping
hyperedges: the targets of two distinct flips must themselves satisfy
the distance constraint.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProduct

/-- The support of the xor difference, in the declared coordinate order. -/
def differences (a b : Word n) : List (Fin n) := (List.finRange n).filter (fun i => a i != b i)

def distance (a b : Word n) : Nat := (differences a b).length

/-- A word and itself have an empty difference support. -/
theorem distance_self (center : Word n) : distance center center = 0 := by
  unfold distance differences
  have empty (coordinates : List (Fin n)) :
      (coordinates.filter (fun i => center i != center i)) = [] := by
    induction coordinates with
    | nil => rfl
    | cons i rest ih =>
      rw [List.filter_cons]
      change (if (center i != center i) then
        i :: rest.filter (fun j => center j != center j)
        else rest.filter (fun j => center j != center j)) = []
      rw [bne_self_eq_false]
      exact ih
  rw [empty (List.finRange n)]
  rfl

/-- Pairwise Hamming separation on the actual finite acceptance grid. -/
def SeparatedAt (code : Code n) (d : Nat) : Prop :=
  ∀ a ∈ code.grid.cells, ∀ b ∈ code.grid.cells, a ≠ b → d ≤ distance a b

/-- The local uniform hypergraph, with witnesses supplied by the actual
accepted words at distance `d` from the declared center. -/
def hyperedges (code : Code n) (center : Word n) (d : Nat) : List (List (Fin n)) :=
  (code.grid.cells.filter (fun word => decide (distance center word = d))).map (differences center)

theorem hyperedge_size {code : Code n} {center : Word n} {d : Nat} {edge : List (Fin n)}
    (listed : edge ∈ hyperedges code center d) : edge.length = d := by
  obtain ⟨word,selection,rfl⟩ := List.mem_map.mp listed
  exact of_decide_eq_true (List.mem_filter.mp selection).2

/-- An edge never repeats a coordinate. -/
theorem hyperedge_nodup {code : Code n} {center : Word n} {d : Nat} {edge : List (Fin n)}
    (listed : edge ∈ hyperedges code center d) : edge.Nodup := by
  obtain ⟨word,_,rfl⟩ := List.mem_map.mp listed
  exact List.Pairwise.filter _ (finRange_nodup n)

/-- On a binary alphabet the flip support, together with the center,
determines the target word even when the support is given in another order. -/
theorem word_eq_of_difference_members (center a b : Word n)
    (same : ∀ i, i ∈ differences center a ↔ i ∈ differences center b) : a = b := by
  funext i
  have atI := same i
  simp only [differences,List.mem_filter,List.mem_finRange,true_and] at atI
  cases c : center i <;> cases va : a i <;> cases vb : b i <;> simp_all

private theorem difference_injective (center : Word n) : Function.Injective (differences center) :=
  fun a b equal => word_eq_of_difference_members center a b (fun i => by rw [equal])

/-- Distinct accepted target words give distinct local edges. Thus
summing one edge monomial per target does not double count transfers. -/
theorem hyperedges_nodup (code : Code n) (center : Word n) (d : Nat) : (hyperedges code center d).Nodup :=
  ConstructivePermutation.nodup_map_of_injective_on _ _ (fun a _ b _ eq => difference_injective center eq)
    (List.Pairwise.filter _ code.grid.distinct)

/-- The ordinary overlap count of the two flip supports. -/
def overlap (center a b : Word n) : Nat :=
  ((differences center a).filter (fun i => center i != b i)).length

private theorem distance_partition (center a b : Word n) (coords : List (Fin n)) :
    (coords.filter (fun i => a i != b i)).length+
      2*((coords.filter (fun i => center i != a i)).filter (fun i => center i != b i)).length =
      (coords.filter (fun i => center i != a i)).length+(coords.filter (fun i => center i != b i)).length := by
  induction coords with
  | nil => rfl
  | cons i rest ih =>
    cases c : center i <;> cases x : a i <;> cases y : b i <;> simp [c,x,y,Nat.mul_succ] at ih ⊢ <;> omega

/-- The symmetric difference of the two flip supports measures the
actual distance between their target words. -/
theorem distance_overlap (center a b : Word n) :
    distance a b+2*overlap center a b = distance center a+distance center b :=
  distance_partition center a b (List.finRange n)

/-- Two distinct local `d`-edges can share at most `⌊d/2⌋` coordinates
in a code of minimum distance `d`. Keeping the bound without division
makes it usable at both even and odd distances. -/
theorem overlap_bound (code : Code n) {d : Nat} (separated : SeparatedAt code d)
    (center a b : Word n) (aIn : a ∈ code.grid.cells) (bIn : b ∈ code.grid.cells) (different : a ≠ b)
    (first : distance center a = d) (second : distance center b = d) : 2*overlap center a b ≤ d := by
  have space := separated a aIn b bIn different
  have counts := distance_overlap center a b
  omega

/-- The `d=2` flip supports are exactly the two endpoints of the
previously implemented local graph edges, as an unordered support. -/
theorem doubleFlip_differences (center : Word n) (i j : Fin n) (distinct : i ≠ j) :
    (differences center (doubleFlip center i j)).Perm [i,j] := by
  apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ (List.Pairwise.filter _ (finRange_nodup n))
  · simp [distinct]
  · intro k
    simp only [differences,List.mem_filter,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false]
    by_cases first : k = i
    · subst k
      rw [doubleFlip,flipAt_here,flipAt_else _ _ _ distinct]
      cases center i <;> simp
    · by_cases second : k = j
      · subst k
        rw [doubleFlip,flipAt_else _ _ _ first,flipAt_here]
        cases center j <;> simp [first]
      · rw [doubleFlip,flipAt_else _ _ _ first,flipAt_else _ _ _ second]
        simp [first,second]

theorem graph_edge_in_hypergraph (code : Code n) (center : Word n) (i j : Fin n)
    (edge : (code.flipGraph center).edge i j = true) :
    ∃ support ∈ hyperedges code center 2, support.Perm [i,j] := by
  have distinct : i ≠ j := by
    intro same
    subst j
    have no := (code.flipGraph center).loopless i
    rw [no] at edge
    cases edge
  have support := doubleFlip_differences center i j distinct
  have accepted : code.accept (doubleFlip center i j) = true := by
    simpa only [Code.flipGraph,if_neg distinct] using edge
  have listed : doubleFlip center i j ∈ code.grid.cells := (code.accepts_iff _).mp accepted
  refine ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨listed,decide_eq_true support.length_eq⟩),support⟩

/-- Every degree-two hyperedge is an edge of the original flip graph.
The support is unordered, so this statement applies to either ordering
of its endpoints. Together with the forward direction it identifies
the incidence data used by the distance-two frontier. -/
theorem hypergraph_edge_in_graph (code : Code n) (center : Word n) (i j : Fin n)
    (edge : List (Fin n)) (listed : edge ∈ hyperedges code center 2)
    (endpoints : edge.Perm [i,j]) : (code.flipGraph center).edge i j = true := by
  have distinct : i ≠ j := by
    have simple := endpoints.nodup_iff.mp (hyperedge_nodup listed)
    intro same
    subst j
    exact (List.nodup_cons.mp simple).1 List.mem_cons_self
  obtain ⟨word,selected,rfl⟩ := List.mem_map.mp listed
  have forward := doubleFlip_differences center i j distinct
  have wordEq := word_eq_of_difference_members center word (doubleFlip center i j)
    (fun k => (endpoints.mem_iff : k ∈ differences center word ↔ k ∈ [i,j]).trans forward.mem_iff.symm)
  have accepted := (code.accepts_iff word).mpr (List.mem_filter.mp selected).1
  simpa only [Code.flipGraph,if_neg distinct,← wordEq] using accepted

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
