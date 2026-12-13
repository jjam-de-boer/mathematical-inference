import Thesis.Probability.Distros.SharedSeedCode
import Thesis.Probability.MotzkinStraus
import Thesis.Probability.FiniteEnumerationBounds

/-!
# Flip graphs and a reduction from the clique number

At an accepted word, each edge records a two-coordinate excursion that
lands in another accepted word. An arbitrary graph can be encoded by the
zero word together with the indicator words of its edges. At zero its
flip graph is the supplied graph. At an edge word, swapping the two
endpoints of that word carries every local edge to an original edge.
This prevents other centers from enlarging the maximum clique number.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open MotzkinStraus FiniteProbRecord FiniteProduct

local instance cliqueWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat}

def doubleFlip (word : Word n) (i j : Fin n) : Word n := flipAt i (flipAt j word)

theorem doubleFlip_commute (word : Word n) (i j : Fin n) :
    doubleFlip word i j = doubleFlip word j i := by
  by_cases same : i = j
  · subst j; rfl
  · funext t
    by_cases atI : t = i
    · subst t; simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ same]
    · by_cases atJ : t = j
      · subst t; simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ atI]
      · simp only [doubleFlip, flipAt_else _ _ _ atI, flipAt_else _ _ _ atJ]

def Code.flipGraph (code : Code n) (center : Word n) : Graph (Fin n) where
  edge i j := if i = j then false else code.accept (doubleFlip center i j)
  symmetric i j := by
    rw [doubleFlip_commute center i j]
    by_cases equal : i = j
    · subst j; rfl
    · simp only [if_neg equal, if_neg (Ne.symm equal)]
  loopless i := if_pos rfl

def Code.localClique (code : Code n) (center : Word n) : (code.flipGraph center).LargestClique :=
  (code.flipGraph center).largestClique (List.finRange n) (finRange_nodup n) List.mem_finRange

/-- A code with two distinct words has a nonempty coordinate alphabet. -/
theorem Code.dim_positive (code : Code n) (multiple : 2 ≤ code.grid.cells.length) : 0 < n := by
  cases n with
  | succ n => exact Nat.succ_pos n
  | zero =>
    have distinct := code.grid.distinct
    generalize code.grid.cells = cells at multiple distinct
    rcases cells with _ | ⟨x, rest⟩
    · simp only [List.length_nil] at multiple; omega
    · rcases rest with _ | ⟨y, tail⟩
      · simp only [List.length_cons, List.length_nil] at multiple; omega
      · have equal : x = y := funext (fun t => Fin.elim0 t)
        exact False.elim ((List.nodup_cons.mp distinct).1 (equal ▸ (.head tail : y ∈ y :: tail)))

private def Code.selectCenter (code : Code n) (default : Word n) (others : List (Word n)) :
    { best : Word n // (best = default ∨ best ∈ others) ∧
      ∀ center, (center = default ∨ center ∈ others) →
        (code.localClique center).vertices.length ≤ (code.localClique best).vertices.length } :=
  match others with
  | [] => ⟨default, Or.inl rfl, fun center listed => by
      rcases listed with rfl | none
      · exact Nat.le_refl _
      · exact False.elim (List.not_mem_nil none)⟩
  | word :: rest =>
    let best := code.selectCenter default rest
    if larger : (code.localClique best.val).vertices.length ≤ (code.localClique word).vertices.length then
      ⟨word, Or.inr (.head _), fun center listed => by
        rcases listed with equal | member
        · rw [equal]
          exact Nat.le_trans (best.property.2 default (Or.inl rfl)) larger
        · rcases List.mem_cons.mp member with rfl | restMem
          · exact Nat.le_refl _
          · exact Nat.le_trans (best.property.2 center (Or.inr restMem)) larger⟩
    else
      ⟨best.val, best.property.1.imp_right (.tail word), fun center listed => by
        rcases listed with equal | member
        · exact best.property.2 center (Or.inl equal)
        · rcases List.mem_cons.mp member with rfl | restMem
          · exact Nat.le_of_lt (Nat.lt_of_not_ge larger)
          · exact best.property.2 center (Or.inr restMem)⟩

/-- The selected accepted center with largest flip-graph clique. The finite
selection is effective even in a code with singleton acceptance. For the
cubic coefficient we use it only in the two-or-more-word case. -/
def Code.bestCenter (code : Code n) : Word n :=
  (code.selectCenter code.defaultWord code.grid.cells).val

theorem Code.bestCenter_in (code : Code n) : code.bestCenter ∈ code.grid.cells := by
  rcases (code.selectCenter code.defaultWord code.grid.cells).property.1 with equal | listed
  · change code.bestCenter = code.defaultWord at equal
    rw [equal]; exact code.defaultWord_in
  · exact listed

def Code.maxFlipCliqueSize (code : Code n) : Nat := (code.localClique code.bestCenter).vertices.length

theorem Code.localClique_bound (code : Code n) (center : Word n) (listed : center ∈ code.grid.cells) :
    (code.localClique center).vertices.length ≤ code.maxFlipCliqueSize :=
  (code.selectCenter code.defaultWord code.grid.cells).property.2 center (Or.inr listed)

theorem Code.maxFlipClique_positive (code : Code n) (multiple : 2 ≤ code.grid.cells.length) :
    0 < code.maxFlipCliqueSize := (code.localClique code.bestCenter).positive ⟨0, code.dim_positive multiple⟩

namespace GraphCode

variable (graph : Graph (Fin n))

def zeroWord : Word n := fun _ => false

def pairWord (a b : Fin n) : Word n := fun i => decide (i = a ∨ i = b)

theorem pairWord_commute (a b : Fin n) : pairWord a b = pairWord b a := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pairWord, decide_eq_true_eq, or_comm]

/-- Store each undirected edge once, choosing its increasing orientation. -/
def edges : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap (fun a => (List.finRange n).map (fun b => (a, b)))).filter
    (fun entry => decide (entry.1 < entry.2) && graph.edge entry.1 entry.2)

theorem mem_edges (a b : Fin n) : (a, b) ∈ edges graph ↔ a < b ∧ graph.edge a b = true := by
  change (a,b) ∈ edges graph ↔ _
  simp only [edges, List.mem_filter, Bool.and_eq_true_iff, decide_eq_true_eq]
  exact ⟨And.right, fun active => ⟨List.mem_flatMap.mpr
    ⟨a, List.mem_finRange a, List.mem_map_of_mem (List.mem_finRange b)⟩, active⟩⟩

/-- Only the accepted words are emitted. The encoding does not enumerate
all `2^n` words, and its length bound uses the already filtered edge list. -/
def words : List (Word n) := deduplicate (zeroWord :: (edges graph).map (fun p => pairWord p.1 p.2))

theorem mem_words (word : Word n) : word ∈ words graph ↔
    word = zeroWord ∨ ∃ a b, a < b ∧ graph.edge a b = true ∧ word = pairWord a b := by
  rw [words, mem_deduplicate, List.mem_cons]
  apply or_congr_right
  constructor
  · intro listed
    obtain ⟨⟨a,b⟩, entry, rfl⟩ := List.mem_map.mp listed
    obtain ⟨sorted, edge⟩ := (mem_edges graph a b).mp entry
    exact ⟨a, b, sorted, edge, rfl⟩
  · intro existsPair
    obtain ⟨a, b, sorted, edge, rfl⟩ := existsPair
    exact List.mem_map_of_mem ((mem_edges graph a b).mpr ⟨sorted, edge⟩)

theorem zero_in : (zeroWord : Word n) ∈ words graph := (mem_words graph _).mpr (Or.inl rfl)

private theorem pair_at_first (a b : Fin n) : pairWord a b a = true := by simp [pairWord]
private theorem pair_at_second (a b : Fin n) : pairWord a b b = true := by simp [pairWord]

private theorem ordered_pair_injective (a b c d : Fin n) (ab : a < b) (cd : c < d)
    (equal : pairWord a b = pairWord c d) : (a,b) = (c,d) := by
  have first : a = c ∨ a = d := of_decide_eq_true ((congrFun equal a).symm.trans (pair_at_first _ _))
  have second : b = c ∨ b = d := of_decide_eq_true ((congrFun equal b).symm.trans (pair_at_second _ _))
  have different := Fin.ne_of_lt ab
  rcases first with rfl | rfl <;> rcases second with rfl | rfl
  · exact False.elim (different rfl)
  · rfl
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt cd) ab)
  · exact False.elim (different rfl)

/-- The order on the two endpoints makes each generated indicator unique.
The zero word also has distinct support. Thus a serializer can write
these words immediately without invoking the abstract deduplicator. -/
theorem words_direct : words graph = zeroWord :: (edges graph).map (fun p => pairWord p.1 p.2) := by
  apply dedupIdentity
  apply List.nodup_cons.mpr
  constructor
  · intro appears
    obtain ⟨⟨a,b⟩, _, equal⟩ := List.mem_map.mp appears
    have check := congrFun equal a
    rw [pair_at_first] at check
    cases check
  · apply ConstructivePermutation.nodup_map_of_injective_on _ _
    · intro ⟨a,b⟩ first ⟨c,d⟩ second equal
      exact ordered_pair_injective a b c d ((mem_edges graph a b).mp first).1
        ((mem_edges graph c d).mp second).1 equal
    · apply List.Pairwise.filter
      have flatten (rows : List (Fin n)) :
          rows.flatMap (fun a => (List.finRange n).map (fun b => (a,b))) =
            ConstructivePermutation.pairList rows (List.finRange n) := by
        induction rows with
        | nil => rfl
        | cons a rest ih => simp only [List.flatMap_cons, ConstructivePermutation.pairList, ih]
      rw [flatten]
      exact ConstructivePermutation.pairList_nodup _ _ (finRange_nodup n) (finRange_nodup n)
where
  dedupIdentity (items : List (Word n)) (distinct : items.Nodup) : deduplicate items = items := by
    induction items with
    | nil => rfl
    | cons word rest ih =>
      have separated := List.nodup_cons.mp distinct
      rw [deduplicate, ih separated.2, if_neg separated.1]


theorem mem_pair (a b : Fin n) (distinct : a ≠ b) : pairWord a b ∈ words graph ↔ graph.edge a b = true := by
  constructor
  · intro listed
    rcases (mem_words graph _).mp listed with zero | ⟨c, d, _, edge, equal⟩
    · have impossible := congrFun zero a
      rw [pair_at_first] at impossible
      cases impossible
    · have first : a = c ∨ a = d := of_decide_eq_true ((congrFun equal a).symm.trans (pair_at_first _ _))
      have second : b = c ∨ b = d := of_decide_eq_true ((congrFun equal b).symm.trans (pair_at_second _ _))
      rcases first with rfl | rfl <;> rcases second with rfl | rfl
      · exact False.elim (distinct rfl)
      · exact edge
      · rwa [graph.symmetric]
      · exact False.elim (distinct rfl)
  · intro edge
    rcases Nat.lt_or_gt_of_ne (show a.val ≠ b.val from fun equal => distinct (Fin.ext equal)) with before | after
    · exact (mem_words graph _).mpr (Or.inr ⟨a, b, before, edge, rfl⟩)
    · exact (mem_words graph _).mpr (Or.inr ⟨b, a, after, (graph.symmetric b a).trans edge,
        pairWord_commute a b⟩)

/-- One true bit cannot be an edge word or the all-zero word. -/
private theorem single_reject (word : Word n) (i : Fin n) (yes : word i = true)
    (unique : ∀ j, word j = true → j = i) : word ∉ words graph := by
  intro listed
  rcases (mem_words graph word).mp listed with rfl | ⟨a, b, order, _, rfl⟩
  · cases yes
  · exact (Fin.ne_of_lt order) ((unique a (pair_at_first a b)).trans (unique b (pair_at_second a b)).symm)

/-- Three distinct active coordinates already exclude both permitted weights.
This also rejects a four-coordinate excursion between disjoint pairs. -/
private theorem triple_reject (word : Word n) (i j k : Fin n)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (first : word i = true) (second : word j = true) (third : word k = true) :
    word ∉ words graph := by
  intro listed
  rcases (mem_words graph word).mp listed with rfl | ⟨a, b, _, _, rfl⟩
  · cases first
  · rcases (of_decide_eq_true first : i = a ∨ i = b) with hi | hi <;>
      rcases (of_decide_eq_true second : j = a ∨ j = b) with hj | hj <;>
      rcases (of_decide_eq_true third : k = a ∨ k = b) with hk | hk <;>
      first | exact ij (hi.trans hj.symm) | exact ik (hi.trans hk.symm) | exact jk (hj.trans hk.symm)

private theorem separated (i : Fin n) (word : Word n) (listed : word ∈ words graph) :
    flipAt i word ∉ words graph := by
  rcases (mem_words graph word).mp listed with rfl | ⟨a,b,order,_,rfl⟩
  · apply single_reject graph _ i (by simp only [flipAt_here, zeroWord, Bool.not_false])
    intro j yes
    by_cases same : j = i
    · exact same
    · rw [flipAt_else _ _ _ same] at yes
      cases yes
  · have ab := Fin.ne_of_lt order
    by_cases ai : i = a
    · subst i
      apply single_reject graph _ b (by rw [flipAt_else _ _ _ (Ne.symm ab), pair_at_second])
      intro j yes
      by_cases ja : j = a
      · subst j; rw [flipAt_here, pair_at_first] at yes; cases yes
      · rw [flipAt_else _ _ _ ja] at yes
        exact (of_decide_eq_true yes : j = a ∨ j = b).resolve_left ja
    · by_cases bi : i = b
      · subst i
        apply single_reject graph _ a (by rw [flipAt_else _ _ _ ab, pair_at_first])
        intro j yes
        by_cases jb : j = b
        · subst j; rw [flipAt_here, pair_at_second] at yes; cases yes
        · rw [flipAt_else _ _ _ jb] at yes
          exact (of_decide_eq_true yes : j = a ∨ j = b).resolve_right jb
      · apply triple_reject graph _ a b i ab (Ne.symm ai) (Ne.symm bi)
        · rw [flipAt_else _ _ _ (Ne.symm ai), pair_at_first]
        · rw [flipAt_else _ _ _ (Ne.symm bi), pair_at_second]
        · simp only [flipAt_here, pairWord, ai, bi, or_self, decide_false, Bool.not_false]

def code : Code n where
  grid := ⟨words graph, deduplicate_nodup _⟩
  positive := List.length_pos_of_mem (zero_in graph)
  separated := separated graph

/-- The straightforward explicit bit-table encoding uses at most `n` bits
for each edge word or the zero word. This is a size statement about the
output itself and makes no numerical-precision or clique-search claim. -/
theorem bit_size : (code graph).grid.cells.length * n ≤ ((edges graph).length + 1) * n := by
  apply Nat.mul_le_mul_right
  have bound := deduplicate_length_le (zeroWord :: (edges graph).map (fun p => pairWord p.1 p.2))
  simpa only [code, words, List.length_cons, List.length_map] using bound

theorem edges_length_le : (edges graph).length ≤ n * n := by
  have blocks := length_flatMap_of_length (List.finRange n)
    (fun a => (List.finRange n).map (fun b => (a, b))) n
    (fun _ => by simp only [List.length_map, List.length_finRange])
  rw [List.length_finRange] at blocks
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq blocks)

/-- The output bit count is polynomial even when the input graph is dense. -/
theorem bit_size_polynomial : (code graph).grid.cells.length * n ≤ (n * n + 1) * n :=
  Nat.le_trans (bit_size graph) (Nat.mul_le_mul_right _ (Nat.add_le_add_right (edges_length_le graph) _))

/-- At least one edge ensures the encoding falls in the nonsingleton case
of the entropy expansion. -/
theorem multiple_of_edge (a b : Fin n) (active : graph.edge a b = true) :
    2 ≤ (code graph).grid.cells.length := by
  have distinct : a ≠ b := by
    intro same
    subst b
    rw [graph.loopless] at active
    cases active
  have pairIn := (mem_pair graph a b distinct).mpr active
  have zeroIn := zero_in graph
  have different : (zeroWord : Word n) ≠ pairWord a b := by
    intro equal
    have compared := congrFun equal a
    rw [pair_at_first] at compared
    cases compared
  change pairWord a b ∈ (code graph).grid.cells at pairIn
  change zeroWord ∈ (code graph).grid.cells at zeroIn
  generalize (code graph).grid.cells = listed at pairIn zeroIn ⊢
  cases listed with
  | nil => exact False.elim (List.not_mem_nil zeroIn)
  | cons head rest =>
    cases rest with
    | nil => exact False.elim (different ((List.mem_singleton.mp zeroIn).trans
        (List.mem_singleton.mp pairIn).symm))
    | cons second tail => simp only [List.length_cons]; omega

private theorem flip_zero_pair (i j : Fin n) (different : i ≠ j) :
    doubleFlip zeroWord i j = pairWord i j := by
  funext t
  by_cases ti : t = i
  · subst t; simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ different,
      zeroWord, Bool.not_false, pair_at_first]
  · by_cases tj : t = j
    · subst t; simp only [doubleFlip, flipAt_else _ _ _ ti, flipAt_here, zeroWord,
        Bool.not_false, pair_at_second]
    · simp only [doubleFlip, flipAt_else _ _ _ ti, flipAt_else _ _ _ tj, zeroWord,
        pairWord, ti, tj, or_self, decide_false]

/-- The zero center reproduces the original adjacency exactly. -/
theorem edge_at_zero (i j : Fin n) : ((code graph).flipGraph zeroWord).edge i j = graph.edge i j := by
  by_cases equal : i = j
  · subst j; rw [((code graph).flipGraph zeroWord).loopless, graph.loopless]
  · change (if i = j then false else (code graph).accept (doubleFlip zeroWord i j)) = graph.edge i j
    rw [if_neg equal, flip_zero_pair _ _ equal]
    apply Bool.eq_iff_iff.mpr
    exact ((code graph).accepts_iff _).trans (mem_pair graph i j equal)

/-- A two-coordinate move from an edge indicator can either delete that
edge (when both endpoints are flipped), or change one endpoint. -/
private theorem flip_at_endpoint (a b j : Fin n) (ab : a ≠ b) (ja : j ≠ a) :
    doubleFlip (pairWord a b) a j = if j = b then zeroWord else pairWord b j := by
  funext t
  by_cases jb : j = b
  · subst j
    rw [if_pos (show b = b from rfl)]
    by_cases ta : t = a
    · subst t; simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ ab,
        pair_at_first, Bool.not_true, zeroWord]
    · by_cases tb : t = b
      · subst t; simp only [doubleFlip, flipAt_else _ _ _ ta, flipAt_here,
          pair_at_second, Bool.not_true, zeroWord]
      · simp only [doubleFlip, flipAt_else _ _ _ ta, flipAt_else _ _ _ tb,
          pairWord, ta, tb, or_self, decide_false, zeroWord]
  · rw [if_neg jb]
    by_cases ta : t = a
    · subst t; rw [doubleFlip, flipAt_here, flipAt_else _ _ _ (Ne.symm ja), pair_at_first]
      simp only [Bool.not_true, pairWord, ab, Ne.symm ja, or_self, decide_false]
    · by_cases tb : t = b
      · subst t; simp only [doubleFlip, flipAt_else _ _ _ ta, flipAt_else _ _ _ (Ne.symm jb),
          pair_at_second, pair_at_first]
      · by_cases tj : t = j
        · subst t; simp only [doubleFlip, flipAt_else _ _ _ ta, flipAt_here, pairWord,
            ja, jb, or_self, decide_false, Bool.not_false, or_true, decide_true]
        · simp only [doubleFlip, flipAt_else _ _ _ ta, flipAt_else _ _ _ tj,
            pairWord, ta, tb, tj, or_self, decide_false]

private def swapIndex (a b i : Fin n) : Fin n := if i = a then b else if i = b then a else i

private theorem swapIndex_symm (a b i : Fin n) : swapIndex a b i = swapIndex b a i := by
  by_cases ab : a = b
  · subst b; rfl
  · by_cases ia : i = a
    · subst i; simp only [swapIndex, if_true, if_neg ab]
    · by_cases ib : i = b
      · subst i; simp only [swapIndex, if_true, if_neg ia]
      · simp only [swapIndex, if_neg ia, if_neg ib]

private theorem endpoint_edge (a b j : Fin n) (sorted : a ≠ b) (active : graph.edge a b = true)
    (localEdge : ((code graph).flipGraph (pairWord a b)).edge a j = true) :
    graph.edge (swapIndex a b a) (swapIndex a b j) = true := by
  by_cases aj : a = j
  · subst j
    rw [Graph.loopless] at localEdge
    cases localEdge
  change (if a = j then false else (code graph).accept (doubleFlip (pairWord a b) a j)) = true at localEdge
  rw [if_neg aj, flip_at_endpoint a b j sorted (Ne.symm aj)] at localEdge
  by_cases jb : j = b
  · subst j
    simp only [swapIndex, if_true, if_neg (Ne.symm sorted)]
    exact (graph.symmetric b a).trans active
  · simp only [swapIndex, if_true, if_neg (Ne.symm aj), if_neg jb]
    rw [if_neg jb] at localEdge
    exact (mem_pair graph b j (Ne.symm jb)).mp (((code graph).accepts_iff _).mp localEdge)

/-- Swapping the two occupied coordinates of a nonzero center embeds its
local edges in the original graph. If neither endpoint was occupied, the
result would still have both old ones and at least one new one, hence be
rejected. If both endpoints were occupied, their edge was already present. -/
private theorem edge_at_edge (a b : Fin n) (ab : a ≠ b) (active : graph.edge a b = true)
    (i j : Fin n) (localEdge : ((code graph).flipGraph (pairWord a b)).edge i j = true) :
    graph.edge (swapIndex a b i) (swapIndex a b j) = true := by
  by_cases ia : i = a
  · subst i
    exact endpoint_edge graph a b j ab active localEdge
  · by_cases ib : i = b
    · subst i
      rw [swapIndex_symm a b b, swapIndex_symm a b j]
      rw [pairWord_commute a b] at localEdge
      exact endpoint_edge graph b a j (Ne.symm ab) ((graph.symmetric b a).trans active) localEdge
    · by_cases ja : j = a
      · subst j
        rw [graph.symmetric]
        exact endpoint_edge graph a b i ab active
          ((((code graph).flipGraph (pairWord a b)).symmetric a i).trans localEdge)
      · by_cases jb : j = b
        · subst j
          rw [graph.symmetric, swapIndex_symm a b b, swapIndex_symm a b i]
          have opposite := (((code graph).flipGraph (pairWord a b)).symmetric b i).trans localEdge
          rw [pairWord_commute a b] at opposite
          exact endpoint_edge graph b a i (Ne.symm ab) ((graph.symmetric b a).trans active) opposite
        · by_cases ij : i = j
          · subst j
            rw [Graph.loopless] at localEdge
            cases localEdge
          change (if i = j then false else (code graph).accept (doubleFlip (pairWord a b) i j)) = true at localEdge
          rw [if_neg ij] at localEdge
          exfalso
          apply triple_reject graph (doubleFlip (pairWord a b) i j) a b i ab (Ne.symm ia) (Ne.symm ib)
          · simp only [doubleFlip, flipAt_else _ _ _ (Ne.symm ia), flipAt_else _ _ _ (Ne.symm ja), pair_at_first]
          · simp only [doubleFlip, flipAt_else _ _ _ (Ne.symm ib), flipAt_else _ _ _ (Ne.symm jb), pair_at_second]
          · simp only [doubleFlip, flipAt_here, flipAt_else _ _ _ ij, pairWord, ia, ib, or_self, decide_false, Bool.not_false]
          · exact ((code graph).accepts_iff _).mp localEdge

/-- The largest local clique across accepted words has precisely the input
clique number. Zero attains that size, and the vertex swap bounds the size
at every other center, even when the input graph is triangle-free. -/
theorem clique_recovery (largest : graph.LargestClique) :
    ((code graph).localClique zeroWord).vertices.length = largest.vertices.length ∧
      ∀ center ∈ (code graph).grid.cells,
        ((code graph).localClique center).vertices.length ≤ largest.vertices.length := by
  have atZero (xs : List (Fin n)) : ((code graph).flipGraph zeroWord).Clique xs ↔ graph.Clique xs := by
    constructor <;> intro clique <;> apply clique.imp <;> intro i j edge
    · exact (edge_at_zero graph i j).symm.trans edge
    · exact (edge_at_zero graph i j).trans edge
  have zeroEq : ((code graph).localClique zeroWord).vertices.length = largest.vertices.length :=
    Nat.le_antisymm (largest.bounds _ ((atZero _).mp ((code graph).localClique zeroWord).clique))
      (((code graph).localClique zeroWord).bounds _ ((atZero _).mpr largest.clique))
  refine ⟨zeroEq, fun center listed => ?_⟩
  rcases (mem_words graph center).mp listed with rfl | ⟨a,b,order,active,rfl⟩
  · exact Nat.le_of_eq zeroEq
  · let localBest := (code graph).localClique (pairWord a b)
    have mapped : graph.Clique (localBest.vertices.map (swapIndex a b)) := by
      apply List.pairwise_map.mpr
      exact localBest.clique.imp (fun edge => edge_at_edge graph a b (Fin.ne_of_lt order) active _ _ edge)
    have bound := largest.bounds _ mapped
    rwa [List.length_map] at bound

theorem maxFlipCliqueSize_eq (largest : graph.LargestClique) :
    (code graph).maxFlipCliqueSize = largest.vertices.length := by
  have recovery := clique_recovery graph largest
  exact Nat.le_antisymm (recovery.2 _ (code graph).bestCenter_in)
    (recovery.1 ▸ (code graph).localClique_bound zeroWord (zero_in graph))

end GraphCode

end Thesis.Probability.Distros.SharedSeedAcceptance
