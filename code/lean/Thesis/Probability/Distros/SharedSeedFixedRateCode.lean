import Thesis.Probability.Distros.SharedSeedParity
import Thesis.Probability.Distros.SharedSeedCodeCliques

/-!
# An explicit parity code for the one-third rejection problem

The parity block supplies `M` closely related accepted words. The graph
block contributes one word per edge. Each filler uses a private, long,
even block, so a product concentrated near a filler cannot also supply
the parity block. A common zero coordinate is reserved for thinning.

Only the free parity bits are enumerated as a cube. The vertex and filler
words are written directly.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProduct MotzkinStraus

/-- The inequalities for the cell cap `2/(3*(2*M+1))` are equivalent
to these two rounded-up integer lower bounds on `M`. -/
def minimumSize (n m : Nat) : Nat :=
  max (max 1 m) (max ((200*(m+5)+2)/6) ((768*n*n+2)/6))

theorem minimumSize_spec (n m M : Nat) :
    minimumSize n m ≤ M ↔
      1 ≤ M ∧ m ≤ M ∧ 200*(m+5) ≤ 3*(2*M+1) ∧ 768*n*n ≤ 3*(2*M+1) := by
  simp only [minimumSize, Nat.max_le]
  constructor
  · intro ⟨⟨positive, edges⟩, ⟨edgeRadius, vertexRadius⟩⟩
    exact ⟨positive, edges, by omega, by omega⟩
  · intro ⟨positive, edges, edgeRadius, vertexRadius⟩
    exact ⟨⟨positive, edges⟩, ⟨by omega, by omega⟩⟩

/-- The exponent of the least power of two at or above the integer
threshold. Subtracting one keeps an exact power of two unchanged. -/
def exponent (n m : Nat) : Nat :=
  if minimumSize n m = 1 then 0 else (minimumSize n m - 1).log2 + 1

def blockSize (n m : Nat) : Nat := 2 ^ exponent n m

theorem blockSize_spec (n m : Nat) :
    minimumSize n m ≤ blockSize n m ∧
      ∀ j, minimumSize n m ≤ 2^j → blockSize n m ≤ 2^j := by
  have positive : 1 ≤ minimumSize n m :=
    ((minimumSize_spec _ _ _).mp (Nat.le_refl _)).1
  unfold blockSize exponent
  split
  next one =>
    rw [one]
    exact ⟨by decide, fun j _ => Nat.pow_pos (by decide)⟩
  next above =>
    have below := Nat.lt_log2_self (n := minimumSize n m - 1)
    have nonzero : minimumSize n m - 1 ≠ 0 := by omega
    refine ⟨by omega, fun j fits => ?_⟩
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.succ_le_of_lt
    apply (Nat.log2_lt nonzero).mpr
    omega

/-- The padding is polynomial even if the input graph is sparse. -/
theorem blockSize_le (n m : Nat) : blockSize n m ≤ 2 * minimumSize n m := by
  unfold blockSize exponent
  split
  next one => rw [one]; decide
  next above =>
    have positive : 1 ≤ minimumSize n m :=
      ((minimumSize_spec _ _ _).mp (Nat.le_refl _)).1
    have nonzero : minimumSize n m - 1 ≠ 0 := by omega
    have power := Nat.log2_self_le nonzero
    rw [Nat.pow_succ, Nat.mul_comm]
    omega

/-- Concatenation is literal: the left and right projections use the
same embeddings as the product-factorization lemma. -/
def join (left : Word l) (right : Word r) : Word (l+r) :=
  Fin.addCases left right

@[simp] theorem join_left (left : Word l) (right : Word r) (i : Fin l) :
    join left right (i.castAdd r) = left i := Fin.addCases_left i

@[simp] theorem join_right (left : Word l) (right : Word r) (i : Fin r) :
    join left right (Fin.natAdd l i) = right i := Fin.addCases_right i

/-- The parity of a concatenation is the XOR of its two parities. -/
theorem odd_join (left : Word l) (right : Word r) :
    Parity.odd (join left right) = Bool.xor (Parity.odd left) (Parity.odd right) := by
  induction r with
  | zero =>
    rw [show join left right = left from funext (fun i => join_left left right i)]
    cases Parity.odd left <;> rfl
  | succ r ih =>
    let init : Word r := fun j => right j.castSucc
    have earlier : (fun i : Fin (l+r) => join left right i.castSucc) = join left init := by
      funext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact (join_left left right j).trans (join_left left init j).symm
      · rw [← Fin.natAdd_castSucc, join_right, join_right]
    have last : join left right (Fin.last (l+r)) = right (Fin.last r) := by
      exact (congrArg (join left right) (Fin.natAdd_last (m := r) (n := l)).symm).trans
        (join_right left right (Fin.last r))
    rw [Parity.odd_succ (n := l+r) (join (l := l) (r := r+1) left right), earlier, ih, Parity.odd_succ right,last]
    change Bool.xor (Bool.xor (Parity.odd left) (Parity.odd init)) _ =
      Bool.xor (Parity.odd left) (Bool.xor (Parity.odd init) _)
    cases Parity.odd left <;> cases Parity.odd init <;> cases right (Fin.last r) <;> rfl

theorem odd_zero (n : Nat) : Parity.odd (GraphCode.zeroWord : Word n) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Parity.odd_succ]; change Bool.xor (Parity.odd (GraphCode.zeroWord : Word n)) false = false
                 rw [ih]; rfl

theorem odd_edge (i j : Fin n) (different : i ≠ j) :
    Parity.odd (GraphCode.pairWord i j) = false := by
  have two : GraphCode.pairWord i j = flipAt i (flipAt j GraphCode.zeroWord) := by
    funext k
    by_cases ki : k = i
    · subst k
      simp only [GraphCode.pairWord, true_or, decide_true, flipAt_here,
        flipAt_else j i _ different, GraphCode.zeroWord, Bool.not_false]
    · by_cases kj : k = j
      · subst k
        simp only [GraphCode.pairWord, or_true, decide_true, flipAt_else i j _ ki,
          flipAt_here, GraphCode.zeroWord, Bool.not_false]
      · simp only [GraphCode.pairWord, ki, kj, or_self, decide_false,
          flipAt_else i k _ ki, flipAt_else j k _ kj, GraphCode.zeroWord]
  rw [two, Parity.odd_flip, Parity.odd_flip, odd_zero]
  rfl

variable {n : Nat} (graph : Graph (Fin n))

def edgeCount : Nat := (GraphCode.edges graph).length
def parityFree : Nat := exponent n (edgeCount graph)
def anchorCount : Nat := blockSize n (edgeCount graph)
def codeSize : Nat := 2*anchorCount graph+1
def fillerCount : Nat := anchorCount graph+1-edgeCount graph

/-- A filler uses two copies of a block of length
`12*ceil(log₂(N))`. The two copies together have even parity regardless
of the block length. -/
def fillerHalf : Nat := 12 * (codeSize graph-1).log2.succ

def fillerWidth : Nat := fillerCount graph * fillerHalf graph

/-- Order the independent coordinates as parity, vertex, filler, gate.
The filler section has equal halves with identical block boundaries. -/
def dimension : Nat := (((parityFree graph + 1) + n) + (fillerWidth graph + fillerWidth graph)) + 1

/-- Embed a parity word with zeros on every other coordinate. -/
def parityWord (word : Word (parityFree graph+1)) : Word (dimension graph) :=
  join (join (join word GraphCode.zeroWord) GraphCode.zeroWord) GraphCode.zeroWord

/-- Embed a graph edge with a zero parity block and without using any
filler or thinning coordinate. -/
def edgeWord (p : Fin n × Fin n) : Word (dimension graph) :=
  join (join (join GraphCode.zeroWord (GraphCode.pairWord p.1 p.2)) GraphCode.zeroWord) GraphCode.zeroWord

/-- One half of the two identical filler patterns. -/
def fillerMask (j : Fin (fillerCount graph)) : Word (fillerWidth graph) :=
  fun i => decide (i.val / fillerHalf graph = j.val)

def fillerWord (j : Fin (fillerCount graph)) : Word (dimension graph) :=
  join (join (join GraphCode.zeroWord GraphCode.zeroWord)
    (join (fillerMask graph j) (fillerMask graph j))) GraphCode.zeroWord

/-- The code is generated block by block. The all-zero word occurs only
as the zero parity word, even if the graph has no edges. -/
def words : List (Word (dimension graph)) :=
  ((Parity.code (parityFree graph)).grid.cells.map (parityWord graph)) ++
    ((GraphCode.edges graph).map (edgeWord graph)) ++
    ((List.finRange (fillerCount graph)).map (fillerWord graph))

theorem anchorCount_ge_edges : edgeCount graph ≤ anchorCount graph :=
  ((minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1).2.1

theorem words_length : (words graph).length = codeSize graph := by
  have fits := anchorCount_ge_edges graph
  simp only [words,List.length_append,List.length_map,List.length_finRange,Parity.code_size]
  change anchorCount graph + edgeCount graph + fillerCount graph = codeSize graph
  unfold fillerCount codeSize
  omega

/-- Parities of a projected code word can be checked on its blocks,
without inspecting a list of the ambient assignments. -/
theorem odd_blocks (u : Word (parityFree graph+1)) (v : Word n)
    (f : Word (fillerWidth graph+fillerWidth graph)) (b : Word 1) :
    Parity.odd (join (join (join u v) f) b : Word (dimension graph)) =
      Bool.xor (Bool.xor (Bool.xor (Parity.odd u) (Parity.odd v)) (Parity.odd f)) (Parity.odd b) := by
  calc
    _ = Bool.xor (Parity.odd (join (join u v) f)) (Parity.odd b) :=
      odd_join (join (join u v) f) b
    _ = _ := by rw [odd_join (join u v) f,odd_join u v]

/-- Every stored word has even parity, including the replicated filler
blocks. The separated-code condition follows by one parity toggle. -/
theorem words_even (word : Word (dimension graph)) (listed : word ∈ words graph) :
    Parity.odd word = false := by
  simp only [words,List.mem_append,List.mem_map] at listed
  rcases listed with (⟨u,seen,rfl⟩ | ⟨⟨a,b⟩,seen,rfl⟩) | ⟨j,_,rfl⟩
  · have decomposition := odd_blocks graph u GraphCode.zeroWord GraphCode.zeroWord GraphCode.zeroWord
    change Parity.odd (parityWord graph u) = _ at decomposition
    rw [decomposition,(Parity.mem_cells u).mp seen]
    simp only [odd_zero]
    rfl
  · have ab := ((GraphCode.mem_edges graph a b).mp seen).1
    have decomposition := odd_blocks graph GraphCode.zeroWord (GraphCode.pairWord a b)
      GraphCode.zeroWord GraphCode.zeroWord
    change Parity.odd (edgeWord graph (a,b)) = _ at decomposition
    rw [decomposition,odd_edge a b (Fin.ne_of_lt ab)]
    simp only [odd_zero]
    rfl
  · have decomposition := odd_blocks graph GraphCode.zeroWord GraphCode.zeroWord
      (join (fillerMask graph j) (fillerMask graph j)) GraphCode.zeroWord
    change Parity.odd (fillerWord graph j) = _ at decomposition
    rw [decomposition,odd_join (fillerMask graph j) (fillerMask graph j)]
    simp only [odd_zero]
    cases Parity.odd (fillerMask graph j) <;> rfl


/-- The gate coordinate is last on every emitted word. -/
def gate : Fin (dimension graph) := Fin.natAdd _ (0 : Fin 1)

theorem words_gate_zero (word : Word (dimension graph)) (seen : word ∈ words graph) :
    word (gate graph) = false := by
  simp only [words,List.mem_append,List.mem_map] at seen
  rcases seen with (⟨u,_,rfl⟩ | ⟨p,_,rfl⟩) | ⟨j,_,rfl⟩ <;>
    simp only [gate,parityWord,edgeWord,fillerWord,join_right,GraphCode.zeroWord]

def parityIndex (i : Fin (parityFree graph+1)) : Fin (dimension graph) :=
  ((i.castAdd n).castAdd (fillerWidth graph+fillerWidth graph)).castAdd 1

def vertexIndex (i : Fin n) : Fin (dimension graph) :=
  ((Fin.natAdd (parityFree graph+1) i).castAdd (fillerWidth graph+fillerWidth graph)).castAdd 1

theorem fillerHalf_pos : 0 < fillerHalf graph := Nat.mul_pos (by decide) (Nat.succ_pos _)

/-- Inspect the first position of a filler block to distinguish it from
every other filler and from every parity or graph word. -/
def fillerIndex (j : Fin (fillerCount graph)) : Fin (dimension graph) :=
  let anchor : Fin (fillerWidth graph) :=
    ⟨j.val * fillerHalf graph, Nat.mul_lt_mul_of_pos_right j.isLt (fillerHalf_pos graph)⟩
  (Fin.natAdd (parityFree graph+1+n) (anchor.castAdd (fillerWidth graph))).castAdd 1

theorem fillerWord_at (j k : Fin (fillerCount graph)) :
    fillerWord graph j (fillerIndex graph k) = decide (k = j) := by
  simp only [fillerWord,fillerIndex,join_left,join_right,fillerMask]
  rw [Nat.mul_div_cancel _ (fillerHalf_pos graph)]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨Fin.ext, fun h => congrArg Fin.val h⟩

theorem fillerWord_at_self (j : Fin (fillerCount graph)) :
    fillerWord graph j (fillerIndex graph j) = true := by
  rw [fillerWord_at]
  exact decide_eq_true rfl

theorem words_nodup : (words graph).Nodup := by
  have P := (Parity.code (parityFree graph)).grid.distinct
  have E := (GraphCode.code graph).grid.distinct
  change (GraphCode.words graph).Nodup at E
  rw [GraphCode.words_direct] at E
  have left : ((Parity.code (parityFree graph)).grid.cells.map (parityWord graph)).Nodup :=
    ConstructivePermutation.nodup_map_of_injective_on (parityWord graph) _ (by
      intro x _ y _ same
      funext i
      simpa only [parityWord,parityIndex,join_left] using congrFun same (parityIndex graph i)) P
  have middle := ConstructivePermutation.nodup_map_of_injective_on
    (fun u : Word n => (join (join (join GraphCode.zeroWord u) GraphCode.zeroWord)
      GraphCode.zeroWord : Word (dimension graph)))
    ((GraphCode.edges graph).map (fun p => GraphCode.pairWord p.1 p.2))
    (by
      intro u _ v _ same
      funext i
      simpa only [vertexIndex,join_left,join_right] using congrFun same (vertexIndex graph i))
    (List.nodup_cons.mp E).2
  rw [List.map_map] at middle
  change ((GraphCode.edges graph).map (edgeWord graph)).Nodup at middle
  have right : ((List.finRange (fillerCount graph)).map (fillerWord graph)).Nodup :=
    ConstructivePermutation.nodup_map_of_injective_on _ _ (fun j _ k _ same => by
      have atJ : fillerWord graph j (fillerIndex graph j) =
          fillerWord graph k (fillerIndex graph j) := congrFun same _
      rw [fillerWord_at_self,fillerWord_at] at atJ
      exact of_decide_eq_true atJ.symm) (finRange_nodup _)
  rw [words,List.nodup_append,List.nodup_append]
  refine ⟨⟨left,middle,?_⟩, right, ?_⟩
  · intro x hx y hy same
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨a,b⟩,_,rfl⟩ := List.mem_map.mp hy
    have read := congrFun same (vertexIndex graph a)
    simp only [parityWord,edgeWord,vertexIndex,join_left,join_right,GraphCode.zeroWord,
      GraphCode.pairWord,true_or,decide_true] at read
    cases read
  · intro x hx y hy same
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    rw [List.mem_append] at hx
    have read := congrFun same (fillerIndex graph j)
    rw [fillerWord_at_self] at read
    rcases hx with hx | hx
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      simp only [parityWord,fillerIndex,join_left,join_right,GraphCode.zeroWord] at read
      cases read
    · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
      simp only [edgeWord,fillerIndex,join_left,join_right,GraphCode.zeroWord] at read
      cases read

/-- The actual code qualifies for the separated uniform-acceptance API.
No deduplication pass or scan of the ambient Boolean cube is required. -/
def code : Code (dimension graph) where
  grid := ⟨words graph,words_nodup graph⟩
  positive := by rw [words_length]; exact Nat.succ_pos _
  separated i w seen flipped := by
    have first := words_even graph w seen
    have second := words_even graph (flipAt i w) flipped
    rw [Parity.odd_flip,first] at second
    cases second

theorem code_size : (code graph).grid.cells.length = codeSize graph :=
  words_length graph

/-- The rate is a threshold in the oracle specification. The cap is the
unconditional mass of each code word after thinning to exactly this rate. -/
def rate : QProb := ⟨2,3,by decide⟩

def cellMass : QProb := ⟨2,3*codeSize graph,Nat.mul_pos (by decide) (Nat.succ_pos _)⟩

theorem cellMass_bounds :
    QProb.LE (cellMass graph) ⟨1,100*(edgeCount graph+5),Nat.mul_pos (by decide) (Nat.succ_pos _)⟩ ∧
      (∀ positive : 0 < n, QProb.LE (cellMass graph)
        ⟨1,384*n*n,Nat.mul_pos (Nat.mul_pos (by decide) positive) positive⟩) := by
  obtain ⟨_,_,edges,vertices⟩ :=
    (minimumSize_spec _ _ _).mp (blockSize_spec n (edgeCount graph)).1
  constructor
  · simpa only [QProb.LE,cellMass,codeSize,anchorCount,Nat.one_mul,← Nat.mul_assoc] using edges
  · intro positive
    simpa only [QProb.LE,cellMass,codeSize,anchorCount,Nat.one_mul,← Nat.mul_assoc] using vertices

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
