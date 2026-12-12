import Thesis.Probability.Combinatorics
import Thesis.Probability.ConstructivePermutation

/-!
# The finite Motzkin–Straus bound in integer tickets

Each vertex carries a nonnegative ticket count. The objective counts pairs
with adjacent labels, once per unordered pair. Two nonadjacent labels can
share their combined tickets at whichever endpoint has the higher weighted
adjacency to the remaining vertices: no term joining the two endpoints is
lost. Iterating this step leaves a clique, where Cauchy–Schwarz bounds the
sum of squares. The proof uses integer arithmetic after clearing the finite
rational denominators, and also covers zero tickets and repeated labels.
-/

namespace Thesis.Probability.MotzkinStraus

structure Graph (V : Type u) where
  edge : V → V → Bool
  symmetric : ∀ x y, edge x y = edge y x
  loopless : ∀ x, edge x x = false

variable {V : Type u} (graph : Graph V)

/-- A list records the vertex labels carrying tickets. The objective is
unchanged when this list is permuted, including when tickets are zero. -/
abbrev Tickets (V : Type u) := List (V × Nat)

namespace Graph

def toNeighbors (x : V) : Tickets V → Nat
  | [] => 0
  | y :: rest => (if graph.edge x y.1 then y.2 else 0) + toNeighbors x rest

def objective : Tickets V → Nat
  | [] => 0
  | x :: rest => x.2 * graph.toNeighbors x.1 rest + objective rest

-- Only symmetry is needed to move a pair past each other in the list.
private theorem toNeighbors_perm (x : V) {left right : Tickets V}
    (perm : left.Perm right) : graph.toNeighbors x left = graph.toNeighbors x right := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [toNeighbors, ih]
  | swap _ _ _ => simp only [toNeighbors]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem objective_perm {left right : Tickets V} (perm : left.Perm right) :
    graph.objective left = graph.objective right := by
  induction perm with
  | nil => rfl
  | cons x perm ih => simp only [objective, graph.toNeighbors_perm x.1 perm, ih]
  | swap x y rest =>
    simp only [objective, toNeighbors, Nat.mul_add]
    rw [graph.symmetric y.1 x.1]
    cases graph.edge x.1 y.1 with
    | false => simp only [Bool.false_eq_true, if_false, Nat.mul_zero, Nat.zero_add]; ac_rfl
    | true => simp only [if_true]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def total (xs : Tickets V) : Nat := (xs.map Prod.snd).sum

def squares (xs : Tickets V) : Nat := (xs.map (fun x => x.2 * x.2)).sum

private theorem total_cons (x : V × Nat) (xs : Tickets V) :
    total (x :: xs) = x.2 + total xs := rfl

private theorem total_perm {left right : Tickets V} (perm : left.Perm right) :
    total left = total right := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [total_cons, ih]
  | swap _ _ _ => simp only [total_cons]; ac_rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Unlike a maximal clique, a largest clique supplies an upper bound on
*all* clique lengths. This predicate will also be applied to local graphs. -/
def Clique (xs : List V) : Prop := xs.Pairwise (fun x y => graph.edge x y = true)

/-- A clique has no repeated labels because the graph has no loops. -/
theorem clique_nodup {xs : List V} (clique : graph.Clique xs) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    have parts := List.pairwise_cons.mp clique
    refine List.nodup_cons.mpr ⟨fun listed => ?_, ih parts.2⟩
    have edge := parts.1 x listed
    rw [graph.loopless] at edge
    cases edge

/-- The order chosen for the finite enumeration does not change a clique. -/
theorem clique_perm {left right : List V} (perm : left.Perm right)
    (clique : graph.Clique left) : graph.Clique right := by
  induction perm with
  | nil => exact clique
  | cons x perm ih =>
    have parts := List.pairwise_cons.mp clique
    exact List.pairwise_cons.mpr ⟨fun y listed => parts.1 _ (perm.mem_iff.mpr listed), ih parts.2⟩
  | swap x y rest =>
    have parts := List.pairwise_cons.mp clique
    have tail := List.pairwise_cons.mp parts.2
    apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_cons.mpr ⟨fun z listed => parts.1 z (.tail _ listed), tail.2⟩⟩
    intro z listed
    rcases List.mem_cons.mp listed with rfl | inTail
    · rw [graph.symmetric]; exact parts.1 _ (.head _)
    · exact tail.1 z inTail
  | trans _ _ first second => exact second (first clique)

structure LargestClique where
  vertices : List V
  clique : graph.Clique vertices
  bounds : ∀ ys, graph.Clique ys → ys.length ≤ vertices.length

private def vertexSubsets : List V → List (List V)
  | [] => [[]]
  | x :: rest => vertexSubsets rest ++ (vertexSubsets rest).map (x :: ·)

private theorem filter_in_subsets (p : V → Bool) (xs : List V) :
    xs.filter p ∈ vertexSubsets xs := by
  induction xs with
  | nil => exact .head _
  | cons x rest ih =>
    cases includeVertex : p x with
    | false =>
      simpa only [vertexSubsets, List.filter_cons, includeVertex, Bool.false_eq_true, if_false] using
        List.mem_append_left ((vertexSubsets rest).map (x :: ·)) ih
    | true =>
      simpa only [vertexSubsets, List.filter_cons, includeVertex, if_true] using
        List.mem_append_right (vertexSubsets rest) (List.mem_map_of_mem (f := (x :: ·)) ih)

private def checkClique : (xs : List V) → Decidable (graph.Clique xs)
  | [] => isTrue .nil
  | x :: rest =>
    let rec checkNeighbors : (tail : List V) → Decidable (∀ y ∈ tail, graph.edge x y = true)
      | [] => isTrue (fun y mem => False.elim (List.not_mem_nil mem))
      | y :: tail =>
        if edge : graph.edge x y = true then
          match checkNeighbors tail with
          | isTrue good => isTrue (fun z mem => by
              rcases List.mem_cons.mp mem with rfl | listed
              · exact edge
              · exact good z listed)
          | isFalse bad => isFalse (fun good => bad (fun z mem => good z (.tail _ mem)))
        else isFalse (fun good => edge (good y (.head _)))
    match checkNeighbors rest, checkClique rest with
    | isTrue edges, isTrue clique => isTrue (List.pairwise_cons.mpr ⟨edges, clique⟩)
    | isFalse nonedge, _ => isFalse (fun clique => nonedge (List.pairwise_cons.mp clique).1)
    | _, isFalse notClique => isFalse (fun clique => notClique (List.pairwise_cons.mp clique).2)

private def search (subsets : List (List V)) :
    { result : List V // graph.Clique result ∧
      ∀ xs ∈ subsets, graph.Clique xs → xs.length ≤ result.length } :=
  match subsets with
  | [] => ⟨[], .nil, fun xs mem => False.elim (List.not_mem_nil mem)⟩
  | head :: tail =>
    let best := search tail
    match graph.checkClique head with
    | isTrue clique =>
      if keepHead : best.val.length ≤ head.length then
        ⟨head, clique, fun xs mem good => by
          rcases List.mem_cons.mp mem with rfl | listed
          · exact Nat.le_refl _
          · exact Nat.le_trans (best.property.2 xs listed good) keepHead⟩
      else
        ⟨best.val, best.property.1, fun xs mem good => by
          rcases List.mem_cons.mp mem with rfl | listed
          · exact Nat.le_of_lt (Nat.lt_of_not_ge keepHead)
          · exact best.property.2 xs listed good⟩
    | isFalse notClique =>
      ⟨best.val, best.property.1, fun xs mem good => by
        rcases List.mem_cons.mp mem with rfl | listed
        · exact False.elim (notClique good)
        · exact best.property.2 xs listed good⟩

/-- Exhaustively check positional subsets of a supplied complete finite
vertex list. Positive-size graphs admit a nonempty selected clique even if
all their edges are absent. This search is used for attaining weights and
makes no complexity claim about computing the clique number. -/
def largestClique [DecidableEq V] (vertexList : List V) (distinct : vertexList.Nodup)
    (complete : ∀ x, x ∈ vertexList) : graph.LargestClique := by
  let best := graph.search (vertexSubsets vertexList)
  refine ⟨best.val, best.property.1, fun xs clique => ?_⟩
  let predicate := fun y => decide (y ∈ xs)
  let sorted := vertexList.filter predicate
  have permutation : xs.Perm sorted :=
    ConstructivePermutation.perm_of_nodup_mem_iff _ _ (graph.clique_nodup clique) (distinct.filter _)
      (fun x => by simp only [sorted, predicate, List.mem_filter, decide_eq_true_eq,
        complete x, true_and])
  have longest := best.property.2 sorted (filter_in_subsets predicate vertexList)
    (graph.clique_perm permutation clique)
  exact permutation.length_eq ▸ longest

private theorem pairwise_or_badPair (xs : Tickets V) :
    (xs.map Prod.fst).Pairwise (fun x y => graph.edge x y = true) ∨
    ∃ x y tail, xs.Perm (x :: y :: tail) ∧ graph.edge x.1 y.1 = false := by
  induction xs with
  | nil => exact Or.inl .nil
  | cons x rest ih =>
    rcases ih with clique | ⟨y, z, tail, perm, missing⟩
    · have find : (∀ y ∈ rest, graph.edge x.1 y.1 = true) ∨
          ∃ y ∈ rest, graph.edge x.1 y.1 = false := by
        clear clique
        induction rest with
        | nil => exact Or.inl (by simp)
        | cons y ys ih =>
          cases edge : graph.edge x.1 y.1 with
          | false => exact Or.inr ⟨y, .head _, edge⟩
          | true =>
            rcases ih with good | ⟨z, mem, bad⟩
            · refine Or.inl (fun a mem => ?_)
              rcases List.mem_cons.mp mem with rfl | mem
              · exact edge
              · exact good a mem
            · exact Or.inr ⟨z, .tail _ mem, bad⟩
      rcases find with good | ⟨y, mem, bad⟩
      · apply Or.inl
        refine List.pairwise_cons.mpr ⟨?_, clique⟩
        intro v mem
        obtain ⟨item, listed, same⟩ := List.mem_map.mp mem
        exact same ▸ good item listed
      · obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
        exact Or.inr ⟨x, y, before ++ after, (List.perm_middle).cons x, bad⟩
    · exact Or.inr ⟨y, z, x :: tail,
        ((perm.cons x).trans ((List.Perm.swap y x _).trans
          ((List.Perm.swap z x _).cons y))), missing⟩

private theorem objective_nonedge (x y : V × Nat) (rest : Tickets V)
    (missing : graph.edge x.1 y.1 = false) :
    graph.objective (x :: y :: rest) =
      x.2 * graph.toNeighbors x.1 rest + y.2 * graph.toNeighbors y.1 rest + graph.objective rest := by
  simp only [objective, toNeighbors, missing, Bool.false_eq_true, if_false, Nat.zero_add, Nat.add_assoc]

/-- Concentrate tickets on a clique without decreasing the edge objective.
The recursive step deletes one entry and keeps the total ticket count. The
proof needs decidability of the supplied edge tests alone. -/
theorem concentrate (xs : Tickets V) :
    ∃ ys : Tickets V, graph.Clique (ys.map Prod.fst) ∧
      total ys = total xs ∧ graph.objective xs ≤ graph.objective ys := by
  rcases graph.pairwise_or_badPair xs with clique | ⟨x, y, rest, perm, missing⟩
  · exact ⟨xs, clique, rfl, Nat.le_refl _⟩
  · have size := perm.length_eq
    have objectiveEq := graph.objective_perm perm
    have totalEq := total_perm perm
    rw [graph.objective_nonedge x y rest missing] at objectiveEq
    by_cases keepY : graph.toNeighbors x.1 rest ≤ graph.toNeighbors y.1 rest
    · let next := (y.1, x.2 + y.2) :: rest
      have decrease : next.length < xs.length := by simp [next] at *; omega
      have nextTotal : total next = total xs := by
        rw [totalEq, total_cons, total_cons, total_cons]
        exact Nat.add_assoc _ _ _
      have nextValue : graph.objective xs ≤ graph.objective next := by
        rw [objectiveEq]
        simp only [next, objective, Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left x.2 keepY) _) _
      obtain ⟨ys, clique, weight, larger⟩ := concentrate next
      exact ⟨ys, clique, weight.trans nextTotal, Nat.le_trans nextValue larger⟩
    · let next := (x.1, x.2 + y.2) :: rest
      have decrease : next.length < xs.length := by simp [next] at *; omega
      have nextTotal : total next = total xs := by
        rw [totalEq, total_cons, total_cons, total_cons]
        exact Nat.add_assoc _ _ _
      have nextValue : graph.objective xs ≤ graph.objective next := by
        rw [objectiveEq]
        simp only [next, objective, Nat.add_mul]
        exact Nat.add_le_add_right
          (Nat.add_le_add_left (Nat.mul_le_mul_left y.2 (Nat.le_of_lt (Nat.lt_of_not_ge keepY))) _) _
      obtain ⟨ys, clique, weight, larger⟩ := concentrate next
      exact ⟨ys, clique, weight.trans nextTotal, Nat.le_trans nextValue larger⟩
termination_by xs.length

private theorem allNeighbor (x : V) (xs : Tickets V)
    (edges : ∀ y ∈ xs, graph.edge x y.1 = true) : graph.toNeighbors x xs = total xs := by
  induction xs with
  | nil => rfl
  | cons y rest ih =>
    simp only [toNeighbors, total_cons, edges y (.head _), if_true,
      ih (fun z mem => edges z (.tail _ mem))]

private theorem clique_square (xs : Tickets V) (clique : graph.Clique (xs.map Prod.fst)) :
    2 * graph.objective xs + squares xs = total xs * total xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have parts := List.pairwise_cons.mp clique
    have neighbors := graph.allNeighbor x.1 rest (fun y mem => parts.1 _ (List.mem_map_of_mem mem))
    have tail := ih parts.2
    simp only [objective, neighbors, squares, List.map_cons, List.sum_cons, total_cons,
      Nat.add_mul, Nat.mul_add, Nat.two_mul, Nat.mul_comm (total rest) x.2] at *
    omega

private theorem square_total_le (xs : Tickets V) :
    total xs * total xs ≤ xs.length * squares xs := by
  let unitWeights := xs.map (fun x => (x.2, 1))
  have rows : Combinatorics.weightedSum unitWeights = total xs ∧
      Combinatorics.weightTotal unitWeights = xs.length ∧
      Combinatorics.weightedSqSum unitWeights = squares xs := by
    induction xs with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons x xs ih =>
      simp only [unitWeights, List.map_cons, Combinatorics.weightedSum,
        Combinatorics.weightTotal, Combinatorics.weightedSqSum, Nat.one_mul,
        total_cons, List.length_cons, squares, List.sum_cons] at *
      rw [ih.1, ih.2.1, ih.2.2]
      exact ⟨rfl, Nat.add_comm _ _, rfl⟩
  simpa only [rows.1, rows.2.1, rows.2.2] using Combinatorics.cauchy_schwarz_weights unitWeights

/-- The Motzkin–Straus inequality without division. `cliqueBound` can be
supplied by finite search or by an explicit certificate. The left side
compares the sum of adjacent ticket products to the square of the total
number of tickets, so the very same statement works at any denominator. -/
theorem ticket_bound (xs : Tickets V) (k : Nat) (positive : 0 < k)
    (cliqueBound : ∀ ys, graph.Clique ys → ys.length ≤ k) :
    2 * k * graph.objective xs ≤ (k - 1) * (total xs * total xs) := by
  obtain ⟨ys, clique, weight, larger⟩ := graph.concentrate xs
  have square := graph.clique_square ys clique
  have size := cliqueBound (ys.map Prod.fst) clique
  rw [List.length_map] at size
  have cauchy := Nat.le_trans (square_total_le ys) (Nat.mul_le_mul_right (squares ys) size)
  have scaled : k * (2 * graph.objective ys + squares ys) = k * (total ys * total ys) :=
    congrArg (k * ·) square
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 2] at scaled
  have ksplit : k = (k - 1) + 1 := by omega
  have rhs : k * (total ys * total ys) =
      (k - 1) * (total ys * total ys) + total ys * total ys := by
    calc
      _ = ((k - 1) + 1) * (total ys * total ys) := congrArg (· * (total ys * total ys)) ksplit
      _ = _ := by simp only [Nat.add_mul, Nat.one_mul]
  rw [rhs] at scaled
  have bound : 2 * k * graph.objective ys ≤ (k - 1) * (total ys * total ys) := by omega
  rw [weight] at bound
  exact Nat.le_trans (Nat.mul_le_mul_left _ larger) bound

/-- Finite rational weights may include zero entries and unreduced fractions. -/
abbrev Weights (V : Type u) := List (V × QProb)

def rationalTotal (xs : Weights V) : QProb := QProb.listSum (xs.map Prod.snd)

def rationalNeighbors (x : V) : Weights V → QProb
  | [] => QProb.zero
  | y :: rest => QProb.add (if graph.edge x y.1 then y.2 else QProb.zero)
      (rationalNeighbors x rest)

def rationalObjective : Weights V → QProb
  | [] => QProb.zero
  | x :: rest => QProb.add (QProb.mul x.2 (graph.rationalNeighbors x.1 rest))
      (rationalObjective rest)

private def denominator : Weights V → Nat
  | [] => 1
  | item :: rest => item.2.den * denominator rest

private theorem denominator_pos (xs : Weights V) : 0 < denominator xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons item rest ih => exact Nat.mul_pos item.2.den_pos ih

private theorem divides_denominator (xs : Weights V) (x : V × QProb) (mem : x ∈ xs) :
    x.2.den ∣ denominator xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons item rest ih =>
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih inTail) (Nat.dvd_mul_left _ _)

private def fraction (a d : Nat) (positive : 0 < d) : QProb := ⟨a, d, positive⟩

private theorem zero_fraction (d : Nat) (positive : 0 < d) :
    QProb.Equiv QProb.zero (fraction 0 d positive) := by
  simp only [QProb.Equiv, QProb.zero, fraction, Nat.zero_mul]

private theorem total_fraction (d : Nat) (positive : 0 < d) (weights : V × QProb → Nat)
    (xs : Weights V) (sound : ∀ x ∈ xs, QProb.Equiv x.2 (fraction (weights x) d positive)) :
    QProb.Equiv (rationalTotal xs)
      (fraction (total (xs.map (fun x => (x.1, weights x)))) d positive) := by
  induction xs with
  | nil => exact zero_fraction d positive
  | cons x rest ih =>
    exact QProb.equiv_trans
      (QProb.add_congr (sound x (.head _)) (ih (fun y mem => sound y (.tail _ mem))))
      (QProb.add_mk_same_den d positive _ _)

private theorem neighbors_fraction (x : V) (d : Nat) (positive : 0 < d)
    (weights : V × QProb → Nat) (xs : Weights V)
    (sound : ∀ y ∈ xs, QProb.Equiv y.2 (fraction (weights y) d positive)) :
    QProb.Equiv (graph.rationalNeighbors x xs)
      (fraction (graph.toNeighbors x (xs.map (fun y => (y.1, weights y)))) d positive) := by
  induction xs with
  | nil => exact zero_fraction d positive
  | cons y rest ih =>
    have term : QProb.Equiv (if graph.edge x y.1 then y.2 else QProb.zero)
        (fraction (if graph.edge x y.1 then weights y else 0) d positive) := by
      cases graph.edge x y.1
      · exact zero_fraction d positive
      · exact sound y (.head _)
    exact QProb.equiv_trans
      (QProb.add_congr term (ih (fun z mem => sound z (.tail _ mem))))
      (QProb.add_mk_same_den d positive _ _)

private theorem objective_fraction (d : Nat) (positive : 0 < d)
    (weights : V × QProb → Nat) (xs : Weights V)
    (sound : ∀ x ∈ xs, QProb.Equiv x.2 (fraction (weights x) d positive)) :
    QProb.Equiv (graph.rationalObjective xs)
      (fraction (graph.objective (xs.map (fun x => (x.1, weights x)))) (d * d)
        (Nat.mul_pos positive positive)) := by
  induction xs with
  | nil => exact zero_fraction _ _
  | cons x rest ih =>
    have tail (y) (mem : y ∈ rest) := sound y (.tail _ mem)
    exact QProb.equiv_trans
      (QProb.add_congr
        (QProb.mul_congr (sound x (.head _)) (graph.neighbors_fraction x.1 d positive weights rest tail))
        (ih tail))
      (QProb.add_mk_same_den (d * d) (Nat.mul_pos positive positive) _ _)

/-- Homogeneous Motzkin–Straus bound for a list of nonnegative rational
weights. Multiplying the normalized bound by total mass squared
avoids dividing by zero, and lets the objective act directly on odds. -/
theorem rational_homogeneous_bound (xs : Weights V)
    (k : Nat) (positive : 0 < k) (cliqueBound : ∀ ys, graph.Clique ys → ys.length ≤ k) :
    QProb.LE (graph.rationalObjective xs) (QProb.mul ⟨k - 1, 2 * k, Nat.mul_pos Nat.zero_lt_two positive⟩
      (QProb.mul (rationalTotal xs) (rationalTotal xs))) := by
  let d := denominator xs
  have dpos := denominator_pos xs
  let counts := fun x : V × QProb => x.2.num * (d / x.2.den)
  let cleared := xs.map (fun x => (x.1, counts x))
  have exactCount (x) (mem : x ∈ xs) : QProb.Equiv x.2 (fraction (counts x) d dpos) := by
    change x.2.num * d = x.2.num * (d / x.2.den) * x.2.den
    rw [Nat.mul_assoc, Nat.div_mul_cancel (divides_denominator xs x mem)]
  have sameTotal := QProb.equiv_symm (total_fraction d dpos counts xs exactCount)
  have bound := Nat.mul_le_mul_right (d*d) (graph.ticket_bound cleared k positive cliqueBound)
  refine QProb.le_congr (QProb.equiv_symm (graph.objective_fraction d dpos counts xs exactCount))
    (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_congr sameTotal sameTotal)) ?_
  simpa only [QProb.LE, QProb.mul, fraction, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bound

/-- For nonnegative rational masses summing to one, the largest clique
bounds the edge objective by `(k - 1) / (2 * k)`. No limit or bound on
rational denominators is used. -/
theorem rational_bound (xs : Weights V) (normalized : QProb.Equiv (rationalTotal xs) QProb.one)
    (k : Nat) (positive : 0 < k) (cliqueBound : ∀ ys, graph.Clique ys → ys.length ≤ k) :
    QProb.LE (graph.rationalObjective xs) ⟨k - 1, 2 * k, Nat.mul_pos Nat.zero_lt_two positive⟩ := by
  let value : QProb := ⟨k - 1, 2 * k, Nat.mul_pos Nat.zero_lt_two positive⟩
  have simpler := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl value)
    (QProb.equiv_trans (QProb.mul_congr normalized normalized) (QProb.mul_one QProb.one))) (QProb.mul_one _)
  exact QProb.le_congr (QProb.equiv_refl _) simpler (graph.rational_homogeneous_bound xs k positive cliqueBound)

/-- Assign one equal rational mass to each member of a nonempty clique;
vertices outside this list receive mass zero. -/
def uniform (clique : List V) (positive : 0 < clique.length) : Weights V :=
  clique.map (fun x => (x, fraction 1 clique.length positive))

/-- The uniform rational witness on a largest clique attains the bound.
The equalities hold even on a one-vertex clique (no adjacent pairs). -/
theorem uniform_attains (xs : List V) (positive : 0 < xs.length) (clique : graph.Clique xs) :
    QProb.Equiv (rationalTotal (uniform xs positive)) QProb.one ∧
    QProb.Equiv (graph.rationalObjective (uniform xs positive))
      ⟨xs.length - 1, 2 * xs.length, Nat.mul_pos Nat.zero_lt_two positive⟩ := by
  let den := xs.length
  let rational := uniform xs positive
  let units := xs.map (fun x => (x, 1))
  have common (x) (mem : x ∈ rational) : QProb.Equiv x.2 (fraction 1 den positive) := by
    obtain ⟨label, _, rfl⟩ := List.mem_map.mp mem
    exact QProb.equiv_refl _
  have readout : rational.map (fun x => (x.1, 1)) = units := by
    simp only [rational, uniform, units, List.map_map]; rfl
  have unitWeights (vs : List V) : total (vs.map (fun x => (x, 1))) = vs.length ∧
      squares (vs.map (fun x => (x, 1))) = vs.length := by
    induction vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons x rest ih =>
      constructor
      · simp only [List.map_cons, total_cons, List.length_cons, ih.1, Nat.add_comm]
      · change 1 + squares (rest.map (fun x => (x, 1))) = rest.length + 1
        rw [ih.2, Nat.add_comm]
  have weight : total units = den ∧ squares units = den := unitWeights xs
  have onClique : graph.Clique (units.map Prod.fst) := by
    change graph.Clique ((xs.map (fun x => (x, 1))).map Prod.fst)
    rw [List.map_map]
    change graph.Clique (xs.map id)
    rwa [List.map_id_fun]
  have equation := graph.clique_square units onClique
  rw [weight.1, weight.2] at equation
  have twice : 2 * graph.objective units = den * (den - 1) := by
    have split : den * den = den * (den - 1) + den := by
      have equals : den = (den - 1) + 1 := by
        change 0 < den at positive
        omega
      calc
        _ = den * ((den - 1) + 1) := congrArg (den * ·) equals
        _ = _ := by simp only [Nat.mul_add, Nat.mul_one]
    omega
  constructor
  · have eq := total_fraction den positive (fun _ => 1) rational common
    rw [readout, weight.1] at eq
    exact QProb.equiv_trans eq (by simp only [QProb.Equiv, QProb.one, fraction, Nat.mul_one, Nat.one_mul])
  · have eq := graph.objective_fraction den positive (fun _ => 1) rational common
    rw [readout] at eq
    refine QProb.equiv_trans eq ?_
    change graph.objective units * (2 * den) = (den - 1) * (den * den)
    calc
      _ = (2 * graph.objective units) * den := by ac_rfl
      _ = den * (den - 1) * den := by rw [twice]
      _ = _ := by ac_rfl

/-- The selected clique is nonempty whenever the supplied alphabet has a
vertex. An edgeless nonempty graph therefore gives the sharp value zero. -/
theorem LargestClique.positive {graph : Graph V} (largest : graph.LargestClique) (vertex : V) :
    0 < largest.vertices.length := by
  have single : graph.Clique [vertex] := .cons (fun _ listed => False.elim (List.not_mem_nil listed)) .nil
  exact largest.bounds [vertex] single

/-- The finite rational formulation of Motzkin–Straus. Its maximizing law is
computed from the supplied largest clique. No closure of the rational
simplex is required because the attaining weights are rational. -/
theorem LargestClique.rational_optimal {graph : Graph V} (largest : graph.LargestClique)
    (vertex : V) :
    let k := largest.vertices.length
    let value : QProb := ⟨k - 1, 2 * k, Nat.mul_pos Nat.zero_lt_two (largest.positive vertex)⟩
    ∃ weights, QProb.Equiv (rationalTotal weights) QProb.one ∧
      QProb.Equiv (graph.rationalObjective weights) value ∧
      ∀ xs, QProb.Equiv (rationalTotal xs) QProb.one → QProb.LE (graph.rationalObjective xs) value := by
  have attained := graph.uniform_attains largest.vertices (largest.positive vertex) largest.clique
  exact ⟨_, attained.1, attained.2, fun xs normalized => graph.rational_bound xs normalized _
    (largest.positive vertex) largest.bounds⟩

/-- Uniformly scale a list of nonnegative rational vertex weights. -/
def scaleWeights (scale : QProb) (xs : Weights V) : Weights V :=
  xs.map (fun pair => (pair.1, QProb.mul scale pair.2))

private theorem rationalNeighbors_scale (x : V) (scale : QProb) (xs : Weights V) :
    QProb.Equiv (graph.rationalNeighbors x (scaleWeights scale xs))
      (QProb.mul scale (graph.rationalNeighbors x xs)) := by
  induction xs with
  | nil =>
    simp [scaleWeights, rationalNeighbors,QProb.Equiv,QProb.zero,QProb.mul]
  | cons a rest ih =>
    change QProb.Equiv (QProb.add (if graph.edge x a.1 then QProb.mul scale a.2 else QProb.zero)
      (graph.rationalNeighbors x (scaleWeights scale rest)))
      (QProb.mul scale (QProb.add (if graph.edge x a.1 then a.2 else QProb.zero)
        (graph.rationalNeighbors x rest)))
    refine QProb.equiv_trans (QProb.add_congr ?_ ih) (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))
    cases graph.edge x a.1
    · simp [QProb.Equiv,QProb.zero,QProb.mul]
    · exact QProb.equiv_refl _

/-- Scaling all weights by `t` scales the edge objective by `t²`.
This identity includes zero odds and zero-mass vertices. -/
theorem rationalObjective_scale (scale : QProb) (xs : Weights V) :
    QProb.Equiv (graph.rationalObjective (scaleWeights scale xs))
      (QProb.mul (QProb.mul scale scale) (graph.rationalObjective xs)) := by
  induction xs with
  | nil => simp [scaleWeights,rationalObjective,QProb.Equiv,QProb.zero,QProb.mul]
  | cons x rest ih =>
    change QProb.Equiv
      (QProb.add (QProb.mul (QProb.mul scale x.2) (graph.rationalNeighbors x.1 (scaleWeights scale rest)))
        (graph.rationalObjective (scaleWeights scale rest)))
      (QProb.mul (QProb.mul scale scale)
        (QProb.add (QProb.mul x.2 (graph.rationalNeighbors x.1 rest)) (graph.rationalObjective rest)))
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _)
      (graph.rationalNeighbors_scale x.1 scale rest)) ?_) ih) (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))
    simp only [QProb.Equiv,QProb.mul]
    ac_rfl


end Graph

end Thesis.Probability.MotzkinStraus
