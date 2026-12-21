import Thesis.Causality.ArticulationParity
import Thesis.Causality.ComponentConnectivity

namespace Thesis.Causality

/-!
# Finding proper articulation splits

A proper split has a neighbor of the pivot in each private side.
Deleting the pivot separates those neighbors. Conversely, reachability
from one neighbor after deletion supplies the side function for a split.
Requiring incident edges on both sides makes recursive use possible even
when the original graph already has disconnected components.
-/

variable {S : ObservedSignature}

/-- A split with a pivot edge on each side. The two edges certify that
neither regional graph retains all the original edges. -/
structure ProperArticulation (graph : ObservedGraph S) where
  split : ArticulationSplit graph
  left : Fin S.count
  right : Fin S.count
  leftEdge : graph.bidirected split.pivot left = true
  rightEdge : graph.bidirected split.pivot right = true
  leftSide : split.side left = true
  rightSide : split.side right = false

private def withoutPivot (pivot : Fin S.count) : NodeSet S :=
  fun vertex => decide (vertex ≠ pivot)

private theorem neighbor_ne_pivot {graph : ObservedGraph S} {pivot neighbor : Fin S.count}
    (edge : graph.bidirected pivot neighbor = true) : neighbor ≠ pivot := by
  intro same
  subst neighbor
  rw [graph.bidirected_irreflexive] at edge
  cases edge

variable {graph : ObservedGraph S}

private def articulationOfDisconnectedNeighbors (pivot left right : Fin S.count)
    (leftEdge : graph.bidirected pivot left = true)
    (rightEdge : graph.bidirected pivot right = true)
    (apart : graph.bidirectedReachableWithin (withoutPivot pivot) left right = false) :
    ProperArticulation graph := by
  have leftSelected : withoutPivot pivot left = true := decide_eq_true (neighbor_ne_pivot leftEdge)
  let side := graph.bidirectedReachableWithin (withoutPivot pivot) left
  refine ⟨⟨pivot, side, ?_⟩, left, right, leftEdge, rightEdge, ?_, apart⟩
  · intro first second firstPrivate secondPrivate edge
    have firstSelected : withoutPivot pivot first = true := decide_eq_true firstPrivate
    have secondSelected : withoutPivot pivot second = true := decide_eq_true secondPrivate
    have firstReach := bidirectedReachableWithin_eq_true_iff graph _ leftSelected firstSelected
    have secondReach := bidirectedReachableWithin_eq_true_iff graph _ leftSelected secondSelected
    exact Bool.eq_iff_iff.mpr ⟨fun h => secondReach.mpr (.tail (firstReach.mp h) secondSelected edge),
      fun h => firstReach.mpr (.tail (secondReach.mp h) firstSelected (graph.bidirected_symmetric edge))⟩
  · exact bidirectedReachableWithin_refl graph _ leftSelected

private theorem ProperArticulation.disconnectedNeighbors (proper : ProperArticulation graph) :
    graph.bidirectedReachableWithin (withoutPivot proper.split.pivot) proper.left proper.right = false := by
  apply Bool.eq_false_iff.mpr
  intro reached
  have leftSelected : withoutPivot proper.split.pivot proper.left = true :=
    decide_eq_true (neighbor_ne_pivot proper.leftEdge)
  have rightSelected : withoutPivot proper.split.pivot proper.right = true :=
    decide_eq_true (neighbor_ne_pivot proper.rightEdge)
  have stays {source target : Fin S.count}
      (walk : BidirectedConnectedWithin graph (withoutPivot proper.split.pivot) source target) :
      proper.split.side source = proper.split.side target := by
    induction walk with
    | refl => rfl
    | tail previous selected edge same =>
      exact same.trans (proper.split.separates _ _
        (of_decide_eq_true previous.mem_right) (of_decide_eq_true selected) edge)
  have same := stays
    ((bidirectedReachableWithin_eq_true_iff graph _ leftSelected rightSelected).mp reached)
  rw [proper.leftSide, proper.rightSide] at same
  cases same

namespace ObservedGraph

private def articulationCandidate (graph : ObservedGraph S)
    (pivot left right : Fin S.count) : Bool :=
  graph.bidirected pivot left && graph.bidirected pivot right &&
    !graph.bidirectedReachableWithin (withoutPivot pivot) left right

private def checkArticulation (graph : ObservedGraph S)
    (pivot left right : Fin S.count) : Option (ProperArticulation graph) :=
  if checked : graph.articulationCandidate pivot left right = true then
    let both := Bool.and_eq_true_iff.mp checked
    let edges := Bool.and_eq_true_iff.mp both.1
    some (articulationOfDisconnectedNeighbors pivot left right edges.1 edges.2
      (by simpa only [Bool.not_eq_true'] using both.2))
  else none

/-- Search finite pivot/neighbor triples and return the first proper split.
All three scans short-circuit and share the vertex enumeration. -/
def findArticulation (graph : ObservedGraph S) : Option (ProperArticulation graph) :=
  let vertices := List.finRange S.count
  vertices.findSome? fun pivot => vertices.findSome? fun left => vertices.findSome? fun right =>
    graph.checkArticulation pivot left right

theorem findArticulation_eq_none_iff (graph : ObservedGraph S) :
    graph.findArticulation = none ↔ ¬ Nonempty (ProperArticulation graph) := by
  constructor
  · intro absent ⟨proper⟩
    unfold findArticulation at absent
    have noPivot := List.findSome?_eq_none_iff.mp absent _ (List.mem_finRange proper.split.pivot)
    have noLeft := List.findSome?_eq_none_iff.mp noPivot _ (List.mem_finRange proper.left)
    have noRight := List.findSome?_eq_none_iff.mp noLeft _ (List.mem_finRange proper.right)
    have checked : graph.articulationCandidate proper.split.pivot proper.left proper.right = true := by
      simp only [articulationCandidate, proper.leftEdge, proper.rightEdge,
        proper.disconnectedNeighbors, Bool.not_false, Bool.and_self]
    rw [checkArticulation, dif_pos checked] at noRight
    cases noRight
  · intro absent
    cases found : graph.findArticulation with
    | none => rfl
    | some proper => exact False.elim (absent ⟨proper⟩)

private def orderedVertexPairs (S : ObservedSignature) : List (Fin S.count × Fin S.count) :=
  (List.finRange S.count).flatMap fun first =>
    (List.finRange S.count).map fun second => (first, second)

/-- Count oriented bidirected edges. Counting both orientations avoids
choosing representatives and suffices for the termination measure. -/
def bidirectedEdgeCount (graph : ObservedGraph S) : Nat :=
  (orderedVertexPairs S).countP fun pair => graph.bidirected pair.1 pair.2

end ObservedGraph

private theorem countP_lt_of_dropped {A : Type} (keep original : A → Bool)
    (subset : ∀ item, keep item = true → original item = true)
    (items : List A) {lost : A} (member : lost ∈ items)
    (removed : keep lost = false) (present : original lost = true) :
    items.countP keep < items.countP original := by
  induction items with
  | nil => cases member
  | cons head tail ih =>
    rcases List.mem_cons.mp member with same | later
    · subst head
      have tailBound := List.countP_mono_left (l := tail) (fun item _ yes => subset item yes)
      simp only [List.countP_cons, removed, present, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega
    · have tailStrict := ih later
      have headBound : (if keep head then 1 else 0 : Nat) ≤ (if original head then 1 else 0 : Nat) := by
        cases kept : keep head
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
        · simp only [subset head kept, ↓reduceIte, Nat.le_refl]
      simp only [List.countP_cons]
      omega

namespace ProperArticulation

/-- The excluded side supplies a specific lost pivot edge. All kept
edges are original edges, so the measure strictly decreases. -/
theorem region_edgeCount_lt (proper : ProperArticulation graph) (side : Bool) :
    (proper.split.region side).bidirectedEdgeCount < graph.bidirectedEdgeCount := by
  let lost := if side then proper.right else proper.left
  have edge : graph.bidirected proper.split.pivot lost = true := by
    cases side
    · exact proper.leftEdge
    · exact proper.rightEdge
  have diff := neighbor_ne_pivot edge
  have outside : proper.split.contains side lost = false := by
    cases side
    · have flag : proper.split.side lost = true := proper.leftSide
      simp only [ArticulationSplit.contains, diff, false_or, flag, Bool.true_eq_false, decide_false]
    · have flag : proper.split.side lost = false := proper.rightSide
      simp only [ArticulationSplit.contains, diff, false_or, flag, Bool.false_eq_true, decide_false]
  have drop : (proper.split.region side).bidirected proper.split.pivot lost = false := by
    apply Bool.eq_false_iff.mpr
    intro kept
    have inside := ((proper.split.region_edge side _ _).mp kept).2.2
    rw [outside] at inside
    cases inside
  have member : (proper.split.pivot, lost) ∈ ObservedGraph.orderedVertexPairs S :=
    List.mem_flatMap.mpr ⟨_, List.mem_finRange _, List.mem_map_of_mem (List.mem_finRange _)⟩
  exact countP_lt_of_dropped _ _ (fun pair yes => ((proper.split.region_edge side _ _).mp yes).1)
    _ member drop edge

end ProperArticulation

end Thesis.Causality
