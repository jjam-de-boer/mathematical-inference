import Thesis.Causality.CliqueRootGraph
import Thesis.Causality.ParitySourceFactorization

namespace Thesis.Causality

open ParitySourceFactorization (xorOn xorOn_congr xorOn_swap and_xorOn xorOn_eq_at_single)

/-!
# Parity cuts on a supplied clique forest

A cut for the link between a clique and one of its vertices marks the
vertex side of the link. At the boundary it contains just that vertex
of the clique. Every other clique lies entirely on one side. These
finite cut properties suffice for recovery, so clients can supply cuts
without first installing a graph traversal algorithm.

All original root masks are assigned a containing clique. The owner
map also admits empty masks, which can use any clique or an empty slot.
-/

variable {S : ObservedSignature}

/-- A checked incidence and cut presentation. The clique cover preserves
the exact bidirected graph, including when a response is deterministic. -/
structure CliqueForest (graph : ObservedGraph S) where
  count : Nat
  incident : Fin count → NodeSet S
  valid : ∀ clique, graph.IsClique (incident clique)
  owner : Fin graph.cliqueRootCount → Fin count
  covers : ∀ root vertex, graph.cliqueRootMask root vertex = true → incident (owner root) vertex = true
  side : Fin count → Fin S.count → NodeSet S
  ownSide : ∀ clique pivot, incident clique pivot = true → ∀ vertex,
    incident clique vertex = true → side clique pivot vertex = decide (vertex = pivot)
  otherSide : ∀ clique pivot, incident clique pivot = true → ∀ other, other ≠ clique →
    ∃ onSide : Bool, ∀ vertex, incident other vertex = true → side clique pivot vertex = onSide

namespace CliqueForest

variable {graph : ObservedGraph S} (forest : CliqueForest graph)

/-- Two different source blocks can have at most one common child. -/
theorem singleOverlap : ParitySourceFactorization.SingleOverlap forest.incident := by
  intro first second pivot vertex different fp fv sp sv
  obtain ⟨onSide, same⟩ := forest.otherSide first pivot fp second (Ne.symm different)
  have cutPivot := (forest.ownSide first pivot fp pivot fp).symm.trans (same pivot sp)
  have cutVertex := (forest.ownSide first pivot fp vertex fv).symm.trans (same vertex sv)
  have equal := cutVertex.trans cutPivot.symm
  exact (of_decide_eq_true (equal.trans (by simp))).symm

/-- Subtract the baseline over bits, then sum the changes on each cut's
vertex side. Coordinates outside a clique always recover as false. -/
def recover (offset sample : NodeSet S) (clique : Fin forest.count) (pivot : Fin S.count) : Bool :=
  forest.incident clique pivot && xorOn (List.finRange S.count)
    (fun vertex => forest.side clique pivot vertex && Bool.xor (offset vertex) (sample vertex))

/-- The responses used by a clique source are supported within that
clique and have even parity. -/
def EvenResponse (clique : Fin forest.count) (response : NodeSet S) : Prop :=
  (∀ vertex, forest.incident clique vertex = false → response vertex = false) ∧
    xorOn (List.finRange S.count) response = false

/-- Add all incident clique responses to the baseline. This is the
mechanism used in the fitted native model. -/
def combine (offset : NodeSet S) (response : Fin forest.count → NodeSet S) (vertex : Fin S.count) : Bool :=
  Bool.xor (offset vertex) (xorOn (List.finRange forest.count)
    (fun clique => forest.incident clique vertex && response clique vertex))

private theorem cut_eq_own (clique : Fin forest.count) (pivot : Fin S.count)
    (incident : forest.incident clique pivot = true) (response : NodeSet S)
    (even : forest.EvenResponse clique response) :
    xorOn (List.finRange S.count) (fun vertex => forest.side clique pivot vertex && response vertex) =
      response pivot := by
  have own := forest.ownSide clique pivot incident pivot incident
  apply (xorOn_eq_at_single _ pivot (fun vertex different => ?_)).trans
  · rw [own]
    simp
  · cases reads : forest.incident clique vertex with
    | false => rw [even.1 vertex reads, Bool.and_false]
    | true => rw [forest.ownSide clique pivot incident vertex reads, decide_eq_false different, Bool.false_and]

private theorem cut_eq_other (clique : Fin forest.count) (pivot : Fin S.count)
    (incident : forest.incident clique pivot = true) (other : Fin forest.count) (different : other ≠ clique)
    (response : NodeSet S) (even : forest.EvenResponse other response) :
    xorOn (List.finRange S.count) (fun vertex => forest.side clique pivot vertex && response vertex) = false := by
  obtain ⟨onSide, uniform⟩ := forest.otherSide clique pivot incident other different
  calc
    _ = xorOn (List.finRange S.count) (fun vertex => onSide && response vertex) := by
      apply xorOn_congr
      intro vertex _
      cases reads : forest.incident other vertex with
      | false => rw [even.1 vertex reads, Bool.and_false, Bool.and_false]
      | true => rw [uniform vertex reads]
    _ = false := by rw [← and_xorOn, even.2, Bool.and_false]

private theorem masked_eq {clique : Fin forest.count} {response : NodeSet S}
    (even : forest.EvenResponse clique response) (vertex : Fin S.count) :
    (forest.incident clique vertex && response vertex) = response vertex := by
  cases reads : forest.incident clique vertex with
  | false => rw [Bool.false_and, even.1 vertex reads]
  | true => rfl

/-- A cut recovers exactly the response of its own clique. The other
cliques contribute zero across the cut, even at shared vertices. -/
theorem recover_combine (offset : NodeSet S) (response : Fin forest.count → NodeSet S)
    (even : ∀ clique, forest.EvenResponse clique (response clique)) :
    forest.recover offset (forest.combine offset response) = response := by
  funext clique pivot
  unfold recover
  cases incident : forest.incident clique pivot with
  | false => rw [Bool.false_and, (even clique).1 pivot incident]
  | true =>
    rw [Bool.true_and]
    calc
      _ = xorOn (List.finRange S.count)
          (fun vertex => xorOn (List.finRange forest.count)
            (fun other => forest.side clique pivot vertex && response other vertex)) := by
        apply xorOn_congr
        intro vertex _
        simp only [combine, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
        rw [and_xorOn]
        apply xorOn_congr
        intro other _
        rw [forest.masked_eq (even other) vertex]
      _ = xorOn (List.finRange forest.count) (fun other => xorOn (List.finRange S.count)
          (fun vertex => forest.side clique pivot vertex && response other vertex)) := xorOn_swap _ _ _
      _ = response clique pivot := by
        rw [xorOn_eq_at_single _ clique (fun other different =>
          forest.cut_eq_other clique pivot incident other different _ (even other))]
        exact forest.cut_eq_own clique pivot incident _ (even clique)

/-- The recovered responses replay any assignment arising from even
clique responses. Existence can therefore be tested without guessing
response vectors or inferring the component parities separately. -/
theorem combine_recover_iff (offset sample : NodeSet S) :
    (forest.combine offset (forest.recover offset sample) = sample ∧
      ∀ clique, forest.EvenResponse clique (forest.recover offset sample clique)) ↔
      ∃ response : Fin forest.count → NodeSet S,
        forest.combine offset response = sample ∧ ∀ clique, forest.EvenResponse clique (response clique) := by
  constructor
  · intro checked
    exact ⟨_, checked⟩
  · rintro ⟨response, rfl, even⟩
    rw [forest.recover_combine offset response even]
    exact ⟨rfl, even⟩

/-- Check reassembly and every recovered clique parity. The recovery
already masks off coordinates outside their own cliques. -/
def replayCheck (offset sample : NodeSet S) : Bool :=
  let response := forest.recover offset sample
  (finAll S.count fun vertex => decide (forest.combine offset response vertex = sample vertex)) &&
    finAll forest.count (fun clique => !(xorOn (List.finRange S.count) (response clique)))

theorem replayCheck_eq_true_iff (offset sample : NodeSet S) :
    forest.replayCheck offset sample = true ↔
      forest.combine offset (forest.recover offset sample) = sample ∧
        ∀ clique, forest.EvenResponse clique (forest.recover offset sample clique) := by
  unfold replayCheck
  rw [Bool.and_eq_true_iff, finAll_eq_true_iff, finAll_eq_true_iff]
  constructor
  · intro ⟨reassembled, parity⟩
    refine ⟨funext (fun vertex => of_decide_eq_true (reassembled vertex)), fun clique => ⟨?_, ?_⟩⟩
    · intro vertex absent
      simp only [recover, absent, Bool.false_and]
    · simpa only [Bool.not_eq_true'] using parity clique
  · intro ⟨reassembled, parity⟩
    refine ⟨fun vertex => decide_eq_true (congrFun reassembled vertex), fun clique => ?_⟩
    simpa only [Bool.not_eq_true'] using (parity clique).2

end CliqueForest
end Thesis.Causality
