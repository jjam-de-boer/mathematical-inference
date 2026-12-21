import Thesis.Causality.CliqueRootGraph
import Thesis.Causality.ParitySourceFactorization

namespace Thesis.Causality

open ParitySourceFactorization (xorOn xorOn_congr xorOn_xor xorOn_eq_at_single)

/-!
# Parity recovery at an observed articulation vertex

Each nonboundary vertex belongs to exactly one side. The two induced
graphs may have arbitrary clique overlaps internally. The shared bit
is recovered separately on each side as the parity of that side's
private changes relative to a fixed assignment.
-/

variable {S : ObservedSignature}

/-- A supplied separation of the bidirected graph with one shared vertex.
An empty private side is allowed. -/
structure ArticulationSplit (graph : ObservedGraph S) where
  pivot : Fin S.count
  side : Fin S.count → Bool
  separates : ∀ left right, left ≠ pivot → right ≠ pivot →
    graph.bidirected left right = true → side left = side right

namespace ArticulationSplit

variable {graph : ObservedGraph S} (split : ArticulationSplit graph)

def privateSide (side : Bool) (vertex : Fin S.count) : Bool :=
  decide (vertex ≠ split.pivot ∧ split.side vertex = side)

def contains (side : Bool) (vertex : Fin S.count) : Bool :=
  decide (vertex = split.pivot ∨ split.side vertex = side)

/-- Other vertices of the original signature remain as isolated slots.
The regional probability record fixes their normalized outputs to zero. -/
def region (side : Bool) : ObservedGraph S where
  bidirected := fun left right =>
    graph.bidirected left right && split.contains side left && split.contains side right
  bidirected_symmetric := by
    intro left right edge
    obtain ⟨both, rr⟩ := Bool.and_eq_true_iff.mp edge
    obtain ⟨edge, ll⟩ := Bool.and_eq_true_iff.mp both
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨graph.bidirected_symmetric edge, rr⟩, ll⟩
  bidirected_irreflexive := by
    intro node
    simp only [graph.bidirected_irreflexive, Bool.false_and]

theorem region_edge (side : Bool) (left right : Fin S.count) :
    (split.region side).bidirected left right = true ↔
      graph.bidirected left right = true ∧ split.contains side left = true ∧ split.contains side right = true := by
  simp only [region, Bool.and_eq_true_iff, and_assoc]

/-- Every original edge occurs in a side, since no edge crosses the
private parts. Edges incident to the boundary belong to the other
endpoint's side. -/
theorem exists_region_edge (left right : Fin S.count) (edge : graph.bidirected left right = true) :
    ∃ side, (split.region side).bidirected left right = true := by
  by_cases boundary : left = split.pivot
  · exact ⟨split.side right, (split.region_edge _ _ _).mpr
      ⟨edge, decide_eq_true (Or.inl boundary), decide_eq_true (Or.inr rfl)⟩⟩
  · have inRight : right = split.pivot ∨ split.side right = split.side left := by
      by_cases boundary' : right = split.pivot
      · exact Or.inl boundary'
      · exact Or.inr (split.separates left right boundary boundary' edge).symm
    exact ⟨split.side left, (split.region_edge _ _ _).mpr
      ⟨edge, decide_eq_true (Or.inr rfl), decide_eq_true inRight⟩⟩

def changes (offset sample : NodeSet S) (vertex : Fin S.count) : Bool :=
  Bool.xor (offset vertex) (sample vertex)

/-- Recover the response on one side, with the pivot determined by even
parity and every off-side coordinate set to zero. -/
def recover (side : Bool) (offset sample : NodeSet S) (vertex : Fin S.count) : Bool :=
  if vertex = split.pivot then
    xorOn (List.finRange S.count) (fun other => split.privateSide side other && changes offset sample other)
  else
    split.privateSide side vertex && changes offset sample vertex

theorem recover_self (side : Bool) (offset : NodeSet S) :
    split.recover side offset offset = fun _ => false := by
  funext vertex
  by_cases boundary : vertex = split.pivot
  · simp only [recover, if_pos boundary, changes, Bool.xor_self, Bool.and_false,
      ParitySourceFactorization.xorOn_false]
  · simp only [recover, if_neg boundary, changes, Bool.xor_self, Bool.and_false]

/-- Every recovered row has even parity. Its shared bit is exactly the
parity of its private contribution, including if that side is empty. -/
theorem recover_even (side : Bool) (offset sample : NodeSet S) :
    xorOn (List.finRange S.count) (split.recover side offset sample) = false := by
  let privateBits (vertex : Fin S.count) := split.privateSide side vertex && changes offset sample vertex
  let boundary (vertex : Fin S.count) :=
    decide (vertex = split.pivot) && xorOn (List.finRange S.count) privateBits
  have parts : split.recover side offset sample = fun vertex => Bool.xor (boundary vertex) (privateBits vertex) := by
    funext vertex
    by_cases atPivot : vertex = split.pivot
    · subst vertex
      simp [recover, boundary, privateBits, privateSide]
    · simp [recover, boundary, privateBits, atPivot]
  have atPivot : xorOn (List.finRange S.count) boundary = xorOn (List.finRange S.count) privateBits := by
    refine (xorOn_eq_at_single boundary split.pivot (fun vertex different => ?_)).trans ?_
    · simp only [boundary, decide_eq_false different, Bool.false_and]
    · simp only [boundary, decide_true, Bool.true_and]
  rw [parts, xorOn_xor, atPivot, Bool.xor_self]

/-- At the shared vertex the two responses are added over bits. Each
private vertex reads only its own side. -/
def assemble (offset left right : NodeSet S) (vertex : Fin S.count) : Bool :=
  Bool.xor (offset vertex)
    (Bool.xor (split.contains true vertex && left vertex) (split.contains false vertex && right vertex))

private theorem eq_of_xor_false (left right : Bool) (zero : Bool.xor left right = false) : left = right := by
  cases left <;> cases right <;> first | rfl | cases zero

theorem pivot_change (offset sample : NodeSet S)
    (same : xorOn (List.finRange S.count) sample = xorOn (List.finRange S.count) offset) :
    changes offset sample split.pivot =
      Bool.xor (split.recover true offset sample split.pivot) (split.recover false offset sample split.pivot) := by
  let center (vertex : Fin S.count) := decide (vertex = split.pivot) && changes offset sample vertex
  let left (vertex : Fin S.count) := split.privateSide true vertex && changes offset sample vertex
  let right (vertex : Fin S.count) := split.privateSide false vertex && changes offset sample vertex
  have partition :
      xorOn (List.finRange S.count) (changes offset sample) =
        xorOn (List.finRange S.count) (fun vertex => Bool.xor (center vertex) (Bool.xor (left vertex) (right vertex))) := by
    apply xorOn_congr
    intro vertex _
    by_cases atPivot : vertex = split.pivot
    · simp [center, left, right, privateSide, atPivot]
    · cases side : split.side vertex <;> simp [center, left, right, privateSide, atPivot, side]
  have zero : xorOn (List.finRange S.count) (changes offset sample) = false := by
    unfold changes
    rw [xorOn_xor, same, Bool.xor_self]
  have atCenter : xorOn (List.finRange S.count) center = changes offset sample split.pivot := by
    refine (xorOn_eq_at_single center split.pivot (fun vertex different => ?_)).trans ?_
    · simp only [center, decide_eq_false different, Bool.false_and]
    · simp only [center, decide_true, Bool.true_and]
  rw [partition, xorOn_xor, xorOn_xor, atCenter] at zero
  simp only [recover]
  change changes offset sample split.pivot =
    Bool.xor (xorOn (List.finRange S.count) left) (xorOn (List.finRange S.count) right)
  exact eq_of_xor_false _ _ zero

theorem recover_congr (side : Bool) (offset first second : NodeSet S)
    (same : ∀ vertex, split.privateSide side vertex = true → first vertex = second vertex) :
    split.recover side offset first = split.recover side offset second := by
  funext vertex
  have masked (other : Fin S.count) :
      (split.privateSide side other && changes offset first other) =
        (split.privateSide side other && changes offset second other) := by
    cases selected : split.privateSide side other with
    | false => rfl
    | true => rw [changes, changes, same other selected]
  by_cases boundary : vertex = split.pivot
  · simp only [recover, if_pos boundary]
    exact xorOn_congr _ _ _ (fun other _ => masked other)
  · simpa only [recover, if_neg boundary] using masked vertex

/-- In a parity-preserving change confined to one side, that side's
recovery equals the actual change, including the boundary bit. -/
theorem recover_of_confined (side : Bool) (offset sample : NodeSet S)
    (same : xorOn (List.finRange S.count) sample = xorOn (List.finRange S.count) offset)
    (outside : ∀ vertex, split.contains side vertex = false → sample vertex = offset vertex) :
    split.recover side offset sample =
      fun vertex => split.contains side vertex && changes offset sample vertex := by
  have other : split.recover (!side) offset sample split.pivot = false := by
    simp only [recover]
    calc
      _ = xorOn (List.finRange S.count) (fun _ => false) := by
        apply xorOn_congr
        intro vertex _
        cases selected : split.privateSide (!side) vertex with
        | false => rfl
        | true =>
          obtain ⟨different, flag⟩ := (of_decide_eq_true selected : vertex ≠ split.pivot ∧ split.side vertex = !side)
          have absent : split.contains side vertex = false := by
            cases side <;> simp [contains, different, flag]
          simp only [Bool.true_and, changes, outside vertex absent, Bool.xor_self]
      _ = false := ParitySourceFactorization.xorOn_false _
  funext vertex
  by_cases boundary : vertex = split.pivot
  · subst vertex
    have atPivot : split.contains side split.pivot = true := decide_eq_true (Or.inl rfl)
    rw [atPivot, Bool.true_and]
    have sum := split.pivot_change offset sample same
    cases side
    · have otherTrue : split.recover true offset sample split.pivot = false := other
      rw [otherTrue, Bool.false_xor] at sum
      exact sum.symm
    · have otherFalse : split.recover false offset sample split.pivot = false := other
      rw [otherFalse, Bool.xor_false] at sum
      exact sum.symm
  · simp [recover, contains, privateSide, boundary]

/-- Any row of the baseline's parity reassembles exactly, including its
shared coordinate. No independence assumption enters this identity. -/
theorem assemble_recover (offset sample : NodeSet S)
    (same : xorOn (List.finRange S.count) sample = xorOn (List.finRange S.count) offset) :
    split.assemble offset (split.recover true offset sample) (split.recover false offset sample) = sample := by
  funext vertex
  have subtract : Bool.xor (offset vertex) (changes offset sample vertex) = sample vertex := by
    simp only [changes, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  by_cases boundary : vertex = split.pivot
  · subst vertex
    simpa only [assemble, contains, true_or, decide_true, Bool.true_and,
      ← split.pivot_change offset sample same] using subtract
  · cases flag : split.side vertex <;> simpa [assemble, recover, contains, privateSide, boundary, flag] using subtract

end ArticulationSplit
end Thesis.Causality
