import Thesis.Causality.PetriSequenceRefinement

namespace Thesis.Causality.PetriCharacteristic.Sequence

open PetriEdgeSplit PetriExecutionCounts IntegerEquations

/-!
# A family of refinements for a proved bound on selected edges

The branch index is an ordered word of selected, allowed edges of
length strictly below the bound. The family constructs the sequence
for one such index at a time. A supplied original run computes its
own index from the selected subsequence. Every run of a refined
branch rejoins to an original run. Bounds on individual arithmetic
count columns suffice to bound the length of the selected subsequence.
-/

variable {places states transitions links : Nat}
variable {sequence : Sequence places states transitions links}

structure Run.Refinement (run : sequence.Run) (atIndex : Fin (links + 1)) (selected : Mask transitions) where
  bridges : List (Fin transitions)
  order : bridges = (run.word atIndex).filter selected
  admitted : ∀ edge ∈ bridges, (sequence.segment atIndex).allowed edge = true
  witness : (sequence.refine atIndex selected bridges).Run
  roundTrip : let rejoined := witness.merge admitted
    rejoined.before = run.before ∧ rejoined.after = run.after ∧ rejoined.word = run.word

/-- Produce a refined witness with bridge labels taken from the actual
word. Rejoining preserves every original marking and segment word. -/
def Run.refineEdges (run : sequence.Run) (atIndex : Fin (links + 1)) (selected : Mask transitions) :
    run.Refinement atIndex selected := by
  let trace := Split.ofExecution sequence.net selected (run.execution atIndex)
  let patch := splitTrace trace (sequence.segment atIndex) rfl rfl
    (run.source_matches atIndex) (run.target_matches atIndex) (run.allowed atIndex)
  have admitted : ∀ edge ∈ trace.bridges, (sequence.segment atIndex).allowed edge = true := by
    intro edge member
    rw [trace.bridges_eq_filter] at member
    exact run.allowed atIndex edge (List.mem_filter.mp member).1
  exact ⟨trace.bridges, trace.bridges_eq_filter, admitted,
    run.splice patch.val patch.property.1 patch.property.2.1,
    run.merge_splice patch.val patch.property.1 patch.property.2.1 patch.property.2.2 admitted⟩

structure BridgeWord (segment : Segment places states transitions) (selected : Mask transitions) (bound : Nat) where
  edges : List (Fin transitions)
  below : edges.length < bound
  selected_edges : ∀ edge ∈ edges, selected edge = true
  allowed_edges : ∀ edge ∈ edges, segment.allowed edge = true

/-- Construct one branch on demand, with its ordered bridge sequence. -/
def branch (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1))
    (selected : Mask transitions) {bound : Nat}
    (word : BridgeWord (sequence.segment atIndex) selected bound) :
    Sequence places states transitions (links + word.edges.length) :=
  sequence.refine atIndex selected word.edges

def Run.boundedRefinement (run : sequence.Run) (atIndex : Fin (links + 1))
    (selected : Mask transitions) {bound : Nat} (below : ((run.word atIndex).filter selected).length < bound) :
    (word : BridgeWord (sequence.segment atIndex) selected bound) ×
      (sequence.branch atIndex selected word).Run := by
  let split := run.refineEdges atIndex selected
  have short : split.bridges.length < bound := by rw [split.order]; exact below
  have selectedEdges : ∀ edge ∈ split.bridges, selected edge = true := by
    intro edge member
    rw [split.order] at member
    exact (List.mem_filter.mp member).2
  exact ⟨⟨split.bridges, short, selectedEdges, split.admitted⟩, split.witness⟩

theorem Run.boundedRefinement_roundTrip (run : sequence.Run) (atIndex : Fin (links + 1))
    (selected : Mask transitions) {bound : Nat} (below : ((run.word atIndex).filter selected).length < bound) :
    let refined := run.boundedRefinement atIndex selected below
    let recovered := refined.2.merge refined.1.allowed_edges
    recovered.before = run.before ∧ recovered.after = run.after ∧ recovered.word = run.word :=
  (run.refineEdges atIndex selected).roundTrip

theorem bounded_refinement_iff (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1))
    (selected : Mask transitions) {bound : Nat}
    (uniform : ∀ run : sequence.Run, ((run.word atIndex).filter selected).length < bound) :
    Nonempty sequence.Run ↔ ∃ word : BridgeWord (sequence.segment atIndex) selected bound,
      Nonempty (sequence.branch atIndex selected word).Run := by
  constructor
  · rintro ⟨run⟩
    let refined := run.boundedRefinement atIndex selected (uniform run)
    exact ⟨refined.1, ⟨refined.2⟩⟩
  · rintro ⟨word, ⟨run⟩⟩
    exact ⟨run.merge word.allowed_edges⟩

private theorem sum_add {α : Type} (items : List α) (left right : α → Nat) :
    (items.map (fun item => left item + right item)).sum =
      (items.map left).sum + (items.map right).sum := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem sum_le {α : Type} (items : List α) (left right : α → Nat)
    (bounds : ∀ item ∈ items, left item ≤ right item) :
    (items.map left).sum ≤ (items.map right).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons head tail ih =>
      exact Nat.add_le_add (bounds head (List.Mem.head _))
        (ih (fun item member => bounds item (List.Mem.tail _ member)))

private theorem sum_zero {α : Type} (items : List α) :
    (items.map (fun _ => (0 : Nat))).sum = 0 := by
  induction items with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]

private theorem indicator_mem (items : List (Fin transitions)) (edge : Fin transitions) :
    items.any (fun other => decide (other = edge)) = true ↔ edge ∈ items := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨other, member, same⟩
    have equal := of_decide_eq_true same
    exact equal ▸ member
  · intro member
    exact ⟨edge, member, decide_eq_true rfl⟩

private theorem sum_indicator (items : List (Fin transitions)) (distinct : items.Nodup)
    (edge : Fin transitions) :
    (items.map (fun other => if other = edge then 1 else 0)).sum =
      if items.any (fun other => decide (other = edge)) then 1 else 0 := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      obtain ⟨absent, tailDistinct⟩ := List.nodup_cons.mp distinct
      by_cases same : head = edge
      · subst head
        have missing : tail.any (fun other => decide (other = edge)) = false :=
          Bool.eq_false_iff.mpr (fun found => absent ((indicator_mem tail edge).mp found))
        simp only [List.map_cons, List.sum_cons, ih tailDistinct, missing,
          Bool.false_eq_true, if_false, Nat.add_zero, List.any_cons, decide_true, Bool.true_or, if_true]
      · have different : decide (head = edge) = false := decide_eq_false same
        simp only [List.map_cons, List.sum_cons, if_neg same, Nat.zero_add, ih tailDistinct,
          List.any_cons, different, Bool.false_or]

/-- Counting the selected subsequence adds the counts of its distinct
literal labels. The finite enumeration comes from `Fin transitions`. -/
theorem selected_length_eq_sum (word : List (Fin transitions)) (selected : Mask transitions) :
    (word.filter selected).length =
      (((List.finRange transitions).filter selected).map (occurrences word)).sum := by
  let pool := (List.finRange transitions).filter selected
  have distinct : pool.Nodup := List.filter_sublist.nodup (Probability.finRange_nodup transitions)
  induction word with
  | nil =>
      change 0 = (pool.map (fun _ => 0)).sum
      exact (sum_zero pool).symm
  | cons edge rest ih =>
      change ((edge :: rest).filter selected).length = (pool.map (occurrences (edge :: rest))).sum
      rw [occurrences_cons, sum_add, sum_indicator pool distinct edge, ← ih]
      have member : edge ∈ pool ↔ selected edge = true := by
        simp only [pool, List.mem_filter, List.mem_finRange, true_and]
      by_cases chosen : selected edge = true
      · have present := (indicator_mem pool edge).mpr (member.mpr chosen)
        simp only [List.filter_cons, chosen, if_true, List.length_cons, present]
      · have omitted : selected edge = false := Bool.eq_false_iff.mpr chosen
        have missing : pool.any (fun other => decide (other = edge)) = false :=
          Bool.eq_false_iff.mpr (fun found => chosen (member.mp ((indicator_mem pool edge).mp found)))
        simp only [List.filter_cons, omitted, missing, Bool.false_eq_true, if_false, Nat.add_zero]

/-- A strict total bound derived from individual strict bounds. Adding
one also handles the empty selection, whose only bridge word is empty. -/
def totalBound (selected : Mask transitions) (bounds : Fin transitions → Nat) : Nat :=
  (((List.finRange transitions).filter selected).map (fun edge => bounds edge - 1)).sum + 1

theorem selected_length_lt_totalBound (word : List (Fin transitions)) (selected : Mask transitions)
    (bounds : Fin transitions → Nat)
    (bounded : ∀ edge, selected edge = true → occurrences word edge < bounds edge) :
    (word.filter selected).length < totalBound selected bounds := by
  rw [selected_length_eq_sum, totalBound]
  apply Nat.lt_succ_of_le
  exact sum_le _ _ _ (fun edge member => by
    have bound := bounded edge (List.mem_filter.mp member).2
    omega)

/-- Transfer certified arithmetic bounds to the finite family of actual
run refinements. Each count column refers to this segment only. -/
theorem Run.selected_length_lt_of_columns (run : sequence.Run) (atIndex : Fin (links + 1))
    (selected : Mask transitions) (bounds : Fin transitions → Nat)
    (certified : ∀ edge, selected edge = true → ∃ column,
      NamedRow.columnIndex sequence.rows (.count atIndex edge) = some column ∧
      ∀ values, sequence.system.Satisfies values → values column < bounds edge) :
    ((run.word atIndex).filter selected).length < totalBound selected bounds := by
  apply selected_length_lt_totalBound
  intro edge chosen
  obtain ⟨column, located, bound⟩ := certified edge chosen
  exact run.bound_of_column located bound

theorem bounded_refinement_iff_of_columns (sequence : Sequence places states transitions links)
    (atIndex : Fin (links + 1)) (selected : Mask transitions) (bounds : Fin transitions → Nat)
    (certified : ∀ edge, selected edge = true → ∃ column,
      NamedRow.columnIndex sequence.rows (.count atIndex edge) = some column ∧
      ∀ values, sequence.system.Satisfies values → values column < bounds edge) :
    Nonempty sequence.Run ↔ ∃ word : BridgeWord (sequence.segment atIndex) selected (totalBound selected bounds),
      Nonempty (sequence.branch atIndex selected word).Run :=
  sequence.bounded_refinement_iff atIndex selected
    (fun run => run.selected_length_lt_of_columns atIndex selected bounds certified)

end Thesis.Causality.PetriCharacteristic.Sequence
