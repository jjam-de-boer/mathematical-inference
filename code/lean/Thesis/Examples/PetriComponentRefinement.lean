import Thesis.Causality.PetriComponentRefinement

namespace Thesis.Causality.Examples.PetriComponentRefinement

open PetriNet PetriCharacteristic

/-!
# Decomposing a run through three control components

Two states in the first component communicate by opposite edges.
The next two components each have a loop. A disabled return edge from
the last state would join all three components if it were allowed.
Every firing adds one token, including the two crossing firings.
-/

private def tokens (count : Nat) : Marking 1 := fun _ => count

private def system : ControlledPetriNet 1 4 7 where
  net := ⟨fun _ _ => 0, fun _ _ => 1⟩
  source := fun edge => match edge.val with
    | 0 => 0
    | 1 | 2 => 1
    | 3 | 4 => 2
    | _ => 3
  target := fun edge => match edge.val with
    | 0 => 1
    | 2 | 3 => 2
    | 4 | 5 => 3
    | _ => 0

private def original : Sequence 1 4 7 0 where
  net := system
  segment := fun _ => ⟨0, 3, fun _ => some 0, fun _ => some 7,
    fun edge => decide (edge ≠ 6)⟩
  bridge := Fin.elim0

private def path : List (Fin 7) := [0, 1, 0, 2, 3, 4, 5]

private def literalRun : original.Run where
  before := fun _ => tokens 0
  after := fun _ => tokens 7
  word := fun _ => path
  source_matches := fun _ _ => rfl
  target_matches := fun _ _ => rfl
  execution := fun _ => by
    have control : system.controlRun 0 path = some 3 := by decide +kernel
    have counters : system.net.check (tokens 0) path (tokens 7) = true := by decide +kernel
    exact ⟨control, (check_exact system.net _ _ _).mp counters⟩
  allowed := by
    have admitted : ∀ edge : Fin 7, edge ∈ path → decide (edge ≠ 6) = true := by decide +kernel
    exact fun _ => admitted
  bridgeFires := fun j => Fin.elim0 j

private def decomposed := literalRun.decomposeComponents 0

theorem ordered_crossings : decomposed.1.candidate.edges = [2, 4] := by
  decide +kernel

theorem component_masks :
    List.ofFn (fun i => (List.finRange 7).filter ((original.componentSequence 0 decomposed.1).segment i).allowed) =
      [[0, 1], [3], [5]] := by
  decide +kernel

theorem concrete_blocks :
    (List.ofFn decomposed.2.word,
      List.ofFn (fun i => decomposed.2.before i 0), List.ofFn (fun i => decomposed.2.after i 0)) =
      ([[0, 1, 0], [3], [5]], [0, 4, 6], [3, 5, 7]) := by
  decide +kernel

theorem recover_all_data :
    let recovered := decomposed.2.rejoinComponents
    recovered.before = literalRun.before ∧ recovered.after = literalRun.after ∧
      recovered.word = literalRun.word :=
  literalRun.decomposeComponents_roundTrip 0

-- Omitting the last crossing leaves a block from state 2 to state 3.
-- Its interior mask cannot take that step, even given arbitrary tokens.
private def missingCrossing : original.ComponentCandidate 0 where
  edges := [2]
  below := by decide
  selected_edges := by
    have picked : ∀ edge : Fin 7, edge ∈ ([2] : List (Fin 7)) →
        (original.controlGraph 0).crosses edge = true := by decide +kernel
    exact picked
  allowed_edges := by
    have allowed : ∀ edge : Fin 7, edge ∈ ([2] : List (Fin 7)) →
        (original.segment 0).allowed edge = true := by decide +kernel
    exact allowed

theorem missing_crossing_has_no_run : ¬ Nonempty (original.candidateSequence 0 missingCrossing).Run :=
  Sequence.incompatible_candidate_no_run (candidate := missingCrossing) rfl

end Thesis.Causality.Examples.PetriComponentRefinement
