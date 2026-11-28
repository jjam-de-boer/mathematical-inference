import Thesis.Causality.PetriBoundedRefinement

namespace Thesis.Causality.Examples.PetriBoundedRefinement

open PetriNet PetriCharacteristic

/-!
# Splitting a middle segment at two selected labels

The selected segment begins and ends at selected edges, with two
adjacent selected edges at the beginning. Both surrounding bridges
survive the splice. The selected edges change control states and
require tokens, so maintaining the concrete cut markings matters.
-/

private def tokens (count : Nat) : Marking 1 := fun _ => count

private def system : ControlledPetriNet 1 2 5 where
  net := ⟨fun edge _ => if edge = 0 ∨ edge = 1 then 1 else 0,
    fun edge _ => if edge = 0 then 2 else 1⟩
  source := fun edge => if edge = 1 ∨ edge = 4 then 1 else 0
  target := fun edge => if edge = 0 ∨ edge = 4 then 1 else 0

private def starts (i : Fin 3) : Fin 2 := if i = 2 then 1 else 0
private def finishes (i : Fin 3) : Fin 2 := if i = 0 then 0 else 1
private def beforeCount (i : Fin 3) : Nat := if i = 0 then 0 else if i = 1 then 1 else 5
private def afterCount (i : Fin 3) : Nat := if i = 0 then 0 else if i = 1 then 4 else 5
private def words (i : Fin 3) : List (Fin 5) := if i = 1 then [0, 1, 2, 0] else []
private def links (j : Fin 2) : Fin 5 := if j = 0 then 3 else 4

private def original : Sequence 1 2 5 2 where
  net := system
  segment := fun i => ⟨starts i, finishes i, fun _ => some (beforeCount i),
    fun _ => some (afterCount i), fun _ => true⟩
  bridge := links

private theorem bridge_fires (j : Fin 2) :
    system.Fires (finishes j.castSucc) (tokens (afterCount j.castSucc)) (links j)
      (starts j.succ) (tokens (beforeCount j.succ)) := by
  have paths : ∀ j : Fin 2, finishes j.castSucc = system.source (links j) ∧
      starts j.succ = system.target (links j) := by decide +kernel
  have checked : ∀ j : Fin 2, system.net.check (tokens (afterCount j.castSucc)) [links j]
      (tokens (beforeCount j.succ)) = true := by decide +kernel
  have executed := (check_exact system.net _ _ _).mp (checked j)
  refine ⟨(paths j).1, (paths j).2, ?_⟩
  cases executed with
  | cons fired tail =>
      cases tail
      exact fired

private def literalRun : original.Run where
  before := fun i => tokens (beforeCount i)
  after := fun i => tokens (afterCount i)
  word := words
  source_matches := fun _ _ => rfl
  target_matches := fun _ _ => rfl
  execution := fun i => by
    have paths : ∀ i : Fin 3, system.controlRun (starts i) (words i) = some (finishes i) := by decide +kernel
    have checked : ∀ i : Fin 3, system.net.check (tokens (beforeCount i)) (words i)
        (tokens (afterCount i)) = true := by decide +kernel
    exact ⟨paths i, (check_exact system.net _ _ _).mp (checked i)⟩
  allowed := fun _ _ _ => rfl
  bridgeFires := bridge_fires

private def selected : Mask 5 := fun edge => decide (edge = 0 ∨ edge = 1)

private def refined := literalRun.refineEdges 1 selected

theorem ordered_bridges : refined.bridges = [0, 1, 0] := by
  rw [refined.order]
  rfl

theorem all_joins : List.ofFn (original.refine 1 selected refined.bridges).bridge =
    [3, 0, 1, 0, 4] := by
  decide +kernel

theorem inserted_words : List.ofFn refined.witness.insertedRun.word = [[], [], [2], []] := by
  decide +kernel

theorem concrete_cut_markings :
    (List.ofFn (fun i => refined.witness.insertedRun.before i 0),
      List.ofFn (fun i => refined.witness.insertedRun.after i 0)) =
      ([1, 2, 2, 4], [1, 2, 3, 4]) := by
  decide +kernel

theorem recover_all_data :
    let recovered := refined.witness.merge refined.admitted
    recovered.before = literalRun.before ∧ recovered.after = literalRun.after ∧
      recovered.word = literalRun.word :=
  refined.roundTrip

private def withBound :=
  literalRun.boundedRefinement 1 selected (bound := 4) (by decide +kernel)

theorem computed_branch : withBound.1.edges = [0, 1, 0] := by
  decide +kernel

theorem empty_selection :
    let split := literalRun.refineEdges 1 (fun _ => false)
    split.bridges = [] := by
  decide +kernel

end Thesis.Causality.Examples.PetriBoundedRefinement
