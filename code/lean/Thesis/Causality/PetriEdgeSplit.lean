import Thesis.Causality.PetriControl

namespace Thesis.Causality.PetriEdgeSplit

open PetriNet

/-!
# Splitting an enabled word at selected edges

The split retains a block before every selected edge and one final
block. Blocks may be empty. Each selected edge retains both concrete
markings and the full firing proof. The original word is an index of
the split, so recombining the blocks gives an execution of that very
word between the original endpoints.

The intermediate markings are computed by the same counter firing
function as the original net. The success proofs certify those values
without choosing a witness from a propositional existential.
-/

variable {places states transitions : Nat}

private theorem singleton_execution {net : ControlledPetriNet places states transitions}
    {start finish : Fin states} {before after : Marking places} {edge : Fin transitions}
    (fired : net.Fires start before edge finish after) :
    net.Execution start before [edge] finish after := by
  refine ⟨(net.controlRun_cons_iff start edge [] finish).mpr ⟨fired.1, ?_⟩,
    .cons fired.2.2 (.nil _)⟩
  exact congrArg some fired.2.1.symm

/-- The head of an accepted word, with its computed counter marking. -/
private structure Head (net : ControlledPetriNet places states transitions)
    (start : Fin states) (before : Marking places) (edge : Fin transitions)
    (rest : List (Fin transitions)) (finish : Fin states) (after : Marking places) where
  middle : Marking places
  first : net.Fires start before edge (net.target edge) middle
  remaining : net.Execution (net.target edge) middle rest finish after

private def head (net : ControlledPetriNet places states transitions)
    {start finish : Fin states} {before after : Marking places} {edge : Fin transitions}
    {rest : List (Fin transitions)} (execution : net.Execution start before (edge :: rest) finish after) :
    Head net start before edge rest finish after := by
  obtain ⟨atSource, controls⟩ := (net.controlRun_cons_iff _ _ _ _).mp execution.1
  have accepted := (run_eq_some_iff net.net _ _ _).mpr execution.2
  change (net.net.fire before edge).bind (fun middle => net.net.run middle rest) = some after at accepted
  have present : (net.net.fire before edge).isSome := by
    obtain ⟨middle, fired, _⟩ := Option.bind_eq_some_iff.mp accepted
    rw [fired]
    rfl
  let middle := (net.net.fire before edge).get present
  have fired : net.net.fire before edge = some middle := (Option.some_get present).symm
  rw [fired, Option.bind_some] at accepted
  exact ⟨middle, ⟨atSource, rfl, (fire_eq_some_iff net.net _ _ _).mp fired⟩,
    controls, (run_eq_some_iff net.net _ _ _).mp accepted⟩

inductive Split (net : ControlledPetriNet places states transitions)
    (selected : Fin transitions → Bool) :
    Fin states → Marking places → List (Fin transitions) → Fin states → Marking places → Type where
  | last {start before word finish after}
      (execution : net.Execution start before word finish after)
      (avoids : ∀ edge ∈ word, selected edge = false) :
      Split net selected start before word finish after
  | next {start before block edge tail finish after}
      (left right : Marking places)
      (execution : net.Execution start before block (net.source edge) left)
      (avoids : ∀ other ∈ block, selected other = false)
      (chosen : selected edge = true)
      (fired : net.net.Fires left edge right)
      (rest : Split net selected (net.target edge) right tail finish after) :
      Split net selected start before (block ++ edge :: tail) finish after

namespace Split

variable {net : ControlledPetriNet places states transitions}
  {selected : Fin transitions → Bool} {start finish : Fin states} {before after : Marking places}
  {word : List (Fin transitions)}

def bridges {initial final : Fin states} {source target : Marking places} {edges : List (Fin transitions)}
    (split : Split net selected initial source edges final target) : List (Fin transitions) :=
  match split with
  | .last _ _ => []
  | .next (edge := edge) _ _ _ _ _ _ rest => edge :: bridges rest

private theorem filter_empty (word : List (Fin transitions)) (selected : Fin transitions → Bool)
    (avoids : ∀ edge ∈ word, selected edge = false) : word.filter selected = [] := by
  induction word with
  | nil => rfl
  | cons edge rest ih =>
      rw [List.filter_cons, avoids edge (List.Mem.head _)]
      exact ih (fun other member => avoids other (List.Mem.tail _ member))

/-- The joining edges are the subsequence of selected literal indices.
This proves their order and multiplicity, even for parallel edges. -/
theorem bridges_eq_filter (split : Split net selected start before word finish after) :
    split.bridges = word.filter selected := by
  induction split with
  | last _ avoids => exact (filter_empty _ _ avoids).symm
  | next _ _ _ avoids chosen _ _ ih =>
      simp only [bridges, List.filter_append, filter_empty _ _ avoids,
        List.filter_cons, chosen, if_true, List.nil_append, ih]

def prepend {initial : Fin states} {source : Marking places} {edge : Fin transitions}
    (split : Split net selected start before word finish after)
    (fired : net.Fires initial source edge start before) (unselected : selected edge = false) :
    Split net selected initial source (edge :: word) finish after := by
  have avoid {tail : List (Fin transitions)} (old : ∀ other ∈ tail, selected other = false) :
      ∀ other ∈ edge :: tail, selected other = false := by
    intro other member
    rcases List.mem_cons.mp member with rfl | inTail
    · exact unselected
    · exact old other inTail
  cases split with
  | last execution avoids => exact .last ((singleton_execution fired).append execution) (avoid avoids)
  | next left right execution avoids chosen bridge rest =>
      exact .next left right ((singleton_execution fired).append execution) (avoid avoids)
        chosen bridge rest

/-- Replay the supplied enabled word while splitting at every selected
edge. A selected edge always makes a cut, including one at either end. -/
def ofExecution (net : ControlledPetriNet places states transitions)
    (selected : Fin transitions → Bool) {start finish : Fin states} {before after : Marking places}
    {word : List (Fin transitions)} (execution : net.Execution start before word finish after) :
    Split net selected start before word finish after :=
  match word with
  | [] => .last execution (fun _ member => nomatch member)
  | edge :: _ =>
      let step := head net execution
      let tail := ofExecution net selected step.remaining
      if chosen : selected edge then
        .next (block := []) (edge := edge) before step.middle
          ⟨congrArg some step.first.1, .nil _⟩ (fun _ member => nomatch member)
          chosen step.first.2.2 tail
      else
        tail.prepend step.first (Bool.eq_false_iff.mpr chosen)

/-- Rejoin by composing actual block executions with singleton firings. -/
theorem execution (split : Split net selected start before word finish after) :
    net.Execution start before word finish after := by
  induction split with
  | last execution _ => exact execution
  | next _ _ execution _ _ fired _ ih =>
      exact execution.append ((singleton_execution ⟨rfl, rfl, fired⟩).append ih)

end Split
end Thesis.Causality.PetriEdgeSplit
