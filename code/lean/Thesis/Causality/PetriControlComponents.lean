import Thesis.Causality.FiniteLabelledReachability
import Thesis.Causality.PetriControl

namespace Thesis.Causality

/-!
# Finite control paths and their strongly connected components

The control graph keeps literal transition labels and the segment's
allowed-edge mask. Its paths check control states and the mask. Counter
guards remain part of Petri execution and play no role in computing
the components.

Mutual reachability gives a decidable component test, without choosing
representatives or forming a quotient. A path between two members of
one component can be restricted to that component with its word intact.
-/

structure PetriControlGraph (states transitions : Nat) where
  source : Fin transitions → Fin states
  target : Fin transitions → Fin states
  allowed : Fin transitions → Bool

namespace PetriControlGraph

variable {places states transitions : Nat}
variable (graph : PetriControlGraph states transitions)

def ofNet (net : ControlledPetriNet places states transitions) (allowed : Fin transitions → Bool) :
    PetriControlGraph states transitions :=
  ⟨net.source, net.target, allowed⟩

def withAllowed (allowed : Fin transitions → Bool) : PetriControlGraph states transitions :=
  { graph with allowed := allowed }

def advance (state : Fin states) (edge : Fin transitions) : Option (Fin states) :=
  if graph.allowed edge && decide (state = graph.source edge) then some (graph.target edge) else none

def Path (start : Fin states) (word : List (Fin transitions)) (finish : Fin states) : Prop :=
  FiniteLabelledReachability.run graph.advance start word = some finish

theorem path_cons {start finish : Fin states} {edge : Fin transitions} {rest : List (Fin transitions)} :
    graph.Path start (edge :: rest) finish ↔
      start = graph.source edge ∧ graph.allowed edge = true ∧ graph.Path (graph.target edge) rest finish := by
  change (graph.advance start edge).bind (fun next =>
    FiniteLabelledReachability.run graph.advance next rest) = some finish ↔ _
  by_cases allowed : graph.allowed edge = true
  · by_cases atSource : start = graph.source edge
    · have step : graph.advance start edge = some (graph.target edge) := by
        simp only [advance, allowed, decide_eq_true atSource, Bool.and_self, if_true]
      rw [step, Option.bind_some]
      exact ⟨fun tail => ⟨atSource, allowed, tail⟩, fun facts => facts.2.2⟩
    · have wrong : decide (start = graph.source edge) = false := decide_eq_false atSource
      have step : graph.advance start edge = none := by
        simp only [advance, wrong, Bool.and_false, Bool.false_eq_true, if_false]
      rw [step, Option.bind_none]
      constructor
      · intro impossible
        cases impossible
      · exact fun facts => False.elim (atSource facts.1)
  · have forbidden : graph.allowed edge = false := Bool.eq_false_iff.mpr allowed
    have step : graph.advance start edge = none := by
      simp only [advance, forbidden, Bool.false_and, Bool.false_eq_true, if_false]
    rw [step, Option.bind_none]
    constructor
    · intro impossible
      cases impossible
    · exact fun facts => False.elim (allowed facts.2.1)

theorem Path.append {a b c : Fin states} {first second : List (Fin transitions)}
    (left : graph.Path a first b) (right : graph.Path b second c) : graph.Path a (first ++ second) c := by
  unfold Path at *
  rw [FiniteLabelledReachability.run_append, left, Option.bind_some]
  exact right

theorem Path.admitted {start finish : Fin states} {word : List (Fin transitions)}
    (path : graph.Path start word finish) : ∀ edge ∈ word, graph.allowed edge = true := by
  induction word generalizing start with
  | nil => intro edge member; exact nomatch member
  | cons head rest ih =>
      obtain ⟨_, allowed, tail⟩ := graph.path_cons.mp path
      intro edge member
      rcases List.mem_cons.mp member with rfl | later
      · exact allowed
      · exact ih tail edge later

theorem path_of_controlRun (net : ControlledPetriNet places states transitions)
    (allowed : Fin transitions → Bool) {start finish : Fin states} {word : List (Fin transitions)}
    (path : net.controlRun start word = some finish) (admitted : ∀ edge ∈ word, allowed edge = true) :
    (ofNet net allowed).Path start word finish := by
  induction word generalizing start with
  | nil => exact path
  | cons edge rest ih =>
      obtain ⟨atSource, tail⟩ := (net.controlRun_cons_iff _ _ _ _).mp path
      exact (ofNet net allowed).path_cons.mpr ⟨atSource, admitted edge (List.Mem.head _),
        ih tail (fun other member => admitted other (List.Mem.tail _ member))⟩

def Reachable (start finish : Fin states) : Prop := ∃ word, graph.Path start word finish

theorem reachable_refl (state : Fin states) : graph.Reachable state state := ⟨[], rfl⟩

theorem reachable_trans {a b c : Fin states}
    (left : graph.Reachable a b) (right : graph.Reachable b c) : graph.Reachable a c := by
  obtain ⟨first, firstPath⟩ := left
  obtain ⟨second, secondPath⟩ := right
  exact ⟨first ++ second, Path.append graph firstPath secondPath⟩

theorem edge_reachable {edge : Fin transitions} (allowed : graph.allowed edge = true) :
    graph.Reachable (graph.source edge) (graph.target edge) :=
  ⟨[edge], graph.path_cons.mpr ⟨rfl, allowed, rfl⟩⟩

private def search (start finish : Fin states) :=
  FiniteLabelledReachability.solve (Probability.FiniteWitness.fin states)
    (List.finRange transitions) graph.advance start finish

def reaches (start finish : Fin states) : Bool :=
  match graph.search start finish with
  | .found _ _ => true
  | .unreachable _ => false

theorem reaches_exact (start finish : Fin states) :
    graph.reaches start finish = true ↔ graph.Reachable start finish := by
  unfold reaches
  cases graph.search start finish with
  | found word accepted => exact ⟨fun _ => ⟨word, accepted⟩, fun _ => rfl⟩
  | unreachable missing =>
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨word, accepted⟩
        exact False.elim (missing (FiniteLabelledReachability.reachable_of_run
          (Probability.FiniteWitness.fin states) (List.finRange transitions) graph.advance List.mem_finRange accepted))

/-- The relation is mutual reachability in the allowed control graph. -/
def component (base state : Fin states) : Bool :=
  graph.reaches base state && graph.reaches state base

theorem component_exact (base state : Fin states) :
    graph.component base state = true ↔ graph.Reachable base state ∧ graph.Reachable state base := by
  rw [component, Bool.and_eq_true_iff, graph.reaches_exact, graph.reaches_exact]

theorem component_refl (state : Fin states) : graph.component state state = true :=
  (graph.component_exact _ _).mpr ⟨graph.reachable_refl _, graph.reachable_refl _⟩

theorem component_trans {a b c : Fin states} (first : graph.component a b = true)
    (second : graph.component b c = true) : graph.component a c = true := by
  obtain ⟨left, backLeft⟩ := (graph.component_exact _ _).mp first
  obtain ⟨right, backRight⟩ := (graph.component_exact _ _).mp second
  exact (graph.component_exact _ _).mpr
    ⟨graph.reachable_trans left right, graph.reachable_trans backRight backLeft⟩

def componentMask (base : Fin states) (edge : Fin transitions) : Bool :=
  graph.allowed edge && graph.component base (graph.source edge) && graph.component base (graph.target edge)

/-- Every state on a path between two states in a component is also in
that component. Retain the original word in the restricted graph. -/
theorem Path.restrict {base start finish : Fin states} {word : List (Fin transitions)}
    (path : graph.Path start word finish) (first : graph.component base start = true)
    (last : graph.component base finish = true) :
    (graph.withAllowed (graph.componentMask base)).Path start word finish := by
  induction word generalizing start with
  | nil =>
      have same : start = finish := Option.some.inj path
      exact congrArg some same
  | cons edge rest ih =>
      obtain ⟨atSource, allowed, tail⟩ := graph.path_cons.mp path
      have toStart := ((graph.component_exact _ _).mp first).1
      have fromFinish := ((graph.component_exact _ _).mp last).2
      have next : graph.component base (graph.target edge) = true :=
        (graph.component_exact _ _).mpr ⟨graph.reachable_trans (atSource ▸ toStart)
          (graph.edge_reachable allowed), graph.reachable_trans ⟨rest, tail⟩ fromFinish⟩
      have atComponent : graph.component base (graph.source edge) = true := atSource ▸ first
      have edgeKept : graph.componentMask base edge = true :=
        Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨allowed, atComponent⟩, next⟩
      exact (graph.withAllowed (graph.componentMask base)).path_cons.mpr
        ⟨atSource, edgeKept, ih tail next⟩

/-- Strong connectivity is relative to the component's member states.
Paths are supplied by finite control reachability and stay in the mask. -/
theorem component_strongly_connected (base : Fin states) {start finish : Fin states}
    (first : graph.component base start = true) (last : graph.component base finish = true) :
    (graph.withAllowed (graph.componentMask base)).Reachable start finish := by
  have reachable := graph.reachable_trans ((graph.component_exact _ _).mp first).2
    ((graph.component_exact _ _).mp last).1
  obtain ⟨word, path⟩ := reachable
  exact ⟨word, Path.restrict graph path first last⟩

end PetriControlGraph
end Thesis.Causality
