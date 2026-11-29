import Thesis.Causality.PetriControlComponents

namespace Thesis.Causality.PetriControlGraph

/-!
# Bounding crossings of control components

A permitted edge crosses a component boundary exactly when it has no
return path. The departure states of the crossing edges in a path,
followed by the final state, are pairwise distinct. A repetition would
give a return path after the earlier crossing. Thus the number of
crossings is strictly below the size of the finite control carrier.
-/

variable {states transitions : Nat}
variable (graph : PetriControlGraph states transitions)

def crosses (edge : Fin transitions) : Bool :=
  graph.allowed edge && !graph.reaches (graph.target edge) (graph.source edge)

def interior (edge : Fin transitions) : Bool :=
  graph.allowed edge && !graph.crosses edge

theorem no_return_of_crosses {edge : Fin transitions} (crossing : graph.crosses edge = true) :
    ¬ graph.Reachable (graph.target edge) (graph.source edge) := by
  intro returned
  have reach := (graph.reaches_exact _ _).mpr returned
  change (graph.allowed edge && !graph.reaches (graph.target edge) (graph.source edge)) = true at crossing
  rw [reach] at crossing
  have impossible := (Bool.and_eq_true_iff.mp crossing).2
  cases impossible

theorem component_of_interior {edge : Fin transitions} (kept : graph.interior edge = true) :
    graph.component (graph.source edge) (graph.target edge) = true := by
  change (graph.allowed edge && !graph.crosses edge) = true at kept
  obtain ⟨allowed, onSameSide⟩ := Bool.and_eq_true_iff.mp kept
  have back : graph.reaches (graph.target edge) (graph.source edge) = true := by
    cases returned : graph.reaches (graph.target edge) (graph.source edge)
    · simp only [crosses, allowed, returned, Bool.not_false, Bool.and_self, Bool.not_true] at onSameSide
      cases onSameSide
    · rfl
  exact (graph.component_exact _ _).mpr ⟨graph.edge_reachable allowed, (graph.reaches_exact _ _).mp back⟩

theorem componentMask_interior {base : Fin states} {edge : Fin transitions}
    (kept : graph.componentMask base edge = true) : graph.interior edge = true := by
  change ((graph.allowed edge && graph.component base (graph.source edge)) &&
    graph.component base (graph.target edge)) = true at kept
  obtain ⟨allowedSource, target⟩ := Bool.and_eq_true_iff.mp kept
  obtain ⟨allowed, source⟩ := Bool.and_eq_true_iff.mp allowedSource
  have back := graph.reachable_trans ((graph.component_exact _ _).mp target).2
    ((graph.component_exact _ _).mp source).1
  have reachesBack := (graph.reaches_exact _ _).mpr back
  simp only [interior, crosses, allowed, reachesBack, Bool.not_true, Bool.and_false,
    Bool.not_false, Bool.and_self]

theorem interior_path_component {start finish : Fin states} {word : List (Fin transitions)}
    (path : (graph.withAllowed graph.interior).Path start word finish) :
    graph.component start finish = true := by
  induction word generalizing start with
  | nil =>
      have same : start = finish := Option.some.inj path
      rw [same]
      exact graph.component_refl _
  | cons edge rest ih =>
      obtain ⟨atSource, kept, tail⟩ := (graph.withAllowed graph.interior).path_cons.mp path
      rw [atSource]
      exact graph.component_trans (graph.component_of_interior kept) (ih tail)

private theorem reaches_source_of_mem {start finish : Fin states} {word : List (Fin transitions)}
    (path : graph.Path start word finish) {edge : Fin transitions} (member : edge ∈ word) :
    graph.Reachable start (graph.source edge) := by
  induction word generalizing start with
  | nil => exact nomatch member
  | cons head rest ih =>
      obtain ⟨atSource, allowed, tail⟩ := graph.path_cons.mp path
      rcases List.mem_cons.mp member with same | later
      · rw [same, ← atSource]
        exact graph.reachable_refl _
      · rw [atSource]
        exact graph.reachable_trans (graph.edge_reachable allowed) (ih tail later)

private def cutStates (word : List (Fin transitions)) (finish : Fin states) : List (Fin states) :=
  ((word.filter graph.crosses).map graph.source) ++ [finish]

private theorem reaches_cut_state {start finish vertex : Fin states} {word : List (Fin transitions)}
    (path : graph.Path start word finish) (member : vertex ∈ graph.cutStates word finish) :
    graph.Reachable start vertex := by
  rcases List.mem_append.mp member with departure | final
  · obtain ⟨edge, listed, rfl⟩ := List.mem_map.mp departure
    exact graph.reaches_source_of_mem path (List.mem_filter.mp listed).1
  · have equal : vertex = finish := List.mem_singleton.mp final
    subst vertex
    exact ⟨word, path⟩

private theorem cutStates_nodup {start finish : Fin states} {word : List (Fin transitions)}
    (path : graph.Path start word finish) : (graph.cutStates word finish).Nodup := by
  induction word generalizing start with
  | nil => exact List.nodup_cons.mpr ⟨(fun member => nomatch member), List.nodup_nil⟩
  | cons edge rest ih =>
      obtain ⟨_, _, tail⟩ := graph.path_cons.mp path
      by_cases crossing : graph.crosses edge = true
      · simp only [cutStates, List.filter_cons, crossing, if_true, List.map_cons, List.cons_append]
        apply List.nodup_cons.mpr
        exact ⟨fun member => graph.no_return_of_crosses crossing (graph.reaches_cut_state tail member), ih tail⟩
      · have stays : graph.crosses edge = false := Bool.eq_false_iff.mpr crossing
        simpa only [cutStates, List.filter_cons, stays, Bool.false_eq_true, if_false] using ih tail

theorem crossing_count_lt {start finish : Fin states} {word : List (Fin transitions)}
    (path : graph.Path start word finish) : (word.filter graph.crosses).length < states := by
  let presentation := Probability.FiniteWitness.fin states
  have count := Thesis.Causality.nodup_length_le_of_subset
    (FiniteLabelledReachability.same presentation) (FiniteLabelledReachability.same_exact presentation)
    (graph.cutStates word finish) (List.finRange states) (graph.cutStates_nodup path)
    (fun vertex _ => List.mem_finRange vertex)
  simp only [cutStates, List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_finRange] at count
  exact count

end Thesis.Causality.PetriControlGraph
