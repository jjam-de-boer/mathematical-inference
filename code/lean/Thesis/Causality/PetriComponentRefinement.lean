import Thesis.Causality.PetriComponentCrossings
import Thesis.Causality.PetriBoundedRefinement

namespace Thesis.Causality.PetriCharacteristic.Sequence

/-!
# Exact decomposition at control component boundaries

An original run selects the ordered word of its component crossings.
The crossing bound makes this an index in the existing bounded
refinement family. Each new block is restricted to the component of
its entry state. Candidate bridge words are accepted only if the exit
of each new block lies in its entry component.

Mask restriction preserves all actual executions and exact markings.
The old segments and bridges are retained. Strong connectivity is
relative to the member states of each new block, so isolated unused
states in the original carrier require no renumbering.
-/

variable {places states transitions links : Nat}
variable {sequence : Sequence places states transitions links} {atIndex : Fin (links + 1)}

def controlGraph (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1)) :
    PetriControlGraph states transitions :=
  PetriControlGraph.ofNet sequence.net (sequence.segment atIndex).allowed

abbrev ComponentCandidate (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1)) :=
  BridgeWord (sequence.segment atIndex) (sequence.controlGraph atIndex).crosses states

def candidateSequence (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1))
    (candidate : sequence.ComponentCandidate atIndex) : Sequence places states transitions (links + candidate.edges.length) :=
  sequence.branch atIndex (sequence.controlGraph atIndex).crosses candidate

private def componentBlocks (candidate : sequence.ComponentCandidate atIndex) :
    Sequence places states transitions candidate.edges.length :=
  splitSegment sequence.net (sequence.controlGraph atIndex).crosses (sequence.segment atIndex) candidate.edges

def componentEndpointsFit (candidate : sequence.ComponentCandidate atIndex) : Bool :=
  (List.finRange (candidate.edges.length + 1)).all fun i =>
    (sequence.controlGraph atIndex).component ((componentBlocks candidate).segment i).entry
      ((componentBlocks candidate).segment i).exit

structure ComponentBranch (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1)) where
  candidate : sequence.ComponentCandidate atIndex
  endpointsFit : componentEndpointsFit candidate = true

/-- Check the control endpoints of a supplied branch before trimming
its blocks. A failed check rules out every actual run of that branch. -/
def checkComponentBranch (candidate : sequence.ComponentCandidate atIndex) :
    Option (sequence.ComponentBranch atIndex) :=
  if fits : componentEndpointsFit candidate = true then some ⟨candidate, fits⟩ else none

private theorem localMask_interior (candidate : sequence.ComponentCandidate atIndex)
    (i : Fin (candidate.edges.length + 1)) :
    ((componentBlocks candidate).segment i).allowed = (sequence.controlGraph atIndex).interior := by
  funext edge
  exact segmentBlock_allowed sequence.net (sequence.controlGraph atIndex).crosses (sequence.segment atIndex)
    candidate.edges i edge

private theorem inserted_segment (candidate : sequence.ComponentCandidate atIndex)
    {pos : Fin (links + candidate.edges.length + 1)} {i : Fin (candidate.edges.length + 1)}
    (located : SpliceIndices.segmentLocation atIndex pos = .inr i) :
    ((sequence.candidateSequence atIndex candidate).segment pos) = (componentBlocks candidate).segment i :=
  segment_of_inserted located

private theorem originalMask_interior (candidate : sequence.ComponentCandidate atIndex)
    {pos : Fin (links + candidate.edges.length + 1)} {i : Fin (candidate.edges.length + 1)}
    (located : SpliceIndices.segmentLocation atIndex pos = .inr i) :
    ((sequence.candidateSequence atIndex candidate).segment pos).allowed =
      (sequence.controlGraph atIndex).interior := by
  rw [inserted_segment candidate located]
  exact localMask_interior candidate i

private theorem inserted_path_component {candidate : sequence.ComponentCandidate atIndex}
    (run : (sequence.candidateSequence atIndex candidate).Run)
    {pos : Fin (links + candidate.edges.length + 1)} {i : Fin (candidate.edges.length + 1)}
    (located : SpliceIndices.segmentLocation atIndex pos = .inr i) :
    (sequence.controlGraph atIndex).component ((sequence.candidateSequence atIndex candidate).segment pos).entry
      ((sequence.candidateSequence atIndex candidate).segment pos).exit = true := by
  have path := PetriControlGraph.path_of_controlRun sequence.net (sequence.controlGraph atIndex).interior
    (run.execution pos).1 (fun edge member => by
      have kept := run.allowed pos edge member
      rw [originalMask_interior candidate located] at kept
      exact kept)
  exact (sequence.controlGraph atIndex).interior_path_component path

private theorem endpointsFit_of_run {candidate : sequence.ComponentCandidate atIndex}
    (run : (sequence.candidateSequence atIndex candidate).Run) : componentEndpointsFit candidate = true := by
  apply List.all_eq_true.mpr
  intro i _
  have located := SpliceIndices.segmentLocation_local atIndex i
  have fits := inserted_path_component run located
  rw [inserted_segment candidate located] at fits
  exact fits

theorem incompatible_candidate_no_run {candidate : sequence.ComponentCandidate atIndex}
    (rejected : checkComponentBranch candidate = none) :
    ¬ Nonempty (sequence.candidateSequence atIndex candidate).Run := by
  rintro ⟨run⟩
  have fits := endpointsFit_of_run run
  simp only [checkComponentBranch, dif_pos fits] at rejected
  cases rejected

/-- Change only the segment masks, retaining literal bridge firings and
the independent counter/control executions. -/
private def replaceMasks {n : Nat} (original : Sequence places states transitions n)
    (masks : Fin (n + 1) → Mask transitions) : Sequence places states transitions n :=
  { original with segment := fun i => { original.segment i with allowed := masks i } }

private def replaceRunMasks {n : Nat} {original : Sequence places states transitions n}
    (run : original.Run) (masks : Fin (n + 1) → Mask transitions)
    (kept : ∀ i edge, edge ∈ run.word i → masks i edge = true) :
    (replaceMasks original masks).Run :=
  ⟨run.before, run.after, run.word, run.source_matches, run.target_matches, run.execution, kept, run.bridgeFires⟩

private def componentMasks (candidate : sequence.ComponentCandidate atIndex)
    (pos : Fin (links + candidate.edges.length + 1)) : Mask transitions :=
  let block := (sequence.candidateSequence atIndex candidate).segment pos
  match SpliceIndices.segmentLocation atIndex pos with
  | .inl _ => block.allowed
  | .inr _ => (sequence.controlGraph atIndex).componentMask block.entry

/-- Build just the requested branch with its component masks. -/
def componentSequence (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1))
    (branch : sequence.ComponentBranch atIndex) : Sequence places states transitions (links + branch.candidate.edges.length) :=
  replaceMasks (sequence.candidateSequence atIndex branch.candidate) (componentMasks branch.candidate)

private def trimRun {branch : sequence.ComponentBranch atIndex}
    (run : (sequence.candidateSequence atIndex branch.candidate).Run) :
    (sequence.componentSequence atIndex branch).Run :=
  replaceRunMasks run (componentMasks branch.candidate) (by
    intro pos edge member
    cases located : SpliceIndices.segmentLocation atIndex pos with
    | inl old => simpa only [componentMasks, located] using run.allowed pos edge member
    | inr inserted =>
        let graph := sequence.controlGraph atIndex
        let block := (sequence.candidateSequence atIndex branch.candidate).segment pos
        have originalPath : graph.Path block.entry (run.word pos) block.exit :=
          PetriControlGraph.path_of_controlRun sequence.net graph.allowed (run.execution pos).1
            (fun other occurs => by
              have kept := run.allowed pos other occurs
              rw [originalMask_interior branch.candidate located] at kept
              exact (Bool.and_eq_true_iff.mp kept).1)
        have confined := PetriControlGraph.Path.restrict graph originalPath (graph.component_refl _)
          (inserted_path_component run located)
        simpa only [componentMasks, located] using
          PetriControlGraph.Path.admitted _ confined edge member)

private def restoreCandidate {branch : sequence.ComponentBranch atIndex}
    (run : (sequence.componentSequence atIndex branch).Run) :
    (sequence.candidateSequence atIndex branch.candidate).Run :=
  replaceRunMasks run (fun i => ((sequence.candidateSequence atIndex branch.candidate).segment i).allowed) (by
    intro pos edge member
    have kept := run.allowed pos edge member
    change componentMasks branch.candidate pos edge = true at kept
    change ((sequence.candidateSequence atIndex branch.candidate).segment pos).allowed edge = true
    cases located : SpliceIndices.segmentLocation atIndex pos with
    | inl old => simpa only [componentMasks, located] using kept
    | inr inserted =>
        simp only [componentMasks, located] at kept
        rw [originalMask_interior branch.candidate located]
        exact (sequence.controlGraph atIndex).componentMask_interior kept)

/-- Every inserted block is strongly connected on its member states.
The checked branch also has both endpoints in that component. -/
theorem component_block_connected (branch : sequence.ComponentBranch atIndex)
    (i : Fin (branch.candidate.edges.length + 1)) :
    let graph := sequence.controlGraph atIndex
    let block := (sequence.componentSequence atIndex branch).segment (SpliceIndices.localSegment atIndex i)
    graph.component block.entry block.exit = true ∧
      ∀ first last, graph.component block.entry first = true → graph.component block.entry last = true →
        (PetriControlGraph.ofNet sequence.net block.allowed).Reachable first last := by
  dsimp only
  have located := SpliceIndices.segmentLocation_local atIndex i
  have declared := (List.all_eq_true.mp branch.endpointsFit) i (List.mem_finRange i)
  constructor
  · change (sequence.controlGraph atIndex).component
      ((sequence.candidateSequence atIndex branch.candidate).segment (SpliceIndices.localSegment atIndex i)).entry
      ((sequence.candidateSequence atIndex branch.candidate).segment (SpliceIndices.localSegment atIndex i)).exit = true
    rw [inserted_segment branch.candidate located]
    exact declared
  · intro first last here there
    simpa only [componentSequence, replaceMasks, componentMasks, located] using
      (sequence.controlGraph atIndex).component_strongly_connected _ here there

namespace Run

theorem component_crossings_lt (run : sequence.Run) (atIndex : Fin (links + 1)) :
    ((run.word atIndex).filter (sequence.controlGraph atIndex).crosses).length < states :=
  (sequence.controlGraph atIndex).crossing_count_lt
    (PetriControlGraph.path_of_controlRun sequence.net (sequence.segment atIndex).allowed
      (run.execution atIndex).1 (run.allowed atIndex))

def decomposeComponents (run : sequence.Run) (atIndex : Fin (links + 1)) :
    (branch : sequence.ComponentBranch atIndex) × (sequence.componentSequence atIndex branch).Run := by
  let split := run.boundedRefinement atIndex (sequence.controlGraph atIndex).crosses
    (run.component_crossings_lt atIndex)
  let branch : sequence.ComponentBranch atIndex := ⟨split.1, endpointsFit_of_run split.2⟩
  exact ⟨branch, trimRun (branch := branch) split.2⟩

theorem decomposeComponents_edges (run : sequence.Run) (atIndex : Fin (links + 1)) :
    (run.decomposeComponents atIndex).1.candidate.edges =
      (run.word atIndex).filter (sequence.controlGraph atIndex).crosses :=
  (run.refineEdges atIndex (sequence.controlGraph atIndex).crosses).order

def rejoinComponents {branch : sequence.ComponentBranch atIndex}
    (run : (sequence.componentSequence atIndex branch).Run) : sequence.Run :=
  (restoreCandidate run).merge branch.candidate.allowed_edges

theorem decomposeComponents_roundTrip (run : sequence.Run) (atIndex : Fin (links + 1)) :
    let split := run.decomposeComponents atIndex
    let rejoined := split.2.rejoinComponents
    rejoined.before = run.before ∧ rejoined.after = run.after ∧ rejoined.word = run.word :=
  run.boundedRefinement_roundTrip atIndex (sequence.controlGraph atIndex).crosses
    (run.component_crossings_lt atIndex)

end Run

theorem component_decomposition_iff (sequence : Sequence places states transitions links)
    (atIndex : Fin (links + 1)) :
    Nonempty sequence.Run ↔ ∃ branch : sequence.ComponentBranch atIndex,
      Nonempty (sequence.componentSequence atIndex branch).Run := by
  constructor
  · rintro ⟨run⟩
    let split := run.decomposeComponents atIndex
    exact ⟨split.1, ⟨split.2⟩⟩
  · rintro ⟨branch, ⟨run⟩⟩
    exact ⟨run.rejoinComponents⟩

end Thesis.Causality.PetriCharacteristic.Sequence
