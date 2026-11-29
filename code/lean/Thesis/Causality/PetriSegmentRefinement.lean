import Thesis.Causality.PetriEdgeSplit
import Thesis.Causality.PetriCharacteristicAnalysis

namespace Thesis.Causality.PetriCharacteristic

open PetriNet PetriEdgeSplit

/-!
# Replacing one segment by blocks separated by selected edges

The list of proposed bridges determines the control endpoints of every
block. The first and last counter constraints come from the original
segment. Internal counter constraints are free and are linked by actual
bridge firings. A single block preserves both original endpoint
constraints when there are no bridges.
-/

variable {places states transitions : Nat}

abbrev Mask (transitions : Nat) := Fin transitions → Bool

private def freeMarking : PartialMarking places := fun _ => none

structure SegmentRun (net : ControlledPetriNet places states transitions)
    (segment : Segment places states transitions) where
  before : Marking places
  after : Marking places
  word : List (Fin transitions)
  source_matches : segment.source.Matches before
  target_matches : segment.target.Matches after
  execution : net.Execution segment.entry before word segment.exit after
  allowed : ∀ edge ∈ word, segment.allowed edge = true

private def leftBlock (net : ControlledPetriNet places states transitions) (selected : Mask transitions)
    (segment : Segment places states transitions) (edge : Fin transitions) :
    Segment places states transitions :=
  { segment with
    exit := net.source edge
    target := freeMarking
    allowed := fun actual => segment.allowed actual && !selected actual }

private def remainingSegment (net : ControlledPetriNet places states transitions)
    (segment : Segment places states transitions) (edge : Fin transitions) :
    Segment places states transitions :=
  { segment with entry := net.target edge, source := freeMarking }

def segmentBlock (net : ControlledPetriNet places states transitions) (selected : Mask transitions)
    (segment : Segment places states transitions) :
    (bridges : List (Fin transitions)) → Fin (bridges.length + 1) → Segment places states transitions
  | [], _ => { segment with allowed := fun edge => segment.allowed edge && !selected edge }
  | edge :: tail, i => Fin.cases (leftBlock net selected segment edge)
      (segmentBlock net selected (remainingSegment net segment edge) tail) i

def splitSegment (net : ControlledPetriNet places states transitions) (selected : Mask transitions)
    (segment : Segment places states transitions) (bridges : List (Fin transitions)) :
    Sequence places states transitions bridges.length :=
  ⟨net, segmentBlock net selected segment bridges, bridges.get⟩

theorem segmentBlock_first (net : ControlledPetriNet places states transitions) (selected : Mask transitions)
    (segment : Segment places states transitions) (bridges : List (Fin transitions)) :
    (segmentBlock net selected segment bridges 0).entry = segment.entry ∧
      (segmentBlock net selected segment bridges 0).source = segment.source := by
  cases bridges <;> exact ⟨rfl, rfl⟩

theorem segmentBlock_last (net : ControlledPetriNet places states transitions) (selected : Mask transitions)
    (segment : Segment places states transitions) (bridges : List (Fin transitions)) :
    (segmentBlock net selected segment bridges (Fin.last bridges.length)).exit = segment.exit ∧
      (segmentBlock net selected segment bridges (Fin.last bridges.length)).target = segment.target := by
  induction bridges generalizing segment with
  | nil => exact ⟨rfl, rfl⟩
  | cons edge rest ih => exact ih (remainingSegment net segment edge)

/-- Each inserted block removes exactly the selected edge labels from
the original mask. Its entry and exit constraints are handled separately. -/
theorem segmentBlock_allowed (net : ControlledPetriNet places states transitions) (selected : Mask transitions)
    (segment : Segment places states transitions) (bridges : List (Fin transitions))
    (i : Fin (bridges.length + 1)) (edge : Fin transitions) :
    (segmentBlock net selected segment bridges i).allowed edge = (segment.allowed edge && !selected edge) := by
  induction bridges generalizing segment with
  | nil => rfl
  | cons bridge tail ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact ih (remainingSegment net segment bridge) j

/-- Interleave the supplied blocks with their literal bridge labels. -/
def joinWords : (bridges : List (Fin transitions)) →
    (Fin (bridges.length + 1) → List (Fin transitions)) → List (Fin transitions)
  | [], words => words 0
  | edge :: tail, words => words 0 ++ edge :: joinWords tail (fun i => words i.succ)

private theorem joinWords_allowed (allowed : Mask transitions)
    (bridges : List (Fin transitions)) (words : Fin (bridges.length + 1) → List (Fin transitions))
    (blocks : ∀ i edge, edge ∈ words i → allowed edge = true)
    (joins : ∀ edge ∈ bridges, allowed edge = true) :
    ∀ edge ∈ joinWords bridges words, allowed edge = true := by
  induction bridges with
  | nil => exact blocks 0
  | cons edge tail ih =>
      intro other member
      change other ∈ words 0 ++ edge :: joinWords tail (fun i => words i.succ) at member
      rcases List.mem_append.mp member with initial | more
      · exact blocks 0 other initial
      · rcases List.mem_cons.mp more with rfl | later
        · exact joins other (List.Mem.head _)
        · exact ih _ (fun i => blocks i.succ) (fun e h => joins e (List.Mem.tail _ h)) other later

private theorem joinedRun {net : ControlledPetriNet places states transitions}
    {selected : Mask transitions} (segment : Segment places states transitions)
    (bridges : List (Fin transitions)) (run : (splitSegment net selected segment bridges).Run) :
    net.Execution segment.entry (run.before 0) (joinWords bridges run.word)
      segment.exit (run.after (Fin.last bridges.length)) := by
  induction bridges generalizing segment with
  | nil => exact run.execution 0
  | cons edge tail ih =>
      let next := remainingSegment net segment edge
      let rest : (splitSegment net selected next tail).Run := {
        before := fun i => run.before i.succ
        after := fun i => run.after i.succ
        word := fun i => run.word i.succ
        source_matches := fun i => run.source_matches i.succ
        target_matches := fun i => run.target_matches i.succ
        execution := fun i => run.execution i.succ
        allowed := fun i => run.allowed i.succ
        bridgeFires := fun j => run.bridgeFires j.succ }
      have fired : net.Fires (net.source edge) (run.after 0) edge
          (net.target edge) (run.before (Fin.succ 0)) := by
        have atJoin := run.bridgeFires (0 : Fin (edge :: tail).length)
        have entry := (segmentBlock_first net selected next tail).1
        change net.Fires (net.source edge) (run.after 0) edge
          (segmentBlock net selected next tail 0).entry (run.before (Fin.succ 0)) at atJoin
        rw [entry] at atJoin
        exact atJoin
      have bridge : net.Execution (net.source edge) (run.after 0) [edge]
          (net.target edge) (run.before (Fin.succ 0)) :=
        ⟨(net.controlRun_cons_iff _ _ _ _).mpr ⟨rfl, rfl⟩, .cons fired.2.2 (.nil _)⟩
      exact (run.execution 0).append (bridge.append (ih next rest))

def rejoinSegment {net : ControlledPetriNet places states transitions}
    {selected : Mask transitions} {segment : Segment places states transitions}
    {bridges : List (Fin transitions)} (run : (splitSegment net selected segment bridges).Run)
    (joins : ∀ edge ∈ bridges, segment.allowed edge = true) : SegmentRun net segment where
  before := run.before 0
  after := run.after (Fin.last bridges.length)
  word := joinWords bridges run.word
  source_matches := by
    have fits := run.source_matches 0
    change (segmentBlock net selected segment bridges 0).source.Matches _ at fits
    rw [(segmentBlock_first net selected segment bridges).2] at fits
    exact fits
  target_matches := by
    have fits := run.target_matches (Fin.last bridges.length)
    change (segmentBlock net selected segment bridges (Fin.last bridges.length)).target.Matches _ at fits
    rw [(segmentBlock_last net selected segment bridges).2] at fits
    exact fits
  execution := joinedRun segment bridges run
  allowed := joinWords_allowed segment.allowed bridges run.word (by
    intro i edge member
    have allowed := run.allowed i edge member
    change (segmentBlock net selected segment bridges i).allowed edge = true at allowed
    rw [segmentBlock_allowed] at allowed
    exact (Bool.and_eq_true_iff.mp allowed).1) joins

private theorem blockAdmission {allowed selected : Bool} (admitted : allowed = true)
    (avoided : selected = false) : (allowed && !selected) = true := by
  rw [admitted, avoided]
  rfl

/-- Convert a cut trace into a run of the refined sequence, retaining the
literal joined word and both concrete outer markings. -/
def splitTrace {net : ControlledPetriNet places states transitions} {selected : Mask transitions}
    {start finish : Fin states} {before after : Marking places} {word : List (Fin transitions)}
    (trace : Split net selected start before word finish after) :
    (segment : Segment places states transitions) → segment.entry = start → segment.exit = finish →
    segment.source.Matches before → segment.target.Matches after →
    (∀ edge ∈ word, segment.allowed edge = true) →
    {run : (splitSegment net selected segment trace.bridges).Run //
      run.before 0 = before ∧ run.after (Fin.last trace.bridges.length) = after ∧
        joinWords trace.bridges run.word = word} :=
  match trace with
  | .last executed avoids => fun segment entry exit sourceFits targetFits permitted =>
      ⟨{
        before := fun _ => before
        after := fun _ => after
        word := fun _ => word
        source_matches := fun _ => sourceFits
        target_matches := fun _ => targetFits
        execution := fun _ => entry.symm ▸ exit.symm ▸ executed
        allowed := fun _ edge member => blockAdmission (permitted edge member) (avoids edge member)
        bridgeFires := fun i => Fin.elim0 i }, rfl, rfl, rfl⟩
  | .next (edge := edge) (block := block) (tail := tail) left _ executed avoids _ fired rest =>
    fun segment entry exit sourceFits targetFits permitted => by
      let next := remainingSegment net segment edge
      let suffix := splitTrace rest next rfl exit (fun _ => True.intro) targetFits
        (fun other member => permitted other (List.mem_append_right _ (List.Mem.tail _ member)))
      let result : (splitSegment net selected segment (edge :: rest.bridges)).Run := {
        before := Fin.cases before suffix.val.before
        after := Fin.cases left suffix.val.after
        word := Fin.cases block suffix.val.word
        source_matches := fun i => Fin.cases sourceFits (fun j => suffix.val.source_matches j) i
        target_matches := fun i => Fin.cases (fun _ => True.intro) (fun j => suffix.val.target_matches j) i
        execution := fun i => Fin.cases (entry.symm ▸ executed) (fun j => suffix.val.execution j) i
        allowed := fun i => Fin.cases (fun other member =>
          blockAdmission (permitted other (List.mem_append_left _ member)) (avoids other member))
          (fun j => suffix.val.allowed j) i
        bridgeFires := fun j => Fin.cases (by
          change net.Fires (net.source edge) left edge
            (segmentBlock net selected next rest.bridges 0).entry (suffix.val.before 0)
          rw [(segmentBlock_first net selected next rest.bridges).1, suffix.property.1]
          exact ⟨rfl, rfl, fired⟩) (fun k => suffix.val.bridgeFires k) j }
      exact ⟨result, rfl, suffix.property.2.1, by
        change block ++ edge :: joinWords rest.bridges suffix.val.word = block ++ edge :: tail
        rw [suffix.property.2.2]⟩
termination_by structural trace

end Thesis.Causality.PetriCharacteristic
