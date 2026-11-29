import Thesis.Causality.PetriSegmentRefinement
import Thesis.Causality.PetriSpliceIndices

namespace Thesis.Causality.PetriCharacteristic.Sequence

open PetriNet

/-!
# Splicing a split segment into an existing sequence

The same index maps select the new segments, bridge labels and concrete
run data. Old bridges adjacent to the replaced segment meet its first
or last block as appropriate. These joins require the same actual
markings as before, in addition to preserving their literal edges.
-/

variable {places states transitions links added : Nat}
variable {sequence : Sequence places states transitions links}

private def chooseSegment (atIndex : Fin (links + 1)) (old : Fin (links + 1) → α)
    (replacement : Fin (added + 1) → α) (position : Fin (links + added + 1)) : α :=
  (SpliceIndices.segmentLocation atIndex position).elim old replacement

private theorem choose_local (atIndex : Fin (links + 1)) (old : Fin (links + 1) → α)
    (replacement : Fin (added + 1) → α) (i : Fin (added + 1)) :
    chooseSegment atIndex old replacement (SpliceIndices.localSegment atIndex i) = replacement i := by
  simp only [chooseSegment, SpliceIndices.segmentLocation_local, Sum.elim_inr]

private theorem choose_old (atIndex : Fin (links + 1)) (old : Fin (links + 1) → α)
    (replacement : Fin (added + 1) → α) {i : Fin (links + 1)} (different : i ≠ atIndex) :
    chooseSegment atIndex old replacement (SpliceIndices.before atIndex i added) = old i := by
  simp only [chooseSegment, SpliceIndices.segmentLocation_old _ _ _ different, Sum.elim_inl]

private theorem choose_before (atIndex : Fin (links + 1)) (old : Fin (links + 1) → α)
    (replacement : Fin (added + 1) → α) (boundary : replacement 0 = old atIndex)
    (i : Fin (links + 1)) :
    chooseSegment atIndex old replacement (SpliceIndices.before atIndex i added) = old i := by
  by_cases same : i = atIndex
  · subst i
    rw [SpliceIndices.before_self, choose_local, boundary]
  · exact choose_old _ _ _ same

private theorem choose_after (atIndex : Fin (links + 1)) (old : Fin (links + 1) → α)
    (replacement : Fin (added + 1) → α) (boundary : replacement (Fin.last added) = old atIndex)
    (i : Fin (links + 1)) :
    chooseSegment atIndex old replacement (SpliceIndices.after atIndex i added) = old i := by
  by_cases same : i = atIndex
  · subst i
    rw [SpliceIndices.after_self, choose_local, boundary]
  · rw [SpliceIndices.after_eq_before _ _ _ same]
    exact choose_old _ _ _ same

def refine (sequence : Sequence places states transitions links) (atIndex : Fin (links + 1))
    (selected : Mask transitions) (bridges : List (Fin transitions)) :
    Sequence places states transitions (links + bridges.length) where
  net := sequence.net
  segment := chooseSegment atIndex sequence.segment
    (segmentBlock sequence.net selected (sequence.segment atIndex) bridges)
  bridge := fun j => (SpliceIndices.bridgeLocation atIndex j).elim sequence.bridge bridges.get

variable {atIndex : Fin (links + 1)} {selected : Mask transitions} {bridges : List (Fin transitions)}

/-- Identify a block using the splice's actual position test. -/
theorem segment_of_inserted {pos : Fin (links + bridges.length + 1)}
    {i : Fin (bridges.length + 1)} (located : SpliceIndices.segmentLocation atIndex pos = .inr i) :
    (sequence.refine atIndex selected bridges).segment pos =
      segmentBlock sequence.net selected (sequence.segment atIndex) bridges i := by
  simp only [refine, chooseSegment, located, Sum.elim_inr]

private theorem segment_local (i : Fin (bridges.length + 1)) :
    (sequence.refine atIndex selected bridges).segment (SpliceIndices.localSegment atIndex i) =
      segmentBlock sequence.net selected (sequence.segment atIndex) bridges i :=
  choose_local _ _ _ i

private theorem segment_old {i : Fin (links + 1)} (different : i ≠ atIndex) :
    (sequence.refine atIndex selected bridges).segment (SpliceIndices.before atIndex i bridges.length) =
      sequence.segment i :=
  choose_old _ _ _ different

private theorem bridge_local (j : Fin bridges.length) :
    (sequence.refine atIndex selected bridges).bridge (SpliceIndices.localBridge atIndex j) = bridges.get j := by
  simp only [refine, SpliceIndices.bridgeLocation_local, Sum.elim_inr]

private theorem bridge_old (j : Fin links) :
    (sequence.refine atIndex selected bridges).bridge (SpliceIndices.oldBridge atIndex j bridges.length) =
      sequence.bridge j := by
  simp only [refine, SpliceIndices.bridgeLocation_old, Sum.elim_inl]

private theorem segment_before (i : Fin (links + 1)) :
    let block := (sequence.refine atIndex selected bridges).segment (SpliceIndices.before atIndex i bridges.length)
    block.entry = (sequence.segment i).entry ∧ block.source = (sequence.segment i).source := by
  dsimp only
  by_cases same : i = atIndex
  · subst i
    rw [SpliceIndices.before_self, segment_local]
    exact segmentBlock_first _ _ _ _
  · rw [segment_old same]
    exact ⟨rfl, rfl⟩

private theorem segment_after (i : Fin (links + 1)) :
    let block := (sequence.refine atIndex selected bridges).segment (SpliceIndices.after atIndex i bridges.length)
    block.exit = (sequence.segment i).exit ∧ block.target = (sequence.segment i).target := by
  dsimp only
  by_cases same : i = atIndex
  · subst i
    rw [SpliceIndices.after_self, segment_local]
    exact segmentBlock_last _ _ _ _
  · rw [SpliceIndices.after_eq_before _ _ _ same, segment_old same]
    exact ⟨rfl, rfl⟩

namespace Run

/-- Insert a concrete run of the split segment. The marking equalities
keep the old incoming and outgoing firing guards valid. -/
def splice (old : sequence.Run)
    (blocks : (splitSegment sequence.net selected (sequence.segment atIndex) bridges).Run)
    (startFits : blocks.before 0 = old.before atIndex)
    (finishFits : blocks.after (Fin.last bridges.length) = old.after atIndex) :
    (sequence.refine atIndex selected bridges).Run where
  before := chooseSegment atIndex old.before blocks.before
  after := chooseSegment atIndex old.after blocks.after
  word := chooseSegment atIndex old.word blocks.word
  source_matches := by
    intro i
    cases located : SpliceIndices.segmentLocation atIndex i with
    | inl earlier =>
        simpa only [refine, chooseSegment, located, Sum.elim_inl] using old.source_matches earlier
    | inr inserted =>
        simpa only [refine, splitSegment, chooseSegment, located, Sum.elim_inr] using blocks.source_matches inserted
  target_matches := by
    intro i
    cases located : SpliceIndices.segmentLocation atIndex i with
    | inl earlier =>
        simpa only [refine, chooseSegment, located, Sum.elim_inl] using old.target_matches earlier
    | inr inserted =>
        simpa only [refine, splitSegment, chooseSegment, located, Sum.elim_inr] using blocks.target_matches inserted
  execution := by
    intro i
    cases located : SpliceIndices.segmentLocation atIndex i with
    | inl earlier =>
        simpa only [refine, chooseSegment, located, Sum.elim_inl] using old.execution earlier
    | inr inserted =>
        simpa only [refine, splitSegment, chooseSegment, located, Sum.elim_inr] using blocks.execution inserted
  allowed := by
    intro i edge member
    cases located : SpliceIndices.segmentLocation atIndex i with
    | inl earlier =>
        simp only [chooseSegment, located, Sum.elim_inl] at member
        simpa only [refine, chooseSegment, located, Sum.elim_inl] using old.allowed earlier edge member
    | inr inserted =>
        simp only [chooseSegment, located, Sum.elim_inr] at member
        simpa only [refine, splitSegment, chooseSegment, located, Sum.elim_inr] using blocks.allowed inserted edge member
  bridgeFires := by
    intro j
    rcases SpliceIndices.bridge_cases atIndex j with ⟨original, rfl⟩ | ⟨inserted, rfl⟩
    · rw [SpliceIndices.old_left, SpliceIndices.old_right, bridge_old,
        (segment_after original.castSucc).1, (segment_before original.succ).1,
        choose_after _ _ _ finishFits, choose_before _ _ _ startFits]
      exact old.bridgeFires original
    · rw [SpliceIndices.local_left, SpliceIndices.local_right, bridge_local,
        segment_local, segment_local, choose_local, choose_local]
      exact blocks.bridgeFires inserted

/-- Restrict a refined witness to the consecutive inserted blocks. -/
def insertedRun (run : (sequence.refine atIndex selected bridges).Run) :
    (splitSegment sequence.net selected (sequence.segment atIndex) bridges).Run where
  before := fun i => run.before (SpliceIndices.localSegment atIndex i)
  after := fun i => run.after (SpliceIndices.localSegment atIndex i)
  word := fun i => run.word (SpliceIndices.localSegment atIndex i)
  source_matches := by
    intro i
    have fits := run.source_matches (SpliceIndices.localSegment atIndex i)
    rw [segment_local] at fits
    exact fits
  target_matches := by
    intro i
    have fits := run.target_matches (SpliceIndices.localSegment atIndex i)
    rw [segment_local] at fits
    exact fits
  execution := by
    intro i
    have valid := run.execution (SpliceIndices.localSegment atIndex i)
    rw [segment_local] at valid
    exact valid
  allowed := by
    intro i edge member
    have fits := run.allowed (SpliceIndices.localSegment atIndex i) edge member
    rw [segment_local] at fits
    exact fits
  bridgeFires := by
    intro j
    have fired := run.bridgeFires (SpliceIndices.localBridge atIndex j)
    rw [SpliceIndices.local_left, SpliceIndices.local_right, bridge_local, segment_local, segment_local] at fired
    exact fired

private def mergedWord (run : (sequence.refine atIndex selected bridges).Run)
    (i : Fin (links + 1)) : List (Fin transitions) :=
  if i = atIndex then joinWords bridges run.insertedRun.word
  else run.word (SpliceIndices.before atIndex i bridges.length)

/-- Undo refinement by joining its actual blocks and copying the
surrounding segments. Each inserted bridge was an allowed original edge. -/
def merge (run : (sequence.refine atIndex selected bridges).Run)
    (admitted : ∀ edge ∈ bridges, (sequence.segment atIndex).allowed edge = true) : sequence.Run where
  before := fun i => run.before (SpliceIndices.before atIndex i bridges.length)
  after := fun i => run.after (SpliceIndices.after atIndex i bridges.length)
  word := run.mergedWord
  source_matches := by
    intro i
    have fits := run.source_matches (SpliceIndices.before atIndex i bridges.length)
    rw [(segment_before i).2] at fits
    exact fits
  target_matches := by
    intro i
    have fits := run.target_matches (SpliceIndices.after atIndex i bridges.length)
    rw [(segment_after i).2] at fits
    exact fits
  execution := by
    intro i
    by_cases same : i = atIndex
    · subst i
      have joined := (rejoinSegment run.insertedRun admitted).execution
      rw [SpliceIndices.before_self, SpliceIndices.after_self]
      simpa only [rejoinSegment, insertedRun, mergedWord, if_pos rfl] using joined
    · have valid := run.execution (SpliceIndices.before atIndex i bridges.length)
      rw [segment_old same] at valid
      rw [SpliceIndices.after_eq_before _ _ _ same]
      simpa only [mergedWord, if_neg same] using valid
  allowed := by
    intro i edge member
    by_cases same : i = atIndex
    · subst i
      exact (rejoinSegment run.insertedRun admitted).allowed edge (by
        change edge ∈ joinWords bridges run.insertedRun.word
        simpa only [mergedWord, if_pos rfl, if_true] using member)
    · simp only [mergedWord, if_neg same] at member
      have allowed := run.allowed (SpliceIndices.before atIndex i bridges.length) edge member
      rw [segment_old same] at allowed
      exact allowed
  bridgeFires := by
    intro j
    have fired := run.bridgeFires (SpliceIndices.oldBridge atIndex j bridges.length)
    rw [SpliceIndices.old_left, SpliceIndices.old_right, bridge_old,
      (segment_after j.castSucc).1, (segment_before j.succ).1] at fired
    exact fired

/-- Splicing and recombining recover every original run datum when the
inserted blocks join to its literal word. -/
theorem merge_splice (old : sequence.Run)
    (blocks : (splitSegment sequence.net selected (sequence.segment atIndex) bridges).Run)
    (startFits : blocks.before 0 = old.before atIndex)
    (finishFits : blocks.after (Fin.last bridges.length) = old.after atIndex)
    (sameWord : joinWords bridges blocks.word = old.word atIndex)
    (admitted : ∀ edge ∈ bridges, (sequence.segment atIndex).allowed edge = true) :
    let recovered := (old.splice blocks startFits finishFits).merge admitted
    recovered.before = old.before ∧ recovered.after = old.after ∧ recovered.word = old.word := by
  dsimp only
  refine ⟨funext (choose_before _ _ _ startFits), funext (choose_after _ _ _ finishFits), ?_⟩
  funext i
  by_cases same : i = atIndex
  · subst i
    have blocksSame : (old.splice blocks startFits finishFits).insertedRun.word = blocks.word :=
      funext (choose_local _ _ _)
    simp only [merge, mergedWord, if_true, blocksSame, sameWord]
  · simpa only [merge, mergedWord, if_neg same, splice] using
      (choose_old _ old.word blocks.word same)

end Run
end Thesis.Causality.PetriCharacteristic.Sequence
