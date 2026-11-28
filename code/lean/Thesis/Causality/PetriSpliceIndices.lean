import Thesis.Causality.PetriControl

namespace Thesis.Causality.PetriCharacteristic.SpliceIndices

/-!
# Segment and bridge positions after replacing one segment

The replacement has `added + 1` segments and contributes `added` new
bridges. Every original segment before the replacement keeps its index.
Every original segment after it is shifted by `added`. At the replaced
segment, its old incoming bridge meets the first block and its old
outgoing bridge leaves the last block. Both coincide when `added = 0`.
-/

variable {links added : Nat}

def localSegment (atIndex : Fin (links + 1)) (j : Fin (added + 1)) : Fin (links + added + 1) :=
  ⟨atIndex.val + j.val, by have ha := atIndex.isLt; have hj := j.isLt; omega⟩

def localBridge (atIndex : Fin (links + 1)) (j : Fin added) : Fin (links + added) :=
  ⟨atIndex.val + j.val, by have ha := atIndex.isLt; have hj := j.isLt; omega⟩

def before (atIndex i : Fin (links + 1)) (added : Nat) : Fin (links + added + 1) :=
  ⟨if i.val ≤ atIndex.val then i.val else i.val + added,
    by have hi := i.isLt; split <;> omega⟩

def after (atIndex i : Fin (links + 1)) (added : Nat) : Fin (links + added + 1) :=
  ⟨if i.val < atIndex.val then i.val else i.val + added,
    by have hi := i.isLt; split <;> omega⟩

def oldBridge (atIndex : Fin (links + 1)) (j : Fin links) (added : Nat) : Fin (links + added) :=
  ⟨if j.val < atIndex.val then j.val else j.val + added,
    by have hj := j.isLt; split <;> omega⟩

def segmentLocation (atIndex : Fin (links + 1)) (j : Fin (links + added + 1)) :
    Sum (Fin (links + 1)) (Fin (added + 1)) :=
  if earlier : j.val < atIndex.val then .inl ⟨j.val, by have ha := atIndex.isLt; omega⟩
  else if inside : j.val ≤ atIndex.val + added then .inr ⟨j.val - atIndex.val, by omega⟩
  else .inl ⟨j.val - added, by have hj := j.isLt; omega⟩

def bridgeLocation (atIndex : Fin (links + 1)) (j : Fin (links + added)) :
    Sum (Fin links) (Fin added) :=
  if earlier : j.val < atIndex.val then .inl ⟨j.val, by have ha := atIndex.isLt; omega⟩
  else if inside : j.val < atIndex.val + added then .inr ⟨j.val - atIndex.val, by omega⟩
  else .inl ⟨j.val - added, by have hj := j.isLt; omega⟩

theorem earlier (atIndex i : Fin (links + 1)) (different : i ≠ atIndex) :
    i.val < atIndex.val ∨ atIndex.val < i.val := by
  rcases Nat.lt_trichotomy i.val atIndex.val with lt | same | gt
  · exact Or.inl lt
  · exact False.elim (different (Fin.ext same))
  · exact Or.inr gt

@[simp] theorem before_self (atIndex : Fin (links + 1)) (added : Nat) :
    before atIndex atIndex added = localSegment atIndex (0 : Fin (added + 1)) := by
  apply Fin.ext
  simp only [before, if_pos (Nat.le_refl _), localSegment, Fin.val_zero, Nat.add_zero]

@[simp] theorem after_self (atIndex : Fin (links + 1)) (added : Nat) :
    after atIndex atIndex added = localSegment atIndex (Fin.last added) := by
  apply Fin.ext
  simp only [after, if_neg (Nat.lt_irrefl _), localSegment, Fin.val_last]

theorem after_eq_before (atIndex i : Fin (links + 1)) (added : Nat) (different : i ≠ atIndex) :
    after atIndex i added = before atIndex i added := by
  apply Fin.ext
  rcases earlier atIndex i different with lt | gt
  · simp only [before, after, if_pos lt, if_pos (Nat.le_of_lt lt)]
  · simp only [before, after, if_neg (Nat.not_le_of_gt gt), if_neg (Nat.not_lt_of_ge (Nat.le_of_lt gt))]

@[simp] theorem segmentLocation_local (atIndex : Fin (links + 1)) (j : Fin (added + 1)) :
    segmentLocation atIndex (localSegment atIndex j) = .inr j := by
  have hj := j.isLt
  have later : ¬ atIndex.val + j.val < atIndex.val := by omega
  have inside : atIndex.val + j.val ≤ atIndex.val + added := by omega
  simp only [segmentLocation, localSegment, dif_neg later, dif_pos inside]
  congr 1
  exact Fin.ext (by change atIndex.val + j.val - atIndex.val = j.val; omega)

theorem segmentLocation_old (atIndex i : Fin (links + 1)) (added : Nat) (different : i ≠ atIndex) :
    segmentLocation atIndex (before atIndex i added) = .inl i := by
  rcases earlier atIndex i different with lt | gt
  · simp only [segmentLocation, before, if_pos (Nat.le_of_lt lt), dif_pos lt]
  · have later : ¬ i.val + added < atIndex.val := by omega
    have outside : ¬ i.val + added ≤ atIndex.val + added := by omega
    simp only [segmentLocation, before, if_neg (Nat.not_le_of_gt gt), dif_neg later, dif_neg outside]
    congr 1
    exact Fin.ext (by change i.val + added - added = i.val; omega)

@[simp] theorem bridgeLocation_local (atIndex : Fin (links + 1)) (j : Fin added) :
    bridgeLocation atIndex (localBridge atIndex j) = .inr j := by
  have hj := j.isLt
  have later : ¬ atIndex.val + j.val < atIndex.val := by omega
  have inside : atIndex.val + j.val < atIndex.val + added := by omega
  simp only [bridgeLocation, localBridge, dif_neg later, dif_pos inside]
  congr 1
  exact Fin.ext (by change atIndex.val + j.val - atIndex.val = j.val; omega)

@[simp] theorem bridgeLocation_old (atIndex : Fin (links + 1)) (j : Fin links) (added : Nat) :
    bridgeLocation atIndex (oldBridge atIndex j added) = .inl j := by
  by_cases lt : j.val < atIndex.val
  · simp only [bridgeLocation, oldBridge, if_pos lt, dif_pos lt]
  · have later : ¬ j.val + added < atIndex.val := by omega
    have outside : ¬ j.val + added < atIndex.val + added := by omega
    simp only [bridgeLocation, oldBridge, if_neg lt, dif_neg later, dif_neg outside]
    congr 1
    exact Fin.ext (by change j.val + added - added = j.val; omega)

@[simp] theorem local_left (atIndex : Fin (links + 1)) (j : Fin added) :
    (localBridge atIndex j).castSucc = localSegment atIndex j.castSucc := rfl

@[simp] theorem local_right (atIndex : Fin (links + 1)) (j : Fin added) :
    (localBridge atIndex j).succ = localSegment atIndex j.succ := rfl

@[simp] theorem old_left (atIndex : Fin (links + 1)) (j : Fin links) (added : Nat) :
    (oldBridge atIndex j added).castSucc = after atIndex j.castSucc added := rfl

@[simp] theorem old_right (atIndex : Fin (links + 1)) (j : Fin links) (added : Nat) :
    (oldBridge atIndex j added).succ = before atIndex j.succ added := by
  apply Fin.ext
  change (if j.val < atIndex.val then j.val else j.val + added) + 1 =
    if j.val + 1 ≤ atIndex.val then j.val + 1 else j.val + 1 + added
  by_cases earlier : j.val < atIndex.val
  · have fits : j.val + 1 ≤ atIndex.val := earlier
    simp only [if_pos earlier, if_pos fits]
  · have past : ¬ j.val + 1 ≤ atIndex.val := earlier
    simp only [if_neg earlier, if_neg past]
    omega

/-- Every bridge is either an old join or one of the replacement's joins.
The endpoint formulae above then identify both neighboring segments. -/
theorem bridge_cases (atIndex : Fin (links + 1)) (j : Fin (links + added)) :
    (∃ old, j = oldBridge atIndex old added) ∨ (∃ inserted, j = localBridge atIndex inserted) := by
  have hj := j.isLt
  have ha := atIndex.isLt
  by_cases left : j.val < atIndex.val
  · refine Or.inl ⟨⟨j.val, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [oldBridge, if_pos left]
  · by_cases middle : j.val < atIndex.val + added
    · refine Or.inr ⟨⟨j.val - atIndex.val, by omega⟩, ?_⟩
      exact Fin.ext (by change j.val = atIndex.val + (j.val - atIndex.val); omega)
    · refine Or.inl ⟨⟨j.val - added, by omega⟩, ?_⟩
      have right : ¬ j.val - added < atIndex.val := by omega
      apply Fin.ext
      simp only [oldBridge, Fin.val_mk, if_neg right]
      omega

end Thesis.Causality.PetriCharacteristic.SpliceIndices
