import Thesis.Probability.Distros.SharedSeedDominantTransfer

/-!
# Directed transfer accounts on the joint proposal record

Each accepted proposal that differs from its modal readout leaves one
cell and enters one other cell. A rejected proposal is charged only
to its source. Exact balances on this common joint record retain the
sign of each change. In particular the sum of incoming masses and the
sum of outgoing masses are the same before any conditioning.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance directedTransferWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def transferEvent : Event (Z × Word n) :=
  fun pair => code.accept pair.2 && decide (pair.2 ≠ code.modal model pair.1)

private def acceptedReadout (word : Word n) : Word n :=
  if code.accept word then word else code.defaultWord

private theorem acceptedReadout_in (word : Word n) : code.acceptedReadout word ∈ code.grid.cells := by
  cases h : code.accept word
  · simpa only [acceptedReadout, h, Bool.false_eq_true, if_false] using code.defaultWord_in
  · simpa only [acceptedReadout, h, if_true] using (code.accepts_iff word).mp h

/-- Outgoing accepted probability from a specified modal cell. -/
def transferFrom (word : Word n) : QProb :=
  model.tagged.probVal (fibreEvent (code.modal model ∘ Prod.fst) (code.transferEvent model) word)

/-- Incoming accepted probability at a specified observed cell. The
readout for rejected words is immaterial because the transfer event
excludes them. -/
def transferTo (word : Word n) : QProb :=
  model.tagged.probVal (fibreEvent (code.acceptedReadout ∘ Prod.snd) (code.transferEvent model) word)

theorem transferFrom_sum :
    QProb.Equiv (QProb.listSum (code.grid.cells.map (code.transferFrom model))) (code.transfer model) :=
  QProb.equiv_symm (model.tagged.probVal_equiv_listSum_covered_fibres (code.modal model ∘ Prod.fst)
    (code.transferEvent model) code.grid.cells code.grid.distinct (fun pair => code.modal_in model pair.1))

theorem transferTo_sum :
    QProb.Equiv (QProb.listSum (code.grid.cells.map (code.transferTo model))) (code.transfer model) :=
  QProb.equiv_symm (model.tagged.probVal_equiv_listSum_covered_fibres (code.acceptedReadout ∘ Prod.snd)
    (code.transferEvent model) code.grid.cells code.grid.distinct (fun pair => code.acceptedReadout_in pair.2))

theorem transferFrom_le (word : Word n) :
    QProb.LE (code.transferFrom model word) (code.transfer model) :=
  model.tagged.probVal_mono _ _ (fun _ h => (Bool.and_eq_true_iff.mp h).2)

theorem transferTo_le (word : Word n) :
    QProb.LE (code.transferTo model word) (code.transfer model) :=
  model.tagged.probVal_mono _ _ (fun _ h => (Bool.and_eq_true_iff.mp h).2)

/-- The modal cell plus incoming transfer equals the uniform accepted
baseline plus its rejected mass and outgoing transfer. All four
terms can be zero. No conditional has been formed on a transfer event. -/
theorem modal_balance {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (listed : word ∈ code.grid.cells) :
    QProb.Equiv (QProb.add (code.modalMass model word) (code.transferTo model word))
      (QProb.add (QProb.add (code.baseline model) (code.rejectionAt model word)) (code.transferFrom model word)) := by
  let R := model.tagged
  let read : Event (Z × Word n) := fun pair => singletonEvent word (code.modal model pair.1)
  let seen : Event (Z × Word n) := fun pair => singletonEvent word pair.2
  let accept : Event (Z × Word n) := fun pair => code.accept pair.2
  let keep := inter read accept
  let reject := inter read (complement accept)
  let good := inter seen accept
  let stay := inter keep seen
  let outgoing := inter keep (complement seen)
  let incoming := inter good (complement read)
  have cut {A : Type u} (p q : Event A) :
      union (inter p q) (inter p (complement q)) = p := by
    funext a
    cases l : p a <;> cases r : q a <;> simp [union, inter, complement, l, r]
  have separated {A : Type u} (p q : Event A) : disjoint (inter p q) (inter p (complement q)) := by
    intro a first second
    have yes := (Bool.and_eq_true_iff.mp first).2
    have no := (Bool.and_eq_true_iff.mp second).2
    change (!(q a)) = true at no
    rw [yes] at no
    cases no
  have above := R.probVal_union_disjoint keep reject (separated read accept)
  rw [cut read accept] at above
  have out := R.probVal_union_disjoint stay outgoing (separated keep seen)
  rw [cut keep seen] at out
  have common : inter good read = stay := by
    funext a
    cases l : read a <;> cases r : seen a <;> cases s : accept a <;> simp [inter, good, stay, keep, l, r, s]
  have into := R.probVal_union_disjoint (inter good read) incoming (separated good read)
  rw [cut good read, common] at into
  have actual : QProb.Equiv (code.modalMass model word) (R.probVal read) :=
    QProb.equiv_trans (model.seed.record.map_probVal (code.modal model) (singletonEvent word))
      (QProb.equiv_symm (model.tagged_seed_marginal (singletonEvent word ∘ code.modal model)))
  have goodEq : good = seen := by
    funext a
    by_cases same : a.2 = word
    · have passed := (code.accepts_iff word).mpr listed
      simp only [good, seen, inter, accept, same, passed, Bool.and_true]
    · simp only [good, seen, inter, singletonEvent, decide_eq_false same, Bool.false_and]
  have target : QProb.Equiv (code.baseline model) (R.probVal good) := by
    rw [goodEq]
    exact QProb.equiv_symm (QProb.equiv_trans (model.tagged_output (singletonEvent word))
      (code.proposal_accepted_mass model fit word listed))
  have fromEq : outgoing = fibreEvent (code.modal model ∘ Prod.fst) (code.transferEvent model) word := by
    funext pair
    by_cases sameReadout : code.modal model pair.1 = word
    · simp [outgoing, keep, read, accept, seen, inter, complement, singletonEvent,
        fibreEvent, transferEvent, Function.comp_apply, sameReadout]
    · simp [outgoing, keep, read, inter, singletonEvent, fibreEvent, sameReadout, Function.comp_apply]
  have toEq : incoming = fibreEvent (code.acceptedReadout ∘ Prod.snd) (code.transferEvent model) word := by
    funext pair
    cases passed : code.accept pair.2
    · simp [incoming, good, inter, accept, transferEvent, fibreEvent, passed]
    · by_cases seenHere : pair.2 = word
      · have retained := (code.accepts_iff word).mpr listed
        by_cases readHere : code.modal model pair.1 = word
        · simp [incoming, good, read, seen, inter, accept, complement, acceptedReadout,
            singletonEvent, transferEvent, fibreEvent, Function.comp_apply, seenHere, retained, readHere]
        · simp [incoming, good, read, seen, inter, accept, complement, acceptedReadout,
            singletonEvent, transferEvent, fibreEvent, Function.comp_apply, seenHere, retained, readHere,
            Ne.symm readHere]
      · simp [incoming, good, seen, inter, accept, singletonEvent, transferEvent, fibreEvent,
          acceptedReadout, Function.comp_apply, passed, seenHere]
  let r := code.rejectionAt model word
  let o := code.transferFrom model word
  let i := code.transferTo model word
  let both := R.probVal stay
  have incomingMass : QProb.Equiv (code.baseline model) (QProb.add both i) := by
    rw [toEq] at into
    exact QProb.equiv_trans target into
  have outgoingMass : QProb.Equiv (code.modalMass model word) (QProb.add (QProb.add both o) r) := by
    rw [fromEq] at out
    exact QProb.equiv_trans actual (QProb.equiv_trans above (QProb.add_congr out (QProb.equiv_refl _)))
  have exchange (x y z : QProb) : QProb.Equiv (QProb.add (QProb.add x y) z) (QProb.add (QProb.add x z) y) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_comm _ _))
      (QProb.equiv_symm (QProb.add_assoc _ _ _)))
  have reorder : QProb.Equiv (QProb.add (QProb.add (QProb.add both o) r) i)
      (QProb.add (QProb.add (QProb.add both i) r) o) :=
    QProb.equiv_trans (exchange _ _ _) (QProb.equiv_trans (QProb.add_congr (exchange _ _ _) (QProb.equiv_refl _))
      (exchange _ _ _))
  exact QProb.equiv_trans (QProb.add_congr outgoingMass (QProb.equiv_refl _)) (QProb.equiv_trans reorder
    (QProb.add_congr (QProb.add_congr (QProb.equiv_symm incomingMass) (QProb.equiv_refl _)) (QProb.equiv_refl _)))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
