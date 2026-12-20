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

/-- An accepted output that differs from its seed's modal word. -/
def transferEvent : Event (Z × Word n) :=
  fun pair => code.accept pair.2 && decide (pair.2 ≠ code.modal model pair.1)

/-- Total projection into the accepted grid for taking transfer fibres. -/
def acceptedReadout (word : Word n) : Word n :=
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

/-- The modal cell plus incoming transfer equals the actual accepted
singleton mass plus its rejected mass and outgoing transfer. This is
pure mass accounting on the joint proposal record. -/
theorem modal_balance_actual (word : Word n) (listed : word ∈ code.grid.cells) :
    QProb.Equiv (QProb.add (code.modalMass model word) (code.transferTo model word))
      (QProb.add (QProb.add (model.proposal.probVal (singletonEvent word)) (code.rejectionAt model word))
        (code.transferFrom model word)) := by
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
  have target : QProb.Equiv (model.proposal.probVal (singletonEvent word)) (R.probVal good) := by
    rw [goodEq]
    exact QProb.equiv_symm (model.tagged_output (singletonEvent word))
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
  have incomingMass : QProb.Equiv (model.proposal.probVal (singletonEvent word)) (QProb.add both i) := by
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

/-- For a uniform accepted law, the actual singleton mass in the
transfer balance is the common baseline. -/
theorem modal_balance {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (listed : word ∈ code.grid.cells) :
    QProb.Equiv (QProb.add (code.modalMass model word) (code.transferTo model word))
      (QProb.add (QProb.add (code.baseline model) (code.rejectionAt model word)) (code.transferFrom model word)) :=
  QProb.equiv_trans (code.modal_balance_actual model word listed)
    (QProb.add_congr (QProb.add_congr (code.proposal_accepted_mass model fit word listed) (QProb.equiv_refl _))
      (QProb.equiv_refl _))

private theorem seed_event_sum (event : Event Z) :
    QProb.Equiv (QProb.listSum (model.grid.cells.map (fun z => if event z then model.seed.pmf z else QProb.zero)))
      (model.seed.record.probVal event) := by
  let W := model.seed.pmf
  let atom := fun z => QProb.mul (W z) ((model.component z).probVal (fun _ => event z))
  refine QProb.equiv_trans (QProb.listSum_map_congr model.grid.cells _ atom (fun z => ?_)) ?_
  · cases h : event z
    · have zero := QProb.mul_congr (QProb.equiv_refl (W z)) (model.component z).probVal_false
      have empty : QProb.Equiv (QProb.mul (W z) ((model.component z).probVal (fun _ => false))) QProb.zero := QProb.equiv_trans zero (by simp [QProb.Equiv, QProb.mul, QProb.zero])
      simpa only [atom, h, Bool.false_eq_true, if_false] using QProb.equiv_symm empty
    · have full := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (W z))
        (model.component z).normalization) (QProb.mul_one _)
      simpa only [atom, h, if_true] using QProb.equiv_symm full
  · exact QProb.equiv_trans (QProb.equiv_symm (model.tagged_event (fun pair => event pair.1)))
      (model.tagged_seed_marginal event)

/-- A finite sum over a list of distinct labels with one occupied cell. -/
theorem selected_seed_sum (cells : List Z) (distinct : cells.Nodup) (z : Z)
    (listed : z ∈ cells) (value : QProb) :
    QProb.Equiv (QProb.listSum (cells.map fun k => if k = z then value else QProb.zero)) value := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  rw [QProb.toSignedRatio_listSum, List.map_map]
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr cells _
    (fun k => if k = z then value.toSignedRatio else SignedRatio.zero) (fun k => ?_))
    (SignedRatio.listSum_list_select cells z (fun _ => value.toSignedRatio) distinct listed)
  by_cases same : k = z
  · simp only [Function.comp_apply, if_pos same]; exact SignedRatio.equiv_refl _
  · simp only [Function.comp_apply, if_neg same, QProb.toSignedRatio_zero]; exact SignedRatio.equiv_refl _

/-- All outgoing transfer from a cell comes from its dominant seed
or from the total mass outside the dominant labels. No other seed
can be counted as dominant in this cell. -/
theorem transferFrom_le_dominant (word : Word n) (z : Z)
    (listed : z ∈ model.grid.cells)
    (selected : model.seed.dominantLabel (code.modal model) model.grid word = some z) :
    QProb.LE (code.transferFrom model word)
      (QProb.add (code.outsideMass model)
        (QProb.mul (model.seed.pmf z) ((model.component z).probVal (fun w => code.accept w && decide (w ≠ word))))) := by
  let f := code.modal model
  let W := model.seed.pmf
  let N := model.seed.nondominant f model.grid
  let F := fibreEvent (f ∘ Prod.fst) (code.transferEvent model) word
  let off : Event (Word n) := fun w => code.accept w && decide (w ≠ word)
  let value := QProb.mul (W z) ((model.component z).probVal off)
  let major := fun k : Z => if k = z then value else QProb.zero
  let minor := fun k : Z => if N k then W k else QProb.zero
  have point (k : Z) (_ : k ∈ model.grid.cells) :
      QProb.LE (QProb.mul (W k) ((model.component k).probVal (fun w => F (k,w))))
        (QProb.add (minor k) (major k)) := by
    by_cases included : f k = word
    · have exactEvent : (fun w => F (k,w)) = off := by
        funext w
        simp only [F, f, fibreEvent, transferEvent, Function.comp_apply, included, decide_true, Bool.true_and, off]
      rw [exactEvent]
      by_cases same : k = z
      · subst k
        simpa [major] using QProb.le_add_right value (minor z)
      · have drop : N k = true := by
          have narrowed : model.seed.dominantLabel f model.grid (f k) ≠ some k := by
            rw [included, selected]
            exact fun bad => same (Option.some.inj bad).symm
          exact decide_eq_true narrowed
        have small : QProb.LE (QProb.mul (W k) ((model.component k).probVal off)) (W k) :=
          QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) ((model.component k).probVal_le_one _))
        exact QProb.le_trans small (by rw [show minor k = W k from if_pos drop]; exact QProb.le_add_left _ _)
    · have empty : (fun w => F (k,w)) = (fun _ => false) := by
        funext w
        change (decide (f k = word) && code.transferEvent model (k, w)) = false
        rw [decide_eq_false included, Bool.false_and]
      rw [empty]
      have zero : QProb.Equiv (QProb.mul (W k) ((model.component k).probVal (fun _ => false))) QProb.zero :=
        QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (W k)) (model.component k).probVal_false)
        (by simp [QProb.Equiv, QProb.mul, QProb.zero])
      exact QProb.le_congr (QProb.equiv_symm zero) (QProb.equiv_refl _) (QProb.zero_le _)
  have terms := QProb.listSum_map_mono model.grid.cells _ _ point
  have both := QProb.equiv_trans (QProb.listSum_map_add model.grid.cells minor major)
    (QProb.add_congr (seed_event_sum model N) (selected_seed_sum model.grid.cells model.grid.distinct z listed value))
  exact QProb.le_congr (QProb.equiv_symm (model.tagged_event F)) both terms

/-- Actual unconditional accepted transfer from one modal word to
one observed word, optionally restricted to a set of seed labels.
The original event already excludes diagonal moves and rejected
outputs. Including the seed event lets dominant and nondominant
transfers be charged once across the whole ledger. -/
def directedTransfer (seedEvent : Event Z) (source destination : Word n) : QProb :=
  model.tagged.probVal (fibreEvent (code.modal model ∘ Prod.fst)
    (fibreEvent (code.acceptedReadout ∘ Prod.snd)
      (fun p => seedEvent p.1 && code.transferEvent model p) destination) source)

private theorem fibreEvent_exchange {A : Type u} {B : Type v} {C : Type w} [DecidableEq B] [DecidableEq C]
    (first : A → B) (second : A → C) (event : Event A) (b : B) (c : C) :
    fibreEvent first (fibreEvent second event c) b = fibreEvent second (fibreEvent first event b) c := by
  funext a
  change (decide (first a = b) && (decide (second a = c) && event a)) =
    (decide (second a = c) && (decide (first a = b) && event a))
  cases decide (first a = b) <;> cases decide (second a = c) <;> rfl

/-- Summing the sources of a destination preserves exactly its
incoming transfer on the declared seed event. -/
theorem directedTransfer_sum_sources (seedEvent : Event Z) (destination : Word n) :
    QProb.Equiv (QProb.listSum (code.grid.cells.map (fun source => code.directedTransfer model seedEvent source destination)))
      (model.tagged.probVal (fibreEvent (code.acceptedReadout ∘ Prod.snd)
        (fun p => seedEvent p.1 && code.transferEvent model p) destination)) :=
  QProb.equiv_symm (model.tagged.probVal_equiv_listSum_covered_fibres (code.modal model ∘ Prod.fst)
    (fibreEvent (code.acceptedReadout ∘ Prod.snd) (fun p => seedEvent p.1 && code.transferEvent model p) destination)
    code.grid.cells code.grid.distinct (fun pair => code.modal_in model pair.1))

/-- Summing the destinations of a source preserves exactly its
outgoing transfer on the declared seed event. -/
theorem directedTransfer_sum_destinations (seedEvent : Event Z) (source : Word n) :
    QProb.Equiv (QProb.listSum (code.grid.cells.map (code.directedTransfer model seedEvent source)))
      (model.tagged.probVal (fibreEvent (code.modal model ∘ Prod.fst)
        (fun p => seedEvent p.1 && code.transferEvent model p) source)) := by
  let f := code.modal model ∘ (Prod.fst : Z × Word n → Z)
  let g := code.acceptedReadout ∘ (Prod.snd : Z × Word n → Word n)
  let e := fun p : Z × Word n => seedEvent p.1 && code.transferEvent model p
  refine QProb.equiv_trans (QProb.listSum_map_congr code.grid.cells _
    (fun destination => model.tagged.probVal (fibreEvent g (fibreEvent f e source) destination)) ?_) ?_
  · intro destination
    unfold directedTransfer
    rw [fibreEvent_exchange f g e source destination]
    exact QProb.equiv_refl _
  · exact QProb.equiv_symm (model.tagged.probVal_equiv_listSum_covered_fibres g (fibreEvent f e source)
      code.grid.cells code.grid.distinct (fun pair => code.acceptedReadout_in pair.2))

/-- The diagonal of the accepted transfer ledger is zero. -/
theorem directedTransfer_diagonal (seedEvent : Event Z) (word : Word n) :
    QProb.Equiv (code.directedTransfer model seedEvent word word) QProb.zero := by
  unfold directedTransfer
  refine QProb.equiv_trans (model.tagged.probVal_congr
    (fibreEvent _ (fibreEvent _ _ word) word) (fun _ => false) ?_) model.tagged.probVal_false
  intro pair
  apply Bool.eq_false_iff.mpr
  intro hit
  have source := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
  have inner := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2
  have dest := of_decide_eq_true inner.1
  have moves := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inner.2).2
  have accepted : code.accept pair.2 = true := moves.1
  have diff : pair.2 ≠ code.modal model pair.1 := of_decide_eq_true moves.2
  change code.acceptedReadout pair.2 = word at dest
  simp only [acceptedReadout,accepted,if_true] at dest
  exact diff (dest.trans source.symm)

/-- Restricting the ledger to a seed event and its complement splits
every cell exactly. -/
theorem directedTransfer_split (seedEvent : Event Z) (source destination : Word n) :
    QProb.Equiv (code.directedTransfer model (fun _ => true) source destination)
      (QProb.add (code.directedTransfer model seedEvent source destination)
        (code.directedTransfer model (complement seedEvent) source destination)) := by
  let f := code.modal model ∘ (Prod.fst : Z × Word n → Z)
  let g := code.acceptedReadout ∘ (Prod.snd : Z × Word n → Word n)
  let e := fun p : Z × Word n => code.transferEvent model p
  let first := fibreEvent f (fibreEvent g (fun p => seedEvent p.1 && e p) destination) source
  let second := fibreEvent f (fibreEvent g (fun p => !seedEvent p.1 && e p) destination) source
  let all := fibreEvent f (fibreEvent g (fun p => true && e p) destination) source
  have split : union first second = all := by
    funext p
    cases mask : seedEvent p.1 <;> cases yes : decide (f p = source) <;>
      cases there : decide (g p = destination) <;> cases moved : e p <;>
      simp only [first,second,all,union,fibreEvent,mask,yes,there,moved,Bool.not_false,Bool.not_true,
        Bool.false_and,Bool.true_and,Bool.false_or,Bool.or_false]
  have disjointMasks : disjoint first second := by
    intro p yes no
    have fst := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2).2).1
    have snd := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp no).2).2).1
    change seedEvent p.1 = true at fst
    change (!seedEvent p.1) = true at snd
    rw [fst] at snd
    cases snd
  change QProb.Equiv (model.tagged.probVal all) (QProb.add (model.tagged.probVal first) (model.tagged.probVal second))
  rw [← split]
  exact model.tagged.probVal_union_disjoint first second disjointMasks

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
