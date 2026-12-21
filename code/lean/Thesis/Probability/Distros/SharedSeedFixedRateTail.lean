import Thesis.Probability.Distros.SharedSeedFixedRateBaseline
import Thesis.Probability.FiniteRecordSlicing

/-!
# The modal ledger outside one selected seed

Both tail marginals are measured on the original tagged record. A
positive discrepancy is paid by a rejected proposal or an accepted
move out of the modal bin. A negative discrepancy is paid by a move
into an accepted bin. Decomposing all moves over their sources and
their destinations gives global, rather than cellwise, charges.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate

open FiniteProbRecord FiniteProduct MotzkinStraus

local instance tailLedgerWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} {Z : Type u} [DecidableEq Z] (graph : Graph (Fin n))
variable (model : Protocol Z (dimension graph)) (z : Z)

private abbrev Tagged (Z : Type u) (n : Nat) := Z × Word n

/-- Flag every label except the distinguished product. Tickets with the
same label are all flagged the same way. -/
def tailLabel : Event (Tagged Z (dimension graph)) :=
  fun p => !singletonEvent z p.1

def tailAccept : Event (Tagged Z (dimension graph)) :=
  fun p => tailLabel graph z p && (code graph).accept p.2

def tailReject : Event (Tagged Z (dimension graph)) :=
  fun p => tailLabel graph z p && !(code graph).accept p.2

def tailMove : Event (Tagged Z (dimension graph)) :=
  fun p => tailAccept graph z p && !singletonEvent ((code graph).modal model p.1) p.2

/-- Supply a code-valued projection on the full tagged record. The
fallback is used only when the acceptance test excludes the unit
from all destination readings. -/
def acceptedReadout (p : Tagged Z (dimension graph)) : Word (dimension graph) :=
  if (code graph).accept p.2 then p.2 else (code graph).defaultWord

omit [DecidableEq Z] in
theorem acceptedReadout_in (p : Tagged Z (dimension graph)) :
    acceptedReadout graph p ∈ (code graph).grid.cells := by
  by_cases yes : (code graph).accept p.2 = true
  · rw [acceptedReadout,if_pos yes]
    exact ((code graph).accepts_iff _).mp yes
  · rw [acceptedReadout,if_neg yes]
    exact (code graph).defaultWord_in

def tailModalCount (w : Word (dimension graph)) : Nat :=
  eventMass model.tagged.atoms (fibreEvent (fun p => (code graph).modal model p.1) (tailLabel graph z) w)

def tailAcceptedCount (w : Word (dimension graph)) : Nat :=
  eventMass model.tagged.atoms (fibreEvent (acceptedReadout graph) (tailAccept graph z) w)

private def outCount (w : Word (dimension graph)) : Nat :=
  eventMass model.tagged.atoms (fibreEvent (fun p => (code graph).modal model p.1) (tailMove graph model z) w)

private def inCount (w : Word (dimension graph)) : Nat :=
  eventMass model.tagged.atoms (fibreEvent (acceptedReadout graph) (tailMove graph model z) w)

private def rejCount (w : Word (dimension graph)) : Nat :=
  eventMass model.tagged.atoms (fibreEvent (fun p => (code graph).modal model p.1) (tailReject graph z) w)

private def indicator (flag : Bool) : Nat := if flag then 1 else 0

private theorem indicators_balance (t a m x y : Bool) (same : a = true → m = true → x = y) :
    indicator (x && t)+indicator (y && ((t && a) && !m)) =
      indicator (y && (t && a))+indicator (x && ((t && a) && !m))+indicator (x && (t && !a)) := by
  cases t <;> cases a <;> cases m <;> cases x <;> cases y <;> simp_all only [indicator] <;> try rfl
  all_goals have h := same True.intro True.intro; cases h

private theorem lift_indicators (q b incoming outgoing rejected : Event X)
    (step : ∀ p, indicator (q p)+indicator (incoming p) =
      indicator (b p)+indicator (outgoing p)+indicator (rejected p)) (xs : List (X × Nat)) :
    eventMass xs q+eventMass xs incoming =
      eventMass xs b+eventMass xs outgoing+eventMass xs rejected := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    obtain ⟨p,m⟩ := h
    have checks := step p
    cases hq : q p <;> cases hb : b p <;> cases hi : incoming p <;>
      cases ho : outgoing p <;> cases hr : rejected p <;>
      simp only [hq,hb,hi,ho,hr,Bool.false_eq_true,if_false,if_true,indicator,eventMass] at checks ⊢ <;>
      omega

private theorem local_balance (w : Word (dimension graph)) :
    tailModalCount graph model z w + inCount graph model z w =
      tailAcceptedCount graph model z w + outCount graph model z w + rejCount graph model z w := by
  let src : Tagged Z (dimension graph) → Word (dimension graph) := fun p => (code graph).modal model p.1
  let dst := acceptedReadout (Z := Z) graph
  let q := fibreEvent src (tailLabel graph z) w
  let b := fibreEvent dst (tailAccept graph z) w
  let outgoing := fibreEvent src (tailMove graph model z) w
  let incoming := fibreEvent dst (tailMove graph model z) w
  let rejected := fibreEvent src (tailReject graph z) w
  change eventMass model.tagged.atoms q+eventMass model.tagged.atoms incoming =
    eventMass model.tagged.atoms b+eventMass model.tagged.atoms outgoing+eventMass model.tagged.atoms rejected
  apply lift_indicators q b incoming outgoing rejected
  intro p
  apply indicators_balance (tailLabel graph z p) ((code graph).accept p.2)
    (singletonEvent (src p) p.2) (decide (src p = w)) (decide (dst p = w))
  intro active same
  have eq : p.2 = src p := of_decide_eq_true same
  have chosen : dst p = src p := (if_pos active).trans eq
  rw [chosen]

private theorem sum_counts (project : Tagged Z (dimension graph) → Word (dimension graph))
    (event : Event (Tagged Z (dimension graph)))
    (covers : ∀ p, project p ∈ (code graph).grid.cells) :
    ((code graph).grid.cells.map (fun w => eventMass model.tagged.atoms (fibreEvent project event w))).sum =
      eventMass model.tagged.atoms event :=
  by
    let r := model.tagged
    let values := (code graph).grid.cells
    have sliced := r.probVal_equiv_listSum_covered_fibres project event values (code graph).grid.distinct covers
    have compared := QProb.listSum_mk_same_den r.den r.den_pos
      (values.map (fun w => eventMass r.atoms (fibreEvent project event w)))
    rw [List.map_map] at compared
    have cancel := QProb.equiv_trans sliced compared
    exact (Nat.eq_of_mul_eq_mul_right r.den_pos cancel).symm

/-- A moved accepted proposal in the tail is charged at most one unit
of rejected mass, even if its raw component mode is rejected. -/
theorem tailMove_le_tailReject :
    eventMass model.tagged.atoms (tailMove graph model z) ≤ eventMass model.tagged.atoms (tailReject graph z) := by
  let t := tailLabel graph z
  let miss := tailMove graph model z
  let reject := tailReject graph z
  have each (y : Z) :
      QProb.LE ((model.component y).probVal (fun w => miss (y,w)))
        ((model.component y).probVal (fun w => reject (y,w))) := by
    by_cases active : t (y,(code graph).defaultWord) = true
    · have eqT (w : Word (dimension graph)) : t (y,w) = true := active
      have good := Parity.selected_off_readout_le (code graph) (words_even graph) model y
      have m (w : Word (dimension graph)) :
          miss (y,w) = ((code graph).accept w && !singletonEvent ((code graph).modal model y) w) := by
        change ((t (y,w) && (code graph).accept w) && _) = _
        rw [eqT,Bool.true_and]
      have r (w : Word (dimension graph)) : reject (y,w) = complement (code graph).accept w := by
        change (t (y,w) && !(code graph).accept w) = _
        rw [eqT,Bool.true_and]
        rfl
      exact QProb.le_congr (QProb.equiv_symm ((model.component y).probVal_congr _ _ m))
        (QProb.equiv_symm ((model.component y).probVal_congr _ _ r)) good
    · have off (w : Word (dimension graph)) : t (y,w) = false := Bool.eq_false_iff.mpr active
      have no (w : Word (dimension graph)) : miss (y,w) = false := by
        change ((t (y,w) && (code graph).accept w) && _) = false
        rw [off,Bool.false_and,Bool.false_and]
      have vanished := QProb.equiv_trans ((model.component y).probVal_congr _ _ no) (model.component y).probVal_false
      exact QProb.le_congr (QProb.equiv_symm vanished) (QProb.equiv_refl _) (QProb.zero_le _)
  have weighed := QProb.listSum_map_mono model.grid.cells
    (fun y => QProb.mul (model.seed.pmf y) ((model.component y).probVal (fun w => miss (y,w))))
    (fun y => QProb.mul (model.seed.pmf y) ((model.component y).probVal (fun w => reject (y,w))))
    (fun y _ => QProb.mul_le_mul (QProb.le_refl _) (each y))
  have bound := QProb.le_congr (QProb.equiv_symm (model.tagged_event miss))
    (QProb.equiv_symm (model.tagged_event reject)) weighed
  exact Nat.le_of_mul_le_mul_right bound model.tagged.den_pos

private theorem nat_sum_mono (items : List X) (f g : X → Nat)
    (bound : ∀ x ∈ items, f x ≤ g x) : (items.map f).sum ≤ (items.map g).sum := by
  induction items with
  | nil => exact Nat.le_refl _
  | cons h t ih =>
    exact Nat.add_le_add (bound h List.mem_cons_self)
      (ih (fun x seen => bound x (List.mem_cons_of_mem _ seen)))

private theorem nat_sum_add (items : List X) (f g : X → Nat) :
    (items.map (fun x => f x+g x)).sum = (items.map f).sum+(items.map g).sum := by
  induction items with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons,List.sum_cons,ih]; ac_rfl

/-- The sums of positive and negative discrepancies, on the exact
tagged denominator. These are aggregate charges. There is no factor
depending on the size of the accepted code. -/
theorem tail_discrepancies :
    let cells := (code graph).grid.cells
    let q := tailModalCount graph model z
    let b := tailAcceptedCount graph model z
    let R := eventMass model.tagged.atoms (tailReject graph z)
    (cells.map (fun x => q x-b x)).sum ≤ 2*R ∧
      (cells.map (fun x => b x-q x)).sum ≤ R := by
  let cells := (code graph).grid.cells
  let q := tailModalCount graph model z
  let b := tailAcceptedCount graph model z
  let R := eventMass model.tagged.atoms (tailReject graph z)
  let into := inCount graph model z
  let away := outCount graph model z
  let bad := rejCount graph model z
  let src : Tagged Z (dimension graph) → Word (dimension graph) := fun p => (code graph).modal model p.1
  have out := sum_counts graph model src (tailMove graph model z) (fun p => (code graph).modal_in model p.1)
  have inx := sum_counts graph model (acceptedReadout graph) (tailMove graph model z) (acceptedReadout_in graph)
  have rejection := sum_counts graph model src (tailReject graph z) (fun p => (code graph).modal_in model p.1)
  change (cells.map away).sum = _ at out
  change (cells.map into).sum = _ at inx
  change (cells.map bad).sum = R at rejection
  have moved := tailMove_le_tailReject graph model z
  have positive := nat_sum_mono cells (fun x => q x-b x) (fun x => away x+bad x) (fun x _ => by
    have budget := local_balance graph model z x
    change q x+into x = b x+away x+bad x at budget
    change q x-b x ≤ away x+bad x
    omega)
  rw [nat_sum_add,out,rejection] at positive
  have negative := nat_sum_mono cells (fun x => b x-q x) into (fun x _ => by
    have budget := local_balance graph model z x
    change q x+into x = b x+away x+bad x at budget
    change b x-q x ≤ into x
    omega)
  rw [inx] at negative
  change (cells.map (fun x => q x-b x)).sum ≤ 2*R ∧ (cells.map (fun x => b x-q x)).sum ≤ R
  change _ ≤ R at moved
  exact ⟨by omega,Nat.le_trans negative moved⟩

/-- Unconditional tail mass read at the modal word. -/
def tailModalMass (w : Word (dimension graph)) : QProb :=
  ⟨tailModalCount graph model z w,model.tagged.den,model.tagged.den_pos⟩

/-- Unconditional mass supplied by the remaining labels at an accepted
output word. -/
def tailAcceptedMass (w : Word (dimension graph)) : QProb :=
  ⟨tailAcceptedCount graph model z w,model.tagged.den,model.tagged.den_pos⟩

private theorem split_event (listed : z ∈ model.grid.cells) (event : Event (Word (dimension graph))) :
    QProb.Equiv (QProb.add (QProb.mul (model.seed.pmf z) ((model.component z).probVal event))
      (model.tagged.probVal (fun p => tailLabel graph z p && event p.2))) (model.proposal.probVal event) := by
  let head : Event (Tagged Z (dimension graph)) := fun p => singletonEvent z p.1 && event p.2
  let rest : Event (Tagged Z (dimension graph)) := fun p => tailLabel graph z p && event p.2
  have separate : disjoint head rest := by
    intro p yes no
    have H := (Bool.and_eq_true_iff.mp yes).1
    have T := (Bool.and_eq_true_iff.mp no).1
    change (!singletonEvent z p.1) = true at T
    rw [H] at T
    cases T
  have entire : union head rest = fun p => event p.2 := by
    funext p
    cases chosen : singletonEvent z p.1 <;> cases outcome : event p.2 <;>
      simp only [union,head,rest,tailLabel,chosen,outcome] <;> rfl
  have total := model.tagged.probVal_union_disjoint head rest separate
  rw [entire] at total
  exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm (model.tagged_seed_event z listed event))
    (QProb.equiv_refl _)) (QProb.equiv_trans (QProb.equiv_symm total) (model.tagged_output event))

/-- The probability read at the tail flag is the same exact tail
rejection used in the concentration proof. -/
theorem tail_rejection_equiv (listed : z ∈ model.grid.cells) :
    QProb.Equiv (model.tagged.probVal (tailReject graph z)) (remainingRejection graph model z) := by
  apply QProb.add_cancel_left (common := (code graph).labelRejection model z)
  exact QProb.equiv_trans (split_event graph model z listed (complement (code graph).accept))
    (QProb.equiv_symm (rejection_split graph model z listed))

/-- The accepted tail law fills precisely the deficit left by the
selected label at every accepted cell. -/
theorem tailAccepted_residual (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells) (w : Word (dimension graph)) (seen : w ∈ words graph) :
    QProb.Equiv (QProb.add (weightedCell graph model z w) (tailAcceptedMass graph model z w))
      (cellMass graph) := by
  have included := ((code graph).accepts_iff w).mpr seen
  have eq : fibreEvent (acceptedReadout (Z := Z) graph) (tailAccept graph z) w =
      (fun p => tailLabel graph z p && singletonEvent w p.2) := by
    funext p
    by_cases same : p.2 = w
    · simp only [fibreEvent,acceptedReadout,tailAccept,same,included,if_true,decide_true,
        singletonEvent,Bool.true_and,Bool.and_true]
    · cases yes : (code graph).accept p.2 <;>
        simp only [fibreEvent,acceptedReadout,tailAccept,yes,if_true,if_false,Bool.false_eq_true,
          Bool.and_false,Bool.and_true,Bool.false_and,singletonEvent,decide_eq_false same]
  have factor : QProb.Equiv (tailAcceptedMass graph model z w)
      (model.tagged.probVal (fun p => tailLabel graph z p && singletonEvent w p.2)) := by
    unfold tailAcceptedMass tailAcceptedCount
    rw [eq]
    exact QProb.equiv_refl _
  exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) factor)
    (QProb.equiv_trans (split_event graph model z listed (singletonEvent w))
      (cellMass_exact graph model fit exactRate w seen))

private theorem sum_ge_cell (xs : List A) (f : A → Nat) (x : A) (seen : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases seen
  | cons h t ih =>
    rcases List.mem_cons.mp seen with here | later
    · subst h
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

/-- The same discrepancy account bounds each modal tail mass. A tail
cell is at most its accepted residual plus twice the total tail rejection.
For a large label this gives the cap of six uniform cells. -/
theorem tailModal_six (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (w : Word (dimension graph)) (seen : w ∈ words graph) :
    QProb.LE (tailModalMass graph model z w) (QProb.scale 6 (cellMass graph)) := by
  let count := fun w => tailModalCount graph model z w-tailAcceptedCount graph model z w
  let b := tailAcceptedMass graph model z w
  let r := model.tagged.probVal (tailReject graph z)
  let d := model.tagged.den
  let raw := model.tagged.den_pos
  have each := sum_ge_cell (code graph).grid.cells count w seen
  have total := (tail_discrepancies graph model z).1
  have countCap : tailModalCount graph model z w ≤ tailAcceptedCount graph model z w+2*r.num := by
    have h := Nat.le_trans each total
    change tailModalCount graph model z w-tailAcceptedCount graph model z w ≤ 2*r.num at h
    omega
  have localCap := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm
    (QProb.add_mk_same_den d raw b.num (2*r.num)))
    (QProb.le_of_same_den (p := tailModalMass graph model z w) rfl countCap)
  have residual := tailAccepted_residual graph model z fit exactRate listed w seen
  have bCap := QProb.le_congr (QProb.equiv_refl _) residual (QProb.le_add_right b _)
  have rcap := QProb.le_congr (QProb.equiv_symm (QProb.scale_congr 2 (tail_rejection_equiv graph model z listed)))
    (QProb.equiv_refl _) (remainingRejection_bound graph model fit exactRate z listed large)
  have combined := QProb.le_trans localCap (QProb.add_le_add bCap rcap)
  have exactCap : QProb.Equiv (QProb.add (cellMass graph) (QProb.scale 5 (cellMass graph)))
      (QProb.scale 6 (cellMass graph)) := by
    let c := cellMass graph
    refine QProb.equiv_trans (QProb.add_mk_same_den c.den c.den_pos c.num (5*c.num)) ?_
    exact QProb.equiv_refl _
  exact QProb.le_congr (QProb.equiv_refl _) exactCap combined

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
