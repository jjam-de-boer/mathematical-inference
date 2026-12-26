import Thesis.CausalTransport.NativeBlockMinimax
import Thesis.Probability.Distros.EntropyGibbs
import Thesis.Probability.RationalNorm
import Thesis.Probability.FiniteLinearResponse

/-!
A fixed policy and a fixed terminal success event use the same event on
both sides of a comparison. The error below sums a pathwise bound over
a finite transcript grid; even a policy that chooses its next block from
past readings obeys it. The bound can be loose on large grids. A separate
support-aware estimate treats conditioning on a transcript event.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

variable {actions outcomes depth : Nat} {reuse : Fin actions → Bool}

def MassClose (error p q : QProb) : Prop :=
  QProb.LE (SignedRatio.sub p.toSignedRatio q.toSignedRatio).magnitude error

theorem massClose_iff (error p q : QProb) :
    MassClose error p q ↔ QProb.LE p (q.add error) ∧ QProb.LE q (p.add error) := by
  rw [MassClose, SignedRatio.magnitude_sub_le_iff, ← QProb.toSignedRatio_add, ← QProb.toSignedRatio_add,
    SignedRatio.toSignedRatio_le_iff, SignedRatio.toSignedRatio_le_iff]

theorem massClose_congr {error error' p p' q q' : QProb}
    (radius : QProb.Equiv error error') (first : QProb.Equiv p p') (second : QProb.Equiv q q') :
    MassClose error p q ↔ MassClose error' p' q' := by
  rw [massClose_iff, massClose_iff]
  exact and_congr ⟨QProb.le_congr first (QProb.add_congr second radius),
    QProb.le_congr (QProb.equiv_symm first) (QProb.equiv_symm (QProb.add_congr second radius))⟩
    ⟨QProb.le_congr second (QProb.add_congr first radius),
      QProb.le_congr (QProb.equiv_symm second) (QProb.equiv_symm (QProb.add_congr first radius))⟩

private theorem abs_probability (p : QProb) : QProb.Equiv p.toSignedRatio.magnitude p := by
  simp only [SignedRatio.magnitude, QProb.toSignedRatio, Int.natAbs_natCast, QProb.Equiv]

private theorem product_close {p q r s ε δ : QProb}
    (first : MassClose ε p q) (second : MassClose δ r s)
    (qUnit : QProb.LE q QProb.one) (rUnit : QProb.LE r QProb.one) :
    MassClose (ε.add δ) (p.mul r) (q.mul s) := by
  have bound := SignedRatio.product_error_bound p.toSignedRatio r.toSignedRatio q.toSignedRatio s.toSignedRatio
    ε δ QProb.one QProb.one first second
    (QProb.le_congr (QProb.equiv_symm (abs_probability q)) (QProb.equiv_refl _) qUnit)
    (QProb.le_congr (QProb.equiv_symm (abs_probability r)) (QProb.equiv_refl _) rUnit)
  rw [MassClose, QProb.toSignedRatio_mul, QProb.toSignedRatio_mul]
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.mul_one _) (QProb.one_mul _)) bound

theorem BlockClose.massClose {left right : Distro (Responses actions outcomes)} {error : QProb}
    (bounds : BlockClose reuse depth error.toSignedRatio left right)
    (reading : Readings actions outcomes) (within : reading.length ≤ depth) (legal : BlockLegal reuse reading) :
    MassClose error (blockMass left reading) (blockMass right reading) := by
  have orderLegal : reading.map Prod.fst ∈ blockOrders reuse depth := by
    apply (mem_blockOrders _).mpr
    refine ⟨by simpa only [List.length_map] using within, ?_⟩
    intro a member
    rw [← List.map_drop] at member
    obtain ⟨r, listed, rfl⟩ := List.mem_map.mp member
    exact legal r listed
  apply (SignedRatio.magnitude_sub_le_iff _ _ _).mpr
  exact (eventClose_congr (QProb.toSignedRatio_congr (blockLaw_cell left _ reading rfl))
    (QProb.toSignedRatio_congr (blockLaw_cell right _ reading rfl))).mp
      (bounds _ orderLegal (singletonEvent reading))

private theorem blockProduct_unit (law : Distro (Responses actions outcomes))
    (parts : List (Readings actions outcomes)) :
    QProb.LE (blockProduct law parts) QProb.one := by
  induction parts with
  | nil => exact QProb.le_refl _
  | cons head tail ih =>
      exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _)
        (QProb.mul_le_mul (law.record.probVal_le_one (readsAs head)) ih)

private def lossSum (n : Nat) (ε : QProb) : QProb :=
  match n with
  | 0 => QProb.zero
  | n + 1 => ε.add (lossSum n ε)

private theorem lossSum_mono (ε : QProb) {a b : Nat} (le : a ≤ b) :
    QProb.LE (lossSum a ε) (lossSum b ε) := by
  induction a generalizing b with
  | zero => exact QProb.zero_le _
  | succ a ih =>
      cases b with
      | zero => exact False.elim (Nat.not_succ_le_zero _ le)
      | succ b => exact QProb.add_le_add (QProb.le_refl _) (ih (Nat.le_of_succ_le_succ le))

private theorem same_mass_close (ε p : QProb) : MassClose ε p p := by
  have increase : QProb.LE p (p.add ε) :=
    QProb.le_congr (QProb.add_zero _) (QProb.equiv_refl _)
      (QProb.add_le_add (QProb.le_refl p) (QProb.zero_le ε))
  exact (massClose_iff _ _ _).mpr ⟨increase, increase⟩

private theorem product_blocks_close (left right : Distro (Responses actions outcomes)) (ε : QProb)
    (parts : List (Readings actions outcomes))
    (factors : ∀ part ∈ parts, MassClose ε (blockMass left part) (blockMass right part)) :
    MassClose (lossSum parts.length ε) (blockProduct left parts) (blockProduct right parts) := by
  induction parts with
  | nil => exact same_mass_close _ _
  | cons head tail ih =>
      exact product_close (factors head List.mem_cons_self)
        (ih fun part member => factors part (List.mem_cons_of_mem _ member))
        (right.record.probVal_le_one (readsAs head)) (blockProduct_unit left tail)

private theorem fresh_count (trace : Transcript actions outcomes) :
    (freshBlocks trace).length ≤ trace.length := by
  induction trace with
  | nil => exact Nat.le_refl _
  | cons h tail ih =>
      obtain ⟨fresh, a, y⟩ := h
      cases fresh
      · exact Nat.le_trans ih (Nat.le_succ _)
      · exact Nat.succ_le_succ ih

private theorem cell_close (policy : Policy reuse outcomes depth)
    (left right : Distro (Responses actions outcomes)) (ε : QProb)
    (bounds : BlockClose reuse depth ε.toSignedRatio left right) (trace : Transcript actions outcomes) :
    MassClose (lossSum (depth + 1) ε)
      ((policy.transcriptLaw left).pmf trace) ((policy.transcriptLaw right).pmf trace) := by
  refine (massClose_congr (QProb.equiv_refl _) (policy.transcript_cell left trace)
    (policy.transcript_cell right trace)).mpr ?_
  cases accepted : policy.follows trace
  · simp only [Bool.false_eq_true, if_false]
    exact same_mass_close _ _
  · simp only [if_true]
    obtain ⟨size, permitted⟩ := policy.follows_legal trace accepted
    have initialLegal := heldPrefix_legal trace permitted
    have initial := bounds.massClose _ (Nat.le_trans initialLegal.1 size)
      (fun r member => initialLegal.2 r (List.mem_of_mem_drop member))
    have blocks := product_blocks_close left right ε (freshBlocks trace) (fun block present =>
      let h := freshBlocks_legal trace permitted block present
      bounds.massClose _ (Nat.le_trans h.1 size) h.2)
    have all := product_close initial blocks (right.record.probVal_le_one (readsAs (heldPrefix trace)))
      (blockProduct_unit left (freshBlocks trace))
    exact QProb.le_trans all (lossSum_mono ε (Nat.succ_le_succ (Nat.le_trans (fresh_count trace) size)))

/-- The union grid includes null branches that either implementation
stores and is shared by all events for this fixed policy. -/
def transcriptGrid (policy : Policy reuse outcomes depth) (left right : Distro (Responses actions outcomes)) :
    EntropyGrid (Transcript actions outcomes) :=
  let cells := (policy.transcriptLaw left).record.atoms.map Prod.fst ++
    (policy.transcriptLaw right).record.atoms.map Prod.fst
  ⟨deduplicate cells, deduplicate_nodup cells⟩

def policyError (policy : Policy reuse outcomes depth) (left right : Distro (Responses actions outcomes))
    (ε : QProb) : QProb :=
  lossSum (transcriptGrid policy left right).cells.length (lossSum (depth + 1) ε)

private theorem sum_const (cells : List X) (error : QProb) :
    QProb.Equiv (QProb.listSum (cells.map fun _ => error)) (lossSum cells.length error) := by
  induction cells with
  | nil => exact QProb.equiv_refl _
  | cons _ rest ih => exact QProb.add_congr (QProb.equiv_refl _) ih

/-- The event can encode correct resolution by any fixed terminal rule.
The sum uses the number of grid cells times (depth + 1) times the block
radius. Every path uses the same fixed fine population for every draw. -/
theorem policy_event_close (policy : Policy reuse outcomes depth)
    (left right : Distro (Responses actions outcomes)) (ε : QProb)
    (bounds : BlockClose reuse depth ε.toSignedRatio left right) (event : Event (Transcript actions outcomes)) :
    MassClose (policyError policy left right ε) ((policy.transcriptLaw left).record.probVal event)
      ((policy.transcriptLaw right).record.probVal event) := by
  let l := policy.transcriptLaw left
  let r := policy.transcriptLaw right
  let grid := transcriptGrid policy left right
  let selected := grid.cells.filter event
  let loss := lossSum (depth + 1) ε
  have lCover : l.AlmostSurely (fun trace => trace ∈ grid.cells) :=
    fun atom member _ => (mem_deduplicate _ _).mpr (List.mem_append_left _ (List.mem_map_of_mem member))
  have rCover : r.AlmostSurely (fun trace => trace ∈ grid.cells) :=
    fun atom member _ => (mem_deduplicate _ _).mpr (List.mem_append_right _ (List.mem_map_of_mem member))
  have expand (law : Distro (Transcript actions outcomes))
      (covered : law.AlmostSurely (fun trace => trace ∈ grid.cells)) :
      QProb.Equiv (law.record.probVal event) (QProb.listSum (selected.map law.pmf)) := by
    refine QProb.equiv_trans (law.probVal_congr_positive event (membershipEvent selected) ?_)
      (law.record.probVal_membership_equiv_listSum selected (List.Sublist.nodup List.filter_sublist grid.distinct))
    intro atom member positive
    have listed := covered atom member positive
    apply Bool.eq_iff_iff.mpr
    simp only [membershipEvent, selected, decide_eq_true_eq, List.mem_filter, listed, true_and]
  have next (first second : Transcript actions outcomes → QProb)
      (cells : ∀ trace, QProb.LE (first trace) ((second trace).add loss)) :
      QProb.LE (QProb.listSum (selected.map first))
        ((QProb.listSum (selected.map second)).add (policyError policy left right ε)) :=
    let sum := QProb.listSum_map_mono selected first (fun t => (second t).add loss) (fun t _ => cells t)
    let split := QProb.listSum_map_add selected second (fun _ => loss)
    QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) split sum)
      (QProb.add_le_add (QProb.le_refl _) (QProb.le_trans
        (QProb.le_congr (QProb.equiv_symm (sum_const selected loss)) (QProb.equiv_refl _)
          (QProb.le_refl _))
        (lossSum_mono loss (List.length_filter_le event _))))
  apply (massClose_congr (QProb.equiv_refl _) (expand l lCover) (expand r rCover)).mpr
  exact (massClose_iff _ _ _).mpr
    ⟨next l.pmf r.pmf (fun t => ((massClose_iff _ _ _).mp (cell_close policy left right ε bounds t)).1),
      next r.pmf l.pmf (fun t => ((massClose_iff _ _ _).mp (cell_close policy left right ε bounds t)).2)⟩

/-- Specialize an attained uniform macro radius to a decision success
event under any one admitted fine population. -/
theorem BlockLedger.within_policy_event {S : ObservedSignature.{0}} (ledger : BlockLedger A S actions outcomes)
    (model : ExactModel S) (radius : SignedRatio) (nonnegative : SignedRatio.LE SignedRatio.zero radius)
    (within : ledger.WithinForAll radius model) (μ : Distro A) (admitted : ledger.admits μ)
    (policy : Policy ledger.macroMenu.reuse outcomes ledger.depth) (event : Event (Transcript actions outcomes)) :
    let fine := μ.map ledger.fineRead
    let coarse := ledger.macroMenu.responseLaw model
    MassClose (policyError policy fine coarse radius.magnitude)
      ((policy.transcriptLaw fine).record.probVal event) ((policy.transcriptLaw coarse).record.probVal event) := by
  intro fine coarse
  have numerator : 0 ≤ radius.num := by
    rw [SignedRatio.le_iff_cross] at nonnegative
    simpa only [SignedRatio.zero, Int.zero_mul, Int.mul_one, Int.natCast_one] using nonnegative
  have same : SignedRatio.Equiv radius radius.magnitude.toSignedRatio := by
    simp only [SignedRatio.Equiv, SignedRatio.magnitude, QProb.toSignedRatio, Int.natAbs_of_nonneg numerator]
  apply policy_event_close policy fine coarse radius.magnitude ?_ event
  intro order listed readout
  have close := within μ admitted order listed readout
  exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _)
      (SignedRatio.add_congr (SignedRatio.equiv_refl _) same)).mp close.1,
    (SignedRatio.le_congr (SignedRatio.equiv_refl _)
      (SignedRatio.add_congr (SignedRatio.equiv_refl _) same)).mp close.2⟩

end Thesis.Causality.NativeProtocols
