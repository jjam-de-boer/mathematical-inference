import Thesis.CausalTransport.NativeBlockFactorization

/-!
The observable law of one unit can read any initial action and then
only reusable actions. The initially held unit has the same population
law, so its all-reused block is subsumed by this family. No joint
distribution of two different fresh-only actions is observed on one unit.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

variable {actions outcomes steps : Nat} {reuse : Fin actions → Bool}

def BlockLegal (reuse : Fin actions → Bool) (readings : Readings actions outcomes) : Prop :=
  ∀ r ∈ readings.drop 1, reuse r.1 = true

private def heldLegality (reuse : Fin actions → Bool) (trace : Transcript actions outcomes) : Prop :=
  ∀ r ∈ trace, r.1 = false → reuse r.2.1 = true

/-- An accepted path respects the depth and every held action permission. -/
private theorem Policy.follows_legal (policy : Policy reuse outcomes steps) (trace : Transcript actions outcomes)
    (accepted : policy.follows trace = true) : trace.length ≤ steps ∧ heldLegality reuse trace := by
  induction policy generalizing trace with
  | stop =>
      cases trace with
      | nil => exact ⟨Nat.zero_le _, fun _ member => False.elim (List.not_mem_nil member)⟩
      | cons head rest => contradiction
  | fresh action next ih =>
      cases trace with
      | nil => contradiction
      | cons head rest =>
          obtain ⟨fresh, tag, y⟩ := head
          cases fresh with
          | false => contradiction
          | true =>
              have tailAccepted := (Bool.and_eq_true_iff.mp accepted).2
              have tailLegal := ih y rest tailAccepted
              refine ⟨Nat.succ_le_succ tailLegal.1, ?_⟩
              intro r member held
              rcases List.mem_cons.mp member with rfl | later
              · contradiction
              · exact tailLegal.2 r later held
  | held action permitted next ih =>
      cases trace with
      | nil => contradiction
      | cons head rest =>
          obtain ⟨fresh, tag, y⟩ := head
          cases fresh with
          | true => contradiction
          | false =>
              obtain ⟨same, follows⟩ := Bool.and_eq_true_iff.mp accepted
              have tailLegal := ih y rest follows
              refine ⟨Nat.succ_le_succ tailLegal.1, ?_⟩
              intro r member held
              rcases List.mem_cons.mp member with rfl | later
              · rw [← eq_of_beq same]
                exact permitted
              · exact tailLegal.2 r later held

private theorem heldPrefix_legal (trace : Transcript actions outcomes) (valid : heldLegality reuse trace) :
    (heldPrefix trace).length ≤ trace.length ∧
      ∀ r ∈ heldPrefix trace, reuse r.1 = true := by
  induction trace with
  | nil => exact ⟨Nat.le_refl _, fun _ member => False.elim (List.not_mem_nil member)⟩
  | cons head rest ih =>
      obtain ⟨fresh, action, y⟩ := head
      cases fresh with
      | true => exact ⟨Nat.zero_le _, fun _ member => False.elim (List.not_mem_nil member)⟩
      | false =>
          have tail := ih (fun r member => valid r (List.mem_cons_of_mem _ member))
          refine ⟨Nat.succ_le_succ tail.1, ?_⟩
          intro r member
          rcases List.mem_cons.mp member with rfl | later
          · exact valid _ List.mem_cons_self rfl
          · exact tail.2 r later

private theorem freshBlocks_legal (trace : Transcript actions outcomes) (valid : heldLegality reuse trace) :
    ∀ readings ∈ freshBlocks trace, readings.length ≤ trace.length ∧ BlockLegal reuse readings := by
  induction trace with
  | nil => intro _ member; exact False.elim (List.not_mem_nil member)
  | cons head rest ih =>
      obtain ⟨fresh, action, y⟩ := head
      have validRest : heldLegality reuse rest := fun r member => valid r (List.mem_cons_of_mem _ member)
      cases fresh with
      | false =>
          intro r member
          have legal := ih validRest r member
          exact ⟨Nat.le_trans legal.1 (Nat.le_succ _), legal.2⟩
      | true =>
          intro r member
          rcases List.mem_cons.mp member with rfl | later
          · have tail := heldPrefix_legal rest validRest
            exact ⟨Nat.succ_le_succ tail.1, tail.2⟩
          · have legal := ih validRest r later
            exact ⟨Nat.le_trans legal.1 (Nat.le_succ _), legal.2⟩

/-- Equality of every observable ordered one-unit cylinder within a
measurement budget, including the empty event of mass one. -/
def BlockAgreement (reuse : Fin actions → Bool) (depth : Nat)
    (left right : Distro (Responses actions outcomes)) : Prop :=
  ∀ readings : Readings actions outcomes, readings.length ≤ depth →
    BlockLegal reuse readings → QProb.Equiv (blockMass left readings) (blockMass right readings)

private theorem blockProduct_congr (left right : Distro (Responses actions outcomes))
    (parts : List (Readings actions outcomes))
    (same : ∀ part ∈ parts, QProb.Equiv (blockMass left part) (blockMass right part)) :
    QProb.Equiv (blockProduct left parts) (blockProduct right parts) := by
  induction parts with
  | nil => exact QProb.equiv_refl _
  | cons head tail ih =>
      exact QProb.mul_congr (same _ List.mem_cons_self) (ih (fun part member =>
        same part (List.mem_cons_of_mem _ member)))

theorem BlockAgreement.transcriptLaw {left right : Distro (Responses actions outcomes)}
    (same : BlockAgreement reuse steps left right) (policy : Policy reuse outcomes steps) :
    (policy.transcriptLaw left).SameLaw (policy.transcriptLaw right) := by
  apply Distro.sameLaw_of_pmf
  intro trace
  refine QProb.equiv_trans (policy.transcript_cell left trace)
    (QProb.equiv_trans ?_ (QProb.equiv_symm (policy.transcript_cell right trace)))
  by_cases accepted : policy.follows trace = true
  · simp only [accepted, if_true]
    obtain ⟨length, valid⟩ := policy.follows_legal trace accepted
    have initial := heldPrefix_legal trace valid
    refine QProb.mul_congr (same _ (Nat.le_trans initial.1 length) (fun r member => ?_)) ?_
    · exact initial.2 r (List.mem_of_mem_drop member)
    · apply blockProduct_congr
      intro block member
      have legal := freshBlocks_legal trace valid block member
      exact same _ (Nat.le_trans legal.1 length) legal.2
  · rw [if_neg accepted, if_neg accepted]
    exact QProb.equiv_refl _

/-- A nonadaptive sequence of reused actions on an already held unit. -/
def heldProbe : (depth : Nat) → (order : List (Fin actions)) →
    order.length ≤ depth → (∀ a ∈ order, reuse a = true) → Policy reuse outcomes depth
  | _, [], _, _ => .stop
  | 0, _ :: _, length, _ => False.elim (Nat.not_succ_le_zero _ length)
  | n + 1, a :: tail, length, permitted =>
      .held a (permitted a List.mem_cons_self) (fun _ =>
        heldProbe n tail (Nat.le_of_succ_le_succ length)
          (fun b member => permitted b (List.mem_cons_of_mem _ member)))

/-- Compile a block order into a nonadaptive policy. Its first action
loads the unit. Every remaining action reads that same unit. -/
def blockProbe : (depth : Nat) → (order : List (Fin actions)) →
    order.length ≤ depth → (∀ a ∈ order.drop 1, reuse a = true) → Policy reuse outcomes depth
  | _, [], _, _ => .stop
  | 0, _ :: _, length, _ => False.elim (Nat.not_succ_le_zero _ length)
  | n + 1, a :: tail, length, permitted =>
      .fresh a (fun _ => heldProbe n tail (Nat.le_of_succ_le_succ length) permitted)

def heldTrace (readings : Readings actions outcomes) : Transcript actions outcomes :=
  readings.map (fun r => (false, r.1, r.2))

def blockTrace : Readings actions outcomes → Transcript actions outcomes
  | [] => []
  | (a, y) :: rest => (true, a, y) :: heldTrace rest

private theorem heldTrace_parts (readings : Readings actions outcomes) :
    heldPrefix (heldTrace readings) = readings ∧ freshBlocks (heldTrace readings) = [] := by
  induction readings with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rest ih =>
      rcases r with ⟨a,y⟩
      exact ⟨congrArg (List.cons (a,y)) ih.1, ih.2⟩

private theorem heldProbe_follows (readings : Readings actions outcomes) (depth : Nat)
    (length : readings.length ≤ depth) (permitted : ∀ a ∈ readings.map Prod.fst, reuse a = true) :
    (heldProbe (reuse := reuse) (outcomes := outcomes) depth (readings.map Prod.fst)
      (by simpa only [List.length_map] using length) permitted).follows (heldTrace readings) = true := by
  induction readings generalizing depth with
  | nil => cases depth <;> rfl
  | cons r rest ih =>
      cases depth with
      | zero => exact False.elim (Nat.not_succ_le_zero _ length)
      | succ n =>
          rcases r with ⟨a,y⟩
          have remainder := ih n (Nat.le_of_succ_le_succ length)
            (fun b member => permitted b (List.mem_cons_of_mem _ member))
          simpa only [List.map_cons, heldProbe, heldTrace, Policy.follows, finiteTag_beq_refl, Bool.true_and] using remainder

private theorem blockProbe_follows (readings : Readings actions outcomes) (depth : Nat)
    (length : readings.length ≤ depth) (permitted : BlockLegal reuse readings) :
    (blockProbe (reuse := reuse) (outcomes := outcomes) depth (readings.map Prod.fst)
      (by simpa only [List.length_map] using length)
      (fun a included => by
        rw [← List.map_drop] at included
        obtain ⟨r, listed, rfl⟩ := List.mem_map.mp included
        exact permitted r listed)).follows (blockTrace readings) = true := by
  cases readings with
  | nil => cases depth <;> rfl
  | cons r rest =>
      cases depth with
      | zero => exact False.elim (Nat.not_succ_le_zero _ length)
      | succ n =>
          rcases r with ⟨a,y⟩
          have remainder := heldProbe_follows rest n (Nat.le_of_succ_le_succ length)
            (fun b member => by
              obtain ⟨r, listed, rfl⟩ := List.mem_map.mp member
              exact permitted r listed)
          simpa only [List.map_cons, blockProbe, blockTrace, Policy.follows, finiteTag_beq_refl, Bool.true_and] using remainder

/-- Every cylinder can be read as a concrete fixed transcript by its block
probe. This witness direction does not depend on support of that cylinder. -/
theorem blockProbe_cell (source : Distro (Responses actions outcomes)) (readings : Readings actions outcomes)
    (depth : Nat) (length : readings.length ≤ depth) (permitted : BlockLegal reuse readings) :
    let probe := blockProbe (reuse := reuse) (outcomes := outcomes) depth (readings.map Prod.fst)
      (by simpa only [List.length_map] using length)
      (fun a included => by
        rw [← List.map_drop] at included
        obtain ⟨r, listed, rfl⟩ := List.mem_map.mp included
        exact permitted r listed)
    QProb.Equiv ((probe.transcriptLaw source).pmf (blockTrace readings)) (blockMass source readings) := by
  dsimp only
  refine QProb.equiv_trans (Policy.transcript_cell source _ _) ?_
  simp only [blockProbe_follows readings depth length permitted, if_true]
  cases readings with
  | nil =>
      change QProb.Equiv ((blockMass source []).mul QProb.one) (blockMass source [])
      exact QProb.mul_one _
  | cons r rest =>
      obtain ⟨a,y⟩ := r
      change QProb.Equiv ((blockMass source []).mul
        ((blockMass source ((a,y) :: heldPrefix (heldTrace rest))).mul
          (blockProduct source (freshBlocks (heldTrace rest))))) _
      rw [(heldTrace_parts rest).1, (heldTrace_parts rest).2]
      exact QProb.equiv_trans (QProb.mul_congr source.normalization (QProb.mul_one _)) (QProb.one_mul _)

theorem blockAgreement_iff_transcript {left right : Distro (Responses actions outcomes)} :
    BlockAgreement reuse steps left right ↔
      ∀ policy : Policy reuse outcomes steps, (policy.transcriptLaw left).SameLaw (policy.transcriptLaw right) := by
  refine ⟨fun same policy => same.transcriptLaw policy, ?_⟩
  intro same readings length permitted
  let probe := blockProbe (reuse := reuse) (outcomes := outcomes) steps (readings.map Prod.fst)
    (by simpa only [List.length_map] using length)
    (fun a included => by
      rw [← List.map_drop] at included
      obtain ⟨r, listed, rfl⟩ := List.mem_map.mp included
      exact permitted r listed)
  exact QProb.equiv_trans (QProb.equiv_symm (blockProbe_cell left readings steps length permitted))
    (QProb.equiv_trans (same probe (singletonEvent (blockTrace readings)))
      (blockProbe_cell right readings steps length permitted))

end Thesis.Causality.NativeProtocols
