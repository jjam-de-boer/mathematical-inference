import Thesis.CausalTransport.NativeProtocols
import Thesis.Probability.Distros.FinitePmfExpectation

/-!
A fixed transcript specifies the path through a deterministic policy.
Its initial held readings test the already loaded unit. Each fresh
reading starts an independent block that continues through all subsequent
held readings up to the next fresh draw. A block uses the joint response
law of one unit, including at repeated settings. An inconsistent path
or a block of probability zero contributes zero mass.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

abbrev Readings (actions outcomes : Nat) := List (Fin actions × Fin outcomes)

variable {actions outcomes steps : Nat} {reuse : Fin actions → Bool}

/-- The event that a single unit gives all the indicated answers. -/
def readsAs (readings : Readings actions outcomes) (unit : Responses actions outcomes) : Bool :=
  readings.all (fun r => unit r.1 == r.2)

def blockMass (source : Distro (Responses actions outcomes)) (readings : Readings actions outcomes) : QProb :=
  source.record.probVal (readsAs readings)

def heldPrefix : Transcript actions outcomes → Readings actions outcomes
  | (false, a, y) :: rest => (a, y) :: heldPrefix rest
  | _ => []

def freshBlocks : Transcript actions outcomes → List (Readings actions outcomes)
  | [] => []
  | (false, _, _) :: rest => freshBlocks rest
  | (true, a, y) :: rest => ((a, y) :: heldPrefix rest) :: freshBlocks rest

def blockProduct (source : Distro (Responses actions outcomes)) :
    List (Readings actions outcomes) → QProb
  | [] => QProb.one
  | block :: rest => (blockMass source block).mul (blockProduct source rest)

/-- Check the path, including the stop at the end and all action tags. -/
def Policy.follows : {steps : Nat} → Policy reuse outcomes steps → Transcript actions outcomes → Bool
  | _, .stop, trace => trace.isEmpty
  | _, .fresh action next, (true, tag, y) :: rest => action == tag && (next y).follows rest
  | _, .held action _ next, (false, tag, y) :: rest => action == tag && (next y).follows rest
  | _, _, _ => false

/-- Equality of an action or answer tag only needs natural-number comparison. -/
theorem finiteTag_beq_refl (tag : Fin n) : (tag == tag) = true :=
  decide_eq_true rfl

private theorem finiteTag_beq_false {a b : Fin n} (different : a ≠ b) : (a == b) = false := by
  cases h : a == b
  · rfl
  · exact False.elim (different (of_decide_eq_true h))

private theorem mul_zero_prob (p : QProb) : QProb.Equiv (p.mul QProb.zero) QProb.zero := by
  simp [QProb.mul, QProb.Equiv, QProb.zero]

private theorem zero_mul_prob (p : QProb) : QProb.Equiv (QProb.zero.mul p) QProb.zero :=
  QProb.equiv_trans (QProb.mul_comm _ _) (mul_zero_prob _)

private theorem sample_event_indicator (source : Distro A) (rows : A → Distro B) (event : Event B)
    (test : Event A) (p : QProb)
    (cell : ∀ a, QProb.Equiv ((rows a).record.probVal event) (if test a then p else QProb.zero)) :
    QProb.Equiv ((sampleRow source rows).record.probVal event) (p.mul (source.record.probVal test)) := by
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (RecordMixture.ofSelector_event source.record (fun a => (rows a).record) event) ?_
  let indicator := fun a => if test a then SignedRatio.one else SignedRatio.zero
  refine SignedRatio.equiv_trans (source.rationalExpectation_congr _
    (fun a => SignedRatio.mul p.toSignedRatio (indicator a)) (fun a => ?_)) ?_
  · have eq := QProb.toSignedRatio_congr (cell a)
    cases ht : test a
    · have factor := SignedRatio.mul_zero p.toSignedRatio
      exact SignedRatio.equiv_trans eq (by
        simpa only [indicator, ht, Bool.false_eq_true, if_false, QProb.toSignedRatio_zero] using SignedRatio.equiv_symm factor)
    · have factor := SignedRatio.mul_one p.toSignedRatio
      exact SignedRatio.equiv_trans eq (by
        simpa only [indicator, ht, if_true] using SignedRatio.equiv_symm factor)
  · rw [QProb.toSignedRatio_mul]
    exact SignedRatio.equiv_trans (source.rationalExpectation_mul_left _ _)
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (source.rationalExpectation_indicator test))

private theorem push_cons_cell [DecidableEq A] (law : Distro (List A)) (loaded head : A) (tail : List A) :
    QProb.Equiv ((law.map (List.cons loaded)).pmf (head :: tail))
      (if loaded = head then law.pmf tail else QProb.zero) := by
  refine QProb.equiv_trans (law.map_probVal _ _) ?_
  by_cases same : loaded = head
  · subst head
    simp only [if_true]
    exact law.record.probVal_congr _ _ (by intro row; simp [singletonEvent, eq_comm])
  · rw [if_neg same]
    exact QProb.equiv_trans (law.record.probVal_congr _ (fun _ => false)
      (by intro row; simp [singletonEvent, same])) law.record.probVal_false

private theorem push_cons_empty [DecidableEq A] (law : Distro (List A)) (loaded : A) :
    QProb.Equiv ((law.map (List.cons loaded)).pmf []) QProb.zero := by
  exact QProb.equiv_trans (law.map_probVal _ _)
    (QProb.equiv_trans (law.record.probVal_congr _ (fun _ => false)
      (by intro row; simp [singletonEvent])) law.record.probVal_false)

private theorem test_first (unit : Responses actions outcomes) (a : Fin actions) (y : Fin outcomes)
    (rest : Readings actions outcomes) :
    readsAs ((a, y) :: rest) unit = (unit a == y && readsAs rest unit) := rfl

/-- A fixed path has product mass over the independently drawn blocks.
The initial block is still deterministic conditional on the loaded unit. -/
theorem Policy.run_cell (source : Distro (Responses actions outcomes)) (policy : Policy reuse outcomes steps)
    (loaded : Responses actions outcomes) (trace : Transcript actions outcomes) :
    QProb.Equiv ((policy.run source loaded).pmf trace)
      (if policy.follows trace && readsAs (heldPrefix trace) loaded
        then blockProduct source (freshBlocks trace) else QProb.zero) := by
  induction policy generalizing loaded trace with
  | stop =>
      cases trace <;> exact QProb.equiv_refl _
  | fresh action next ih =>
      cases trace with
      | nil =>
          change QProb.Equiv ((sampleRow source (fun unit =>
            (((next (unit action)).run source unit).map (List.cons (true, action, unit action))))).pmf []) QProb.zero
          exact QProb.equiv_trans (sample_event_indicator source _ _ (fun _ => false) QProb.zero
            (fun unit => push_cons_empty _ _)) (zero_mul_prob _)
      | cons head rest =>
          obtain ⟨fresh, tag, y⟩ := head
          let p := blockProduct source (freshBlocks rest)
          let test := fun unit => (unit action == y) && readsAs (heldPrefix rest) unit
          let rows := fun unit => (((next (unit action)).run source unit).map (List.cons (true, action, unit action)))
          change QProb.Equiv ((sampleRow source rows).pmf ((fresh, tag, y) :: rest)) _
          by_cases valid : fresh = true ∧ tag = action ∧ (next y).follows rest = true
          · obtain ⟨isFresh, isAction, follows⟩ := valid
            subst fresh
            subst tag
            have cells (unit : Responses actions outcomes) :
                QProb.Equiv ((rows unit).pmf ((true, action, y) :: rest)) (if test unit then p else QProb.zero) := by
              refine QProb.equiv_trans (push_cons_cell _ _ _ _) ?_
              by_cases answer : unit action = y
              · simp only [if_true, test, answer, finiteTag_beq_refl, Bool.true_and]
                have reply := ih y unit rest
                simpa only [follows, Bool.true_and] using reply
              · simp only [Prod.mk.injEq, answer, and_false, test, finiteTag_beq_false answer, Bool.false_and,
                  Bool.false_eq_true, if_false]
                exact QProb.equiv_refl _
            have mass := sample_event_indicator source rows (singletonEvent ((true, action, y) :: rest)) test p cells
            simp only [Policy.follows, finiteTag_beq_refl, follows, heldPrefix, readsAs,
              List.all_nil, Bool.and_true, if_true, freshBlocks, blockProduct]
            exact QProb.equiv_trans mass (QProb.mul_comm _ _)
          · have cells (unit : Responses actions outcomes) :
                QProb.Equiv ((rows unit).pmf ((fresh, tag, y) :: rest)) QProb.zero := by
              refine QProb.equiv_trans (push_cons_cell _ _ _ _) ?_
              by_cases same : (true, action, unit action) = (fresh, tag, y)
              · have parts := Prod.mk.inj same
                have tailParts := Prod.mk.inj parts.2
                have rejected : (next y).follows rest = false := by
                  cases follows : (next y).follows rest with
                  | false => rfl
                  | true => exact False.elim (valid ⟨parts.1.symm, tailParts.1.symm, follows⟩)
                have reply := ih y unit rest
                rw [if_pos same, tailParts.2]
                simpa only [rejected, Bool.false_and, Bool.false_eq_true, if_false] using reply
              · rw [if_neg same]
                exact QProb.equiv_refl _
            have rejected : (Policy.fresh action next).follows ((fresh, tag, y) :: rest) = false := by
              cases fresh
              · rfl
              · by_cases eq : tag = action
                · subst tag
                  cases h : (next y).follows rest with
                  | false => simp only [Policy.follows, finiteTag_beq_refl, h, Bool.true_and]
                  | true => exact False.elim (valid ⟨rfl, rfl, h⟩)
                · simp only [Policy.follows, finiteTag_beq_false (Ne.symm eq), Bool.false_and]
            simp only [rejected, Bool.false_and, Bool.false_eq_true, if_false]
            exact QProb.equiv_trans (sample_event_indicator source rows
              (singletonEvent ((fresh, tag, y) :: rest)) (fun _ => false) QProb.zero (by simpa using cells))
              (zero_mul_prob _)
  | held action permitted next ih =>
      cases trace with
      | nil => exact push_cons_empty _ _
      | cons head rest =>
          obtain ⟨fresh, tag, y⟩ := head
          change QProb.Equiv ((((next (loaded action)).run source loaded).map
            (List.cons (false, action, loaded action))).pmf ((fresh, tag, y) :: rest)) _
          refine QProb.equiv_trans (push_cons_cell _ _ _ _) ?_
          cases fresh with
          | true =>
              simp only [Prod.mk.injEq, Bool.false_eq_true, false_and, if_false, Policy.follows, Bool.false_and]
              exact QProb.equiv_refl _
          | false =>
              by_cases tagEq : tag = action
              · subst tag
                by_cases answer : loaded action = y
                · simp only [if_true, Policy.follows, finiteTag_beq_refl, Bool.true_and, heldPrefix,
                    test_first, answer, freshBlocks]
                  exact ih y loaded rest
                · simp only [Prod.mk.injEq, answer, and_false, if_false, Policy.follows, finiteTag_beq_refl,
                    Bool.true_and, heldPrefix, test_first, finiteTag_beq_false answer, Bool.false_and,
                    Bool.and_false, Bool.false_eq_true]
                  exact QProb.equiv_refl _
              · simp only [Prod.mk.injEq, Ne.symm tagEq, false_and, if_false, Policy.follows,
                  finiteTag_beq_false (Ne.symm tagEq), Bool.false_and, Bool.false_eq_true]
                exact QProb.equiv_refl _

/-- The initial unit is drawn from the same source, so it too contributes
one block probability. The empty initial block contributes exactly one. -/
theorem Policy.transcript_cell (source : Distro (Responses actions outcomes))
    (policy : Policy reuse outcomes steps) (trace : Transcript actions outcomes) :
    QProb.Equiv ((policy.transcriptLaw source).pmf trace)
      (if policy.follows trace then
        (blockMass source (heldPrefix trace)).mul (blockProduct source (freshBlocks trace))
      else QProb.zero) := by
  by_cases live : policy.follows trace = true
  · simp only [live, if_true]
    refine QProb.equiv_trans (sample_event_indicator source (policy.run source) (singletonEvent trace)
      (readsAs (heldPrefix trace)) _ (fun loaded => ?_)) (QProb.mul_comm _ _)
    simpa only [live, Bool.true_and] using policy.run_cell source loaded trace
  · have rejected : policy.follows trace = false := by
      cases h : policy.follows trace <;> first | rfl | exact False.elim (live h)
    simp only [rejected, Bool.false_eq_true, if_false]
    exact QProb.equiv_trans (sample_event_indicator source (policy.run source) (singletonEvent trace)
      (fun _ => false) QProb.zero (fun loaded => by
        simpa only [rejected, Bool.false_and, Bool.false_eq_true, if_false] using policy.run_cell source loaded trace))
      (zero_mul_prob _)

end Thesis.Causality.NativeProtocols
