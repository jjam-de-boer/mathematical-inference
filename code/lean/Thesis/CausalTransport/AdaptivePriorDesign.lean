import Thesis.CausalTransport.NativeProtocols
import Thesis.Probability.RationalNorm
import Thesis.CausalTransport.CataloguePosteriorBounds
import Thesis.CausalTransport.CausalScaleSelection

/-!
# Exact bounded experiment design from current prior evidence

One model generates each experiment. Current evidence enters as its
declared likelihood table. Conditional on the model, current evidence
is independent of the prospective initial unit and all fresh draws.
Future fresh draws and unit reuse use the
native policy semantics. Each terminal decision uses a sharp posterior
range over the supplied prior constraints. A policy qualifies only if
its probability of a correct resolved decision is high enough in each
model with positive posterior mass for some admitted prior. A wrong
decision or abstention counts as failure. The cost bound uses the
largest total measurement cost over the finite policy tree.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros
open Probability.Distros.RationalLinear
open CataloguePosteriorBounds
variable {n actions outcomes depth : Nat} {S : ObservedSignature}
variable {reuse : Fin actions → Bool}

structure PriorStudy (models : Nat) where
  constraints : List (Inequality models)
  currentLikelihood : Fin models → QProb
  isLikelihood : ∀ i, QProb.LE (currentLikelihood i) QProb.one
  target : Fin models → SignedRatio
  cut : SignedRatio

namespace PriorStudy

variable (study : PriorStudy n)

def current (score : Fin n → SignedRatio) : Problem n :=
  Problem.ofTables study.constraints study.currentLikelihood study.isLikelihood score

/-- Sharp posterior mass of a particular catalogue model. -/
def relevance (i : Fin n) : Problem n :=
  study.current (fun j => if i = j then SignedRatio.one else SignedRatio.zero)

/-- Exact positive upper posterior mass test for one catalogue entry. -/
def relevant (i : Fin n) : Bool :=
  let problem := study.relevance i
  match problem.solve with
  | .bounded range => decide (0 < (range.upper.mean problem).num)
  | _ => false

theorem relevant_iff (i : Fin n) :
    study.relevant i = true ↔ ∃ point : (study.relevance i).SupportedPrior,
      0 < (point.mean (study.relevance i)).num := by
  unfold relevant
  dsimp only
  cases (study.relevance i).solve with
  | incompatible rejects =>
      exact ⟨fun impossible => Bool.noConfusion impossible,
        fun ⟨point, _⟩ => False.elim (rejects point.prior)⟩
  | unsupported _ rejects =>
      exact ⟨fun impossible => Bool.noConfusion impossible, fun ⟨point, _⟩ => False.elim (rejects point)⟩
  | bounded range =>
      rw [decide_eq_true_eq]
      refine ⟨fun positive => ⟨range.upper, positive⟩, ?_⟩
      rintro ⟨point, positive⟩
      have order := (range.bounds point).2
      rw [SignedRatio.le_iff_cross] at order
      by_cases good : 0 < (range.upper.mean (study.relevance i)).num
      · exact good
      · have denPositive : 0 < ((range.upper.mean (study.relevance i)).den : Int) := by
          have := (range.upper.mean (study.relevance i)).den_pos
          omega
        have left := Int.mul_pos positive denPositive
        have right := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt good)
          (Int.natCast_nonneg (point.mean _).den)
        omega

def realisedSide (i : Fin n) : Bool :=
  decide (SignedRatio.LE study.cut (study.target i))

private theorem forecast_bounded (protocol : CatalogueDesign.Protocol n) (reading : protocol.Transcript)
    (i : Fin n) :
    letI := protocol.decidableEq
    QProb.LE ((study.currentLikelihood i).mul ((protocol.law i).pmf reading)) QProb.one := by
  letI := protocol.decidableEq
  exact QProb.mul_le_mul (study.isLikelihood i)
    ((protocol.law i).record.probVal_le_one (FiniteProbRecord.singletonEvent reading))

/-- The new transcript likelihood multiplies the current conditional likelihood. -/
def terminal (protocol : CatalogueDesign.Protocol n) (reading : protocol.Transcript) : Problem n :=
  letI := protocol.decidableEq
  Problem.ofTables study.constraints
    (fun i => (study.currentLikelihood i).mul ((protocol.law i).pmf reading))
    (study.forecast_bounded protocol reading) study.target

theorem terminal_likelihood (protocol : CatalogueDesign.Protocol n) (reading : protocol.Transcript)
    (i : Fin n) :
    letI := protocol.decidableEq
    QProb.Equiv ((study.terminal protocol reading).likelihood i)
      ((study.currentLikelihood i).mul ((protocol.law i).pmf reading)) :=
  Problem.ofTables_likelihood _ _ (study.forecast_bounded protocol reading) _ i

/-- Decide only when all supported posterior means lie on the same side.
The at-or-above side includes equality at the declared threshold. -/
def decision (protocol : CatalogueDesign.Protocol n) (reading : protocol.Transcript) : Option Bool :=
  let data := study.terminal protocol reading
  match data.solve with
  | .bounded range =>
      if SignedRatio.LE study.cut (range.lower.mean data) then some true
      else if ¬ SignedRatio.LE study.cut (range.upper.mean data) then some false
      else none
  | _ => none

theorem decision_sound (protocol : CatalogueDesign.Protocol n) (reading : protocol.Transcript)
    (side : Bool) (decides : study.decision protocol reading = some side)
    (point : (study.terminal protocol reading).SupportedPrior) :
    decide (SignedRatio.LE study.cut (point.mean (study.terminal protocol reading))) = side := by
  unfold decision at decides
  cases h : (study.terminal protocol reading).solve with
  | incompatible rejects => exact False.elim (rejects point.prior)
  | unsupported _ rejects => exact False.elim (rejects point)
  | bounded range =>
      simp only [h] at decides
      split at decides
      · next above =>
          have abovePoint := SignedRatio.le_trans above (range.bounds point).1
          simp [abovePoint, ← Option.some.inj decides]
      · split at decides
        · next below =>
            have belowPoint : ¬ SignedRatio.LE study.cut (point.mean (study.terminal protocol reading)) :=
              fun above => below (SignedRatio.le_trans above (range.bounds point).2)
            simp [belowPoint, ← Option.some.inj decides]
        · contradiction

/-- This actual sampling probability counts both unresolved outcomes
and decisions on the wrong side for model `i` against the guarantee. -/
def success (protocol : CatalogueDesign.Protocol n) (i : Fin n) : QProb :=
  (protocol.law i).record.probVal (fun data => study.decision protocol data == some (study.realisedSide i))

def Qualifies (minimum : QProb) (protocol : CatalogueDesign.Protocol n) : Prop :=
  ∀ i, study.relevant i = true → QProb.LE minimum (study.success protocol i)

private def qualifies (minimum : QProb) (protocol : CatalogueDesign.Protocol n) : Bool :=
  (List.finRange n).all (fun i =>
    !study.relevant i || decide (QProb.LE minimum (study.success protocol i)))

private theorem qualifies_iff (minimum : QProb) (protocol : CatalogueDesign.Protocol n) :
    study.qualifies minimum protocol = true ↔ study.Qualifies minimum protocol := by
  rw [qualifies, List.all_eq_true]
  constructor
  · intro test i relevant
    have := test i (List.mem_finRange i)
    simp [relevant] at this
    exact this
  · intro guarantee i _
    cases relevant : study.relevant i with
    | false => simp
    | true => simp [guarantee i relevant]

/-- The scan can identify an individual evidence-relevant model whose
actual success probability falls below the requested bound. -/
theorem failure_witness (minimum : QProb) (protocol : CatalogueDesign.Protocol n)
    (rejects : ¬ study.Qualifies minimum protocol) :
    ∃ i, study.relevant i = true ∧ ¬ QProb.LE minimum (study.success protocol i) := by
  let fails := fun i : Fin n =>
    study.relevant i && !decide (QProb.LE minimum (study.success protocol i))
  cases found : (List.finRange n).find? fails with
  | none =>
      apply False.elim (rejects ?_)
      intro i live
      have excluded := List.find?_eq_none.mp found i (List.mem_finRange i)
      cases guarantee : decide (QProb.LE minimum (study.success protocol i)) with
      | false => apply False.elim (excluded (by simp [fails, live, guarantee]))
      | true => exact of_decide_eq_true guarantee
  | some i =>
      have failed := List.find?_some found
      simp only [fails, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at failed
      exact ⟨i, failed⟩

end PriorStudy

/-- A fixed cost per fresh or reused operation. Maxima range over the
syntactic outcomes, so this is a worst-case budget including null branches. -/
def Policy.cost (fresh held : Fin actions → Nat) : {depth : Nat} → Policy reuse outcomes depth → Nat
  | _, .stop => 0
  | _, .fresh action next => fresh action + ((List.finRange outcomes).map (fun i => cost fresh held (next i))).foldl max 0
  | _, .held action _ next => held action + ((List.finRange outcomes).map (fun i => cost fresh held (next i))).foldl max 0

variable (study : PriorStudy n) (menu : Menu S actions outcomes) (models : Fin n → ExactModel S)
variable (fresh held : Fin actions → Nat) (budget depthLimit : Nat) (minimum : QProb)

def Admissible (policy : Policy menu.reuse outcomes depthLimit) : Prop :=
  policy.cost fresh held ≤ budget ∧ study.Qualifies minimum (menu.protocol models policy)

inductive PriorPolicyResult where
  | incompatible (refute : (study.current (fun _ => SignedRatio.zero)).Prior → False)
  | unsupported (witness : (study.current (fun _ => SignedRatio.zero)).Prior)
      (refute : (study.current (fun _ => SignedRatio.zero)).SupportedPrior → False)
  | chosen (policy : Policy menu.reuse outcomes depthLimit)
      (works : Admissible study menu models fresh held budget depthLimit minimum policy)
      (least : ∀ other, Admissible study menu models fresh held budget depthLimit minimum other →
        policy.cost fresh held ≤ other.cost fresh held)
  | noPolicy (refutes : ∀ policy, ¬ Admissible study menu models fresh held budget depthLimit minimum policy)

theorem rejected_policy_reason (policy : Policy menu.reuse outcomes depthLimit)
    (rejects : ¬ Admissible study menu models fresh held budget depthLimit minimum policy) :
    budget < policy.cost fresh held ∨
      ∃ i, study.relevant i = true ∧
        ¬ QProb.LE minimum (study.success (menu.protocol models policy) i) := by
  by_cases within : policy.cost fresh held ≤ budget
  · exact Or.inr (study.failure_witness minimum _ (fun good => rejects ⟨within, good⟩))
  · exact Or.inl (Nat.lt_of_not_ge within)

/-- Exhaustive finite search with an exact guarantee at reachable leaves.
Selection and the negative certificate range over all permitted policy
trees within the depth cap. Missing current support has its own outcome. -/
def design : PriorPolicyResult study menu models fresh held budget depthLimit minimum :=
  match (study.current (fun _ => SignedRatio.zero)).solve with
  | .incompatible refute => .incompatible refute
  | .unsupported witness refute => .unsupported witness refute
  | .bounded _ =>
      let qualifies := Admissible study menu models fresh held budget depthLimit minimum
      let check (policy : Policy menu.reuse outcomes depthLimit) : Decidable (qualifies policy) :=
        decidable_of_iff (policy.cost fresh held ≤ budget ∧
          study.qualifies minimum (menu.protocol models policy) = true)
          (and_congr_right (fun _ => study.qualifies_iff _ _))
      match CausalScaleSelection.selectBy (Policy.cost fresh held) qualifies check
          (Policy.enumerate menu.reuse outcomes depthLimit) with
      | .none rejects => .noPolicy (fun policy => rejects policy policy.mem_enumerate)
      | .best policy _ works least =>
          .chosen policy works (fun other admits => least other other.mem_enumerate admits)

/-- The selected maximum path cost, when a qualifying policy exists. -/
def PriorPolicyResult.selectedCost :
    PriorPolicyResult study menu models fresh held budget depthLimit minimum → Option Nat
  | .chosen policy _ _ => some (policy.cost fresh held)
  | _ => none

/-- A witness within budget and compatible supported current evidence
ensure the complete search returns a cost no greater than the witness. -/
theorem design_cost_le_of_admissible
    (current : (study.current (fun _ => SignedRatio.zero)).SupportedPrior)
    (witness : Policy menu.reuse outcomes depthLimit)
    (admits : Admissible study menu models fresh held budget depthLimit minimum witness) :
    ∃ cost, (design study menu models fresh held budget depthLimit minimum).selectedCost = some cost ∧
      cost ≤ witness.cost fresh held := by
  cases design study menu models fresh held budget depthLimit minimum with
  | incompatible rejects => exact False.elim (rejects current.prior)
  | unsupported _ rejects => exact False.elim (rejects current)
  | noPolicy rejects => exact False.elim (rejects witness admits)
  | chosen policy _ least => exact ⟨policy.cost fresh held, rfl, least witness admits⟩

/-- Opposite decisions with identical transcript laws prevent a uniform
success guarantee above one half, even with an arbitrary classifier.
The two disjoint correct-decision events exclude all abstentions. -/
theorem indistinguishable_decision_obstruction {X : Type}
    {left right : Distro X} (same : left.SameLaw right)
    {leftSide rightSide : Bool} (opposite : leftSide ≠ rightSide)
    (decideSide : X → Option Bool) (minimum : QProb)
    (aboveHalf : ¬ QProb.LE (minimum.add minimum) QProb.one) :
    ¬ (QProb.LE minimum (left.record.probVal (fun data => decideSide data == some leftSide)) ∧
        QProb.LE minimum (right.record.probVal (fun data => decideSide data == some rightSide))) := by
  let e : Event X := fun data => decideSide data == some leftSide
  let f : Event X := fun data => decideSide data == some rightSide
  have separate : disjoint e f := by
    intro data a b
    have left := eq_of_beq (show (decideSide data == some leftSide) = true from a)
    have right := eq_of_beq (show (decideSide data == some rightSide) = true from b)
    exact opposite (Option.some.inj (left.symm.trans right))
  intro qualified
  have fLeft := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (same f)) qualified.2
  have added := QProb.add_le_add qualified.1 fLeft
  have union := left.record.probVal_union_disjoint e f separate
  exact aboveHalf (QProb.le_trans added
    (QProb.le_congr union (QProb.equiv_refl _) (left.record.probVal_le_one _)))

/-- A permanent witness is stronger than failure at the current cap. If
two relevant opposite-decision models agree on the joint cumulative unit
readout law, no depth can resolve them at a success rate above one half. -/
theorem no_depth_of_joint_agreement (study : PriorStudy n) (menu : Menu S actions outcomes)
    (models : Fin n → ExactModel S) (i j : Fin n)
    (liveI : study.relevant i = true) (liveJ : study.relevant j = true)
    (opposite : study.realisedSide i ≠ study.realisedSide j)
    (same : (menu.responseLaw (models i)).SameLaw (menu.responseLaw (models j)))
    (minimum : QProb) (aboveHalf : ¬ QProb.LE (minimum.add minimum) QProb.one) {depth : Nat}
    (policy : Policy menu.reuse outcomes depth) :
    ¬ study.Qualifies minimum (menu.protocol models policy) := by
  intro qualifies
  exact indistinguishable_decision_obstruction (policy.transcriptLaw_congr same) opposite
    (study.decision (menu.protocol models policy)) minimum aboveHalf ⟨qualifies i liveI, qualifies j liveJ⟩

/-- With no unit reuse, agreement on each individual arm gives the
permanent obstruction even when the unmeasured joint laws differ. -/
theorem no_depth_of_fresh_agreement (study : PriorStudy n) (menu : Menu S actions outcomes)
    (models : Fin n → ExactModel S) (i j : Fin n)
    (liveI : study.relevant i = true) (liveJ : study.relevant j = true)
    (opposite : study.realisedSide i ≠ study.realisedSide j)
    (freshOnly : ∀ a, menu.reuse a = false)
    (same : ∀ arm, ((menu.responseLaw (models i)).map (fun unit => unit arm)).SameLaw
      ((menu.responseLaw (models j)).map (fun unit => unit arm)))
    (minimum : QProb) (aboveHalf : ¬ QProb.LE (minimum.add minimum) QProb.one) {depth : Nat}
    (policy : Policy menu.reuse outcomes depth) :
    ¬ study.Qualifies minimum (menu.protocol models policy) := by
  intro qualifies
  exact indistinguishable_decision_obstruction (policy.transcriptLaw_congr_fresh freshOnly same) opposite
    (study.decision (menu.protocol models policy)) minimum aboveHalf ⟨qualifies i liveI, qualifies j liveJ⟩

end Thesis.Causality.NativeProtocols
