import Thesis.CausalTransport.NativeKernelProductClosure
import Thesis.CausalTransport.NativeKernelRuleScan

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping KernelReachKey FiniteRuleClosure KernelReachRules KernelReachCatalogue

/-!
# Terminating exact reachability between literal kernels

Completeness follows by induction on the original checked trace length.
A non-product root excursion uses smaller child traces before its next
root change. A strict chain uses the shorter factor histories. The same
finite closed table works for every routed demand. A positive result
contains an original checked trace; a negative result refutes every
finite checked trace between the requested kernels.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}
variable {table : Table (Witness (profiles := profiles))}

private theorem CheckedPrimitiveRule.right_demand (rule : CheckedPrimitiveRule profiles) :
    rule.right.demand = rule.sourceView.demand :=
  (rule.forward.demand_eq_of_check _ rule.forward_checked).symm

private theorem literal_occurrence (occurrence : RewriteOccurrence profiles)
    (literal : occurrence.left.isKernel = true) :
    ∃ rule direction, occurrence = ⟨.primitive rule, direction, []⟩ := by
  cases occurrence with
  | mk redex direction context =>
    cases context with
    | nil =>
      cases redex
      · exact ⟨_, direction, rfl⟩
      · cases direction <;> cases literal
      · cases direction <;> cases literal
    | cons frame rest => cases frame <;> cases literal

private theorem nonProduct_root (occurrence : RewriteOccurrence profiles)
    (root : occurrence.context = []) (nonProduct : occurrence.left.label.nonProductBoundary = true) :
    ∃ rule, occurrence = ⟨.primitive rule, true, []⟩ := by
  cases occurrence with
  | mk redex direction context =>
    change context = [] at root
    subst context
    cases redex with
    | primitive rule =>
      cases direction
      · change rule.left.label.nonProductBoundary = true at nonProduct
        rw [rule.sourceView.literal] at nonProduct
        cases nonProduct
      · exact ⟨rule, rfl⟩
    | multiplyComm => cases direction <;> cases nonProduct
    | multiplyAssoc => cases direction <;> cases nonProduct

private theorem occurrence_condition_disjoint (occurrence : RewriteOccurrence profiles) :
    LiteralConditionDisjoint occurrence.left.erase ∧ LiteralConditionDisjoint occurrence.right.erase := by
  cases occurrence with
  | mk redex direction context =>
    cases context with
    | nil =>
      cases redex with
      | primitive rule =>
        cases direction
        · exact rule.kernel_disjoint
        · exact ⟨rule.kernel_disjoint.2, rule.kernel_disjoint.1⟩
      | multiplyComm => cases direction <;> exact ⟨trivial, trivial⟩
      | multiplyAssoc => cases direction <;> exact ⟨trivial, trivial⟩
    | cons frame rest => cases frame <;> exact ⟨trivial, trivial⟩

private theorem target_condition_disjoint {first last : Term profiles} (trace : RewriteTrace profiles first last)
    (initial : LiteralConditionDisjoint first.erase) : LiteralConditionDisjoint last.erase := by
  induction trace with
  | nil => exact initial
  | cons occurrence rest ih => exact ih (occurrence_condition_disjoint occurrence).2

private theorem closed_empty (closed : Closed (rules profiles) table) (first last : Kernel S)
    (firstEmpty : first.outcome = NodeSet.empty) (lastEmpty : last.outcome = NodeSet.empty)
    (firstDisjoint : NodeSet.Disjoint first.action first.condition)
    (lastDisjoint : NodeSet.Disjoint last.action last.condition)
    (firstSupported : NativeDemandTyping.check profiles (.kernel first) demand = true)
    (lastSupported : NativeDemandTyping.check profiles (.kernel last) demand = true) :
    present table (.literal demand first last) = true := by
  have e₁ : NodeSet.isEmpty first.outcome = true := firstEmpty.symm ▸ NodeSet.isEmpty_empty
  have e₂ : NodeSet.isEmpty last.outcome = true := lastEmpty.symm ▸ NodeSet.isEmpty_empty
  have d₁ := (NodeSet.disjointBool_eq_true_iff ..).mpr firstDisjoint
  have d₂ := (NodeSet.disjointBool_eq_true_iff ..).mpr lastDisjoint
  have built : emptyJoin? demand first last = some
      (emptyJoin demand first last firstEmpty lastEmpty firstDisjoint lastDisjoint firstSupported lastSupported) := by
    simp only [emptyJoin?, dif_pos e₁, dif_pos e₂, dif_pos d₁, dif_pos d₂, dif_pos firstSupported, dif_pos lastSupported]
  exact closeZero closed (emptyJoin_mem built) rfl

private theorem closed_direct (closed : Closed (rules profiles) table) (rule : CheckedPrimitiveRule profiles)
    (last : LiteralView rule.right) :
    present table (.literal rule.sourceView.demand rule.sourceView.current last.current) = true ∧
      present table (.literal rule.sourceView.demand last.current rule.sourceView.current) = true := by
  have same := (congrArg Term.demand last.literal).symm.trans rule.right_demand
  exact ⟨closeZero closed (direct_mem rule last same false) rfl,
    closeZero closed (direct_mem rule last same true) rfl⟩

private def Known (table : Table (Witness (profiles := profiles))) (budget : Nat) : Prop :=
  ∀ (requested : Demand profiles) (first last : Kernel S)
    (trace : RewriteTrace profiles (.kernel requested first) (.kernel requested last)),
    trace.check requested = true →
      trace.length ≤ budget → present table (.literal requested first last) = true

private theorem bridge_closed (closed : Closed (rules profiles) table)
    (first last : CheckedPrimitiveRule profiles) (same : first.right.label = last.right.label)
    (nonProduct : first.right.label.nonProductBoundary = true)
    (phase : InternalRewriteTrace profiles first.right last.right)
    (accepted : phase.toTrace.check first.sourceView.demand = true)
    (known : Known table phase.toTrace.length) :
    present table (.literal first.sourceView.demand first.sourceView.current last.sourceView.current) = true := by
  have requested :=
    last.right_demand.symm.trans ((congrArg Symbol.demand same).symm.trans first.right_demand)
  have length := phase.length_projectChildren
  obtain ⟨plan, builtPlan, premises⟩ := childPlan?_complete (R := fun key => present table key = true) phase.projectChildren
    (phase.check_projectChildren _ accepted) first.kernel_boundary.2 last.kernel_boundary.2
    (fun demand a b trace checked bounded => known demand a b trace checked (length ▸ bounded))
  have matchedAt {a b : Symbol profiles} (h : a = b) (nonProduct : a.nonProductBoundary = true) :
      labelMatch? a b = some ⟨h⟩ := by
    cases h
    exact labelMatch?_success _ nonProduct
  have matched := matchedAt same nonProduct
  have built : bridge? first last = some (bridge first last same requested plan) := by
    simp only [bridge?, matched, builtPlan, Option.bind_eq_bind, Option.bind_some, dif_pos requested]
  exact closed _ (bridge_mem built) premises

private theorem after_nonProduct (closed : Closed (rules profiles) table)
    (first : CheckedPrimitiveRule profiles) (last : Kernel S)
    (nonProduct : first.right.label.nonProductBoundary = true)
    (tail : RewriteTrace profiles first.right (.kernel first.sourceView.demand last))
    (accepted : tail.check first.sourceView.demand = true)
    (known : Known table tail.length) :
    present table (.literal first.sourceView.demand first.sourceView.current last) = true := by
  have reunited := tail.phases_toTrace
  have checks := (tail.phases_check _).trans accepted
  generalize split : tail.phases = phases at reunited checks
  cases phases with
  | finish pending =>
    have label := congrArg Symbol.nonProductBoundary pending.label_eq
    exact False.elim (Bool.noConfusion (nonProduct.symm.trans label))
  | root occurrence atRoot internal rest =>
    have atNext := congrArg Symbol.nonProductBoundary internal.label_eq
    obtain ⟨rule, shape⟩ := nonProduct_root occurrence atRoot (atNext ▸ nonProduct)
    subst occurrence
    have same := internal.label_eq
    have requestEq := rule.right_demand.symm.trans
      ((congrArg Symbol.demand same).symm.trans first.right_demand)
    have proofLength := congrArg RewriteTrace.length reunited
    change (internal.toTrace.append (.cons _ rest.toTrace)).length = tail.length at proofLength
    rw [RewriteTrace.length_append] at proofLength
    change internal.toTrace.length + (rest.toTrace.length + 1) = tail.length at proofLength
    have prefixBudget : internal.toTrace.length ≤ tail.length := by omega
    have restBudget : rest.toTrace.length ≤ tail.length := by omega
    obtain ⟨prefixChecked, rootAndRest⟩ := Bool.and_eq_true_iff.mp checks
    have restChecked := (Bool.and_eq_true_iff.mp rootAndRest).2
    have found := bridge_closed closed first rule same nonProduct internal prefixChecked
      (fun requested a b trace checked smaller =>
        known requested a b trace checked (Nat.le_trans smaller prefixBudget))
    let onward := rest.toTrace.reindex
      (rule.sourceView.literal.trans (congrArg (fun d => Term.kernel d rule.sourceView.current) requestEq)) rfl
    have onwardChecked : onward.check first.sourceView.demand = true := by
      simp only [onward, RewriteTrace.check_reindex, ← RewritePhases.check_eq_toTrace]
      exact restChecked
    have onwardLen : onward.length ≤ tail.length := by
      simpa only [onward, RewriteTrace.length_reindex] using restBudget
    exact closeTwo closed (concatenate_mem first.sourceView.demand first.sourceView.current rule.sourceView.current last)
      rfl found (known _ _ _ onward onwardChecked onwardLen)

private theorem after_chain (closed : Closed (rules profiles) table)
    (first : CheckedPrimitiveRule profiles) (last : Kernel S) (strict : first.right.label.strictBoundary = true)
    (tail : RewriteTrace profiles first.right (.kernel first.sourceView.demand last))
    (accepted : tail.check first.sourceView.demand = true)
    (productiveFirst : (Term.kernel first.sourceView.demand first.sourceView.current).productive = true)
    (productiveLast : (Term.kernel first.sourceView.demand last).productive = true)
    (known : Known table tail.length) :
    present table (.literal first.sourceView.demand first.sourceView.current last) = true := by
  cases shape : first.right <;> rw [shape] at strict <;> try cases strict
  case multiply actual left right =>
    obtain ⟨x, y, z, w, disjoint, startEq, productEq⟩ := first.strict_product_split actual left right shape
    let chain : StrictChain profiles first.sourceView.demand :=
      ⟨x, y, z, w, disjoint, first, by rw [first.sourceView_demand]; exact startEq,
        by rw [first.sourceView_demand]; exact productEq⟩
    have existing : chain.sourceKernel = first.sourceView.current := chain.view_facts.2.symm
    let traced := tail.reindex chain.target_eq rfl
    have tracedChecked := (tail.check_reindex chain.target_eq rfl _).trans accepted
    have compressed := chain.compressTail last traced tracedChecked
      (by change (Term.kernel _ chain.sourceKernel).productive = true; rw [existing]; exact productiveFirst)
      productiveLast (fun a b trace checked bounded =>
        known _ a b trace checked (Nat.le_trans bounded
          (Nat.le_of_eq (tail.length_reindex chain.target_eq rfl))))
    rw [existing] at compressed
    have width := productive_has_width productiveFirst
    have initial : NativeDemandTyping.check profiles (.kernel first.sourceView.current) first.sourceView.demand = true :=
      ((first.forward.check_iff_first _).mp first.forward_checked).2
    have self := closeZero closed (reflexive_mem _ _ initial) rfl
    have entered := closeOne closed (startProduct_mem first.sourceView.demand first.sourceView.current width) rfl self
    have reached := compressed.closed closed first.sourceView.current entered
    exact closeOne closed (finishProduct_mem first.sourceView.demand first.sourceView.current last) rfl reached

private theorem after_forward (closed : Closed (rules profiles) table)
    (first : CheckedPrimitiveRule profiles) (last : Kernel S)
    (tail : RewriteTrace profiles first.right (.kernel first.sourceView.demand last))
    (accepted : tail.check first.sourceView.demand = true)
    (productiveFirst : (Term.kernel first.sourceView.demand first.sourceView.current).productive = true)
    (productiveLast : (Term.kernel first.sourceView.demand last).productive = true)
    (known : Known table tail.length) :
    present table (.literal first.sourceView.demand first.sourceView.current last) = true := by
  cases literal : first.right.isKernel with
  | true =>
    let middle := first.right.literal?.get ((Term.literal?_isSome _).trans literal)
    have dEq := (congrArg Term.demand middle.literal).symm.trans first.right_demand
    let onward := tail.reindex (middle.literal.trans (congrArg (fun d => Term.kernel d middle.current) dEq)) rfl
    exact closeTwo closed (concatenate_mem first.sourceView.demand first.sourceView.current middle.current last) rfl
      (closed_direct closed first middle).1
      (known _ _ _ onward ((tail.check_reindex ..).trans accepted) (Nat.le_of_eq (tail.length_reindex ..)))
  | false =>
    cases strict : first.right.label.strictBoundary with
    | true => exact after_chain closed first last strict tail accepted productiveFirst productiveLast known
    | false =>
      have nonProduct : first.right.label.nonProductBoundary = true := by
        simpa only [literal, strict, Bool.false_or] using first.boundary_kind
      exact after_nonProduct closed first last nonProduct tail accepted known

/-- A closed table contains the exact kernel pair for every checked
trace. The induction measures occurrences of the supplied trace. -/
theorem closed_of_trace (closed : Closed (rules profiles) table) (first last : Kernel S)
    (trace : RewriteTrace profiles (.kernel demand first) (.kernel demand last))
    (accepted : trace.check demand = true) :
    present table (.literal demand first last) = true := by
  suffices proof : ∀ length, ∀ (demand : Demand profiles) (first last : Kernel S)
      (source : Term profiles) (trace : RewriteTrace profiles source (.kernel demand last)),
      Term.kernel demand first = source → trace.length = length →
        trace.check demand = true → present table (.literal demand first last) = true by
    exact proof _ demand first last _ trace rfl rfl accepted
  intro length
  induction length using Nat.strongRecOn with
  | ind length ih =>
    intro demand first last source trace startEq measured accepted
    cases trace with
    | nil =>
      have same := (Term.kernel.inj startEq).2
      subst first
      exact closeZero closed (reflexive_mem demand last (Bool.and_eq_true_iff.mp accepted).2) rfl
    | cons occurrence tail =>
      have budget : Known table tail.length := fun requested a b sub checked smaller =>
        ih sub.length (by change tail.length + 1 = length at measured; omega) requested a b _ sub rfl rfl checked
      have supportedFirst : NativeDemandTyping.check profiles (.kernel first) demand = true := by
        simpa only [← startEq, Term.erase] using
          ((RewriteTrace.check_iff_first (.cons occurrence tail) demand).mp accepted).2
      have supportedLast :=
        (RewriteTrace.target_checks_of_check (.cons occurrence tail) demand accepted).2
      have firstDisjoint : NodeSet.Disjoint first.action first.condition := by
        simpa only [← startEq, Term.erase, LiteralConditionDisjoint] using (occurrence_condition_disjoint occurrence).1
      have lastDisjoint : NodeSet.Disjoint last.action last.condition :=
        target_condition_disjoint tail (occurrence_condition_disjoint occurrence).2
      have productiveEq := Term.productive_eq_of_grade (RewriteTrace.cons occurrence tail).outcomeGrade_eq
      rw [← startEq] at productiveEq
      cases productive : (Term.kernel demand first).productive with
      | false =>
        exact closed_empty closed first last (Term.empty_outcome_of_not_productive _ _ productive)
          (Term.empty_outcome_of_not_productive _ _ (productiveEq.symm.trans productive))
          firstDisjoint lastDisjoint supportedFirst supportedLast
      | true =>
        have lastProductive := productiveEq.symm.trans productive
        have literal : occurrence.left.isKernel = true := by rw [← startEq]; rfl
        obtain ⟨rule, reverse, shape⟩ := literal_occurrence occurrence literal
        subst occurrence
        have tailChecked := (Bool.and_eq_true_iff.mp accepted).2
        cases reverse
        · change Term.kernel demand first = rule.left at startEq
          obtain ⟨requestEq, firstEq⟩ := Term.kernel.inj (startEq.trans rule.sourceView.literal)
          subst demand
          subst first
          exact after_forward closed rule last tail tailChecked productive lastProductive budget
        · change Term.kernel demand first = rule.right at startEq
          let firstView : LiteralView rule.right := ⟨demand, first, startEq.symm⟩
          have requestEq : demand = rule.sourceView.demand := (congrArg Term.demand startEq).trans rule.right_demand
          subst demand
          let onward := tail.reindex rule.sourceView.literal rfl
          exact closeTwo closed (concatenate_mem rule.sourceView.demand first rule.sourceView.current last) rfl
            (closed_direct closed rule firstView).2
            (budget _ _ _ onward ((tail.check_reindex ..).trans tailChecked)
              (Nat.le_of_eq (tail.length_reindex ..)))

def kernelClosure (profiles : List (NativeTemplateInstance P)) :
    {table : Table (Witness (profiles := profiles)) // Closed (rules profiles) table} :=
  KernelRuleScan.close profiles

inductive KernelReachabilityResult (demand : Demand profiles) (first last : Kernel S) where
  | reachable (witness : Witness (.literal demand first last))
  | unreachable (refute : ∀ trace : RewriteTrace profiles (.kernel demand first) (.kernel demand last),
      trace.check demand ≠ true)

/-- A finite decision for any literal endpoints at a supplied demand.
Unsupported endpoints are automatically unreachable under the checked
trace semantics, even for an empty word. -/
def solveKernelReachability (demand : Demand profiles) (first last : Kernel S) :
    KernelReachabilityResult demand first last :=
  let fixed := kernelClosure profiles
  match found : lookup (.literal demand first last) fixed.val with
  | some witness => .reachable witness
  | none => .unreachable fun trace checked => by
    have known := closed_of_trace fixed.property first last trace checked
    rw [present, found] at known
    exact Bool.noConfusion known

end Thesis.Causality.NativeDemandEncoding
