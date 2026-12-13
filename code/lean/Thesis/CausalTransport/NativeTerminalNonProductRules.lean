import Thesis.CausalTransport.NativeTerminalNonProduct
import Thesis.CausalTransport.NativeTerminalSummaryKeys

/-!
# Literal and non-product terminal inference rules

Seed the exact states of the stored literal witnesses. At a primitive
operator, compose the prescribed child keys in their original order and
replay the actual child proofs after the stored literal prefix.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalNonProductRules

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding FiniteRuleClosure NativeTargetRecognition
  TerminalSummaryKeys

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

structure ChildPlan (pattern : S.Assignment → Bool) (first : List (Term profiles)) (keys : List (Key profiles)) where
  replay : Premises (Witness pattern) keys → Σ children : List (Term profiles), ChildRewriteTraces profiles first children
  states : ∀ witnesses, (replay witnesses).1.map (summarize pattern) = keys.map Key.terminal

private def prepend (pattern : S.Assignment → Bool) {first : List (Term profiles)} {keys : List (Key profiles)}
    {initial : Term profiles} {key : Key profiles}
    (same : Term.kernel key.terminal.demand key.source = initial)
    (rest : ChildPlan pattern first keys) : ChildPlan pattern (initial :: first) (key :: keys) where
  replay
    | .cons first others =>
      let replayed := rest.replay others
      ⟨first.term :: replayed.1, .cons (first.trace.reindex same rfl) replayed.2⟩
  states witnesses := by
    cases witnesses with
    | cons first others => simp only [List.map_cons, first.terminal_exact, rest.states others]

/-- Every key is checked against the literal child in its exact ordered
position, including the possibly empty demand of a weighted factor. -/
def plan? (pattern : S.Assignment → Bool) :
    (first : List (Term profiles)) → (keys : List (Key profiles)) → Option (ChildPlan pattern first keys)
  | [], [] => some ⟨fun _ => ⟨[], .nil⟩, fun _ => rfl⟩
  | initial :: rest, key :: keys => do
    let view ← initial.literal?
    if same : key.terminal.demand = view.demand ∧ key.source = view.current then
      let suffix ← plan? pattern rest keys
      some (prepend pattern (by rw [same.1, same.2, ← view.literal]) suffix)
    else none
  | _, _ => none

/-- Every checked child trace supplies one matching summary premise.
The supplied fact predicate need only handle traces up to the total
child budget, strictly shorter than the terminal derivation. -/
theorem plan_complete {first last : List (Term profiles)} (pattern : S.Assignment → Bool)
    (children : ChildRewriteTraces profiles first last) (checked : children.check = true)
    (literal : first.all Term.isKernel = true) (has : Key profiles → Prop)
    (known : ∀ requested source target (trace : RewriteTrace profiles (.kernel requested source) target),
      trace.check requested = true → trace.length ≤ children.length →
        has ⟨source, summarize pattern target⟩) :
    ∃ keys plan, plan? pattern first keys = some plan ∧
      keys.map Key.terminal = last.map (summarize pattern) ∧ ∀ key ∈ keys, has key := by
  induction children with
  | nil => exact ⟨[], _, rfl, rfl, fun _ absent => False.elim (List.not_mem_nil absent)⟩
  | @cons a b as bs trace rest ih =>
    obtain ⟨headChecked, tailChecked⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨headLiteral, tailLiteral⟩ := Bool.and_eq_true_iff.mp literal
    let view := a.literal?.get ((Term.literal?_isSome _).trans headLiteral)
    have root : a.demand = view.demand := congrArg Term.demand view.literal
    let key : Key profiles := ⟨view.current, summarize pattern b⟩
    have same : key.terminal.demand = view.demand ∧ key.source = view.current :=
      ⟨(demand_summarize pattern b).trans ((trace.demand_eq_of_check a.demand headChecked).symm.trans root), rfl⟩
    let head := trace.reindex view.literal rfl
    have headAccepted : head.check view.demand = true := by
      simpa only [head, RewriteTrace.check_reindex, ← root] using headChecked
    have headLength : head.length ≤ (ChildRewriteTraces.cons trace rest).length := by
      rw [RewriteTrace.length_reindex]
      exact Nat.le_add_right ..
    have headFound : has key := known view.demand view.current b head headAccepted headLength
    obtain ⟨keys, suffix, builtSuffix, mapped, all⟩ :=
      ih tailChecked tailLiteral (fun demand source target child accepted length =>
        known demand source target child accepted (Nat.le_trans length (Nat.le_add_left ..)))
    have atHead : a.literal? = some view := Term.literal?_of_view _ _
    have built : (plan? pattern (a :: as) (key :: keys)).isSome = true := by
      simp only [plan?, atHead, Option.bind_eq_bind, Option.bind_some, dif_pos same, builtSuffix, Option.isSome_some]
    cases builtPlan : plan? pattern (a :: as) (key :: keys) with
    | none => exact False.elim (Bool.noConfusion (builtPlan ▸ built))
    | some plan =>
      refine ⟨key :: keys, plan, builtPlan, ?_, ?_⟩
      · simp only [List.map_cons, key, mapped]
      · intro entry member
        rcases List.mem_cons.mp member with current | inTail
        · exact current.symm ▸ headFound
        · exact all entry inTail

/-- Construct one ground inference rule for a reachable primitive's
non-product operator and the listed child summary premises. The state
transition fixes the output, while rule application replays the concrete
prefix, checked primitive and all supplied child traces. -/
def boundaryRow (pattern : S.Assignment → Bool) (current : Kernel S)
    (rule : CheckedPrimitiveRule profiles) (sameDemand : rule.sourceView.demand = demand)
    (prefixWitness : KernelReachKey.Witness (.literal demand current rule.sourceView.current))
    (keys : List (Key profiles)) (plan : ChildPlan pattern rule.right.children keys)
    (output : State profiles) (computed : transition pattern rule.right.label (keys.map Key.terminal) = some output) :
    FiniteRuleClosure.Rule (Witness (profiles := profiles) pattern) where
  inputs := keys
  output := ⟨current, output⟩
  apply witnesses := by
    let replayed := plan.replay witnesses
    let rebuilt := TerminalNonProduct.assembleChildren rule.right replayed.2
    let root := rule.forward.reindex
      (congrArg (fun requested => Term.kernel requested rule.sourceView.current) sameDemand) rfl
    let suffix := RewriteTrace.fromChildren rule.right rebuilt.val rebuilt.property.1 (rebuilt.property.2.symm ▸ replayed.2)
    let trace := prefixWitness.trace.append (root.append suffix)
    have checked : trace.check demand = true :=
      (prefixWitness.trace.check_append ..).trans prefixWitness.checked
    have summaries : summarize pattern rebuilt.val = output := by
      have step := transition_summarize pattern rebuilt.val
      rw [← rebuilt.property.1, rebuilt.property.2, plan.states witnesses, computed] at step
      exact (Option.some.inj step).symm
    exact congrArg (Key.mk current) summaries ▸ witnessOfTrace pattern trace checked

def boundaryRow? (pattern : S.Assignment → Bool) (current : Kernel S)
    (rule : CheckedPrimitiveRule profiles) (sameDemand : rule.sourceView.demand = demand)
    (prefixWitness : KernelReachKey.Witness (.literal demand current rule.sourceView.current))
    (keys : List (Key profiles)) : Option (FiniteRuleClosure.Rule (Witness (profiles := profiles) pattern)) :=
  match plan? pattern rule.right.children keys with
  | none => none
  | some plan => (transition pattern rule.right.label (keys.map Key.terminal)).pbind
      fun output computed => some (boundaryRow pattern current rule sameDemand prefixWitness keys plan output computed)

/-- A successful row keeps the planned premises in their original
order. The scan can regenerate the plan from these keys. -/
theorem boundaryRow?_info (pattern : S.Assignment → Bool) (current : Kernel S)
    (rule : CheckedPrimitiveRule profiles) (sameDemand : rule.sourceView.demand = demand)
    (initial : KernelReachKey.Witness (.literal demand current rule.sourceView.current))
    (keys : List (Key profiles)) {row}
    (built : boundaryRow? pattern current rule sameDemand initial keys = some row) :
    row.inputs = keys ∧ ∃ plan, plan? pattern rule.right.children keys = some plan := by
  cases planned : plan? pattern rule.right.children keys with
  | none =>
    simp only [boundaryRow?, planned] at built
    cases built
  | some plan =>
    cases computed : transition pattern rule.right.label (keys.map Key.terminal) with
    | none =>
      simp only [boundaryRow?, planned, Option.pbind_none' computed] at built
      cases built
    | some output =>
      simp only [boundaryRow?, planned, Option.pbind_some' computed, Option.some.injEq] at built
      subst row
      exact ⟨rfl, plan, rfl⟩

/-- The finite premise list of a non-product exit can be turned into
an applicable rule of the existing witness-producing saturation type. -/
theorem boundaryRow_complete {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (boundary : last.label.nonProductBoundary = true) (pattern : S.Assignment → Bool)
    {literalTable : Table (KernelReachKey.Witness (profiles := profiles))}
    (closed : Closed (KernelReachCatalogue.rules profiles) literalTable)
    (has : Key profiles → Prop)
    (known : ∀ requested source target (child : RewriteTrace profiles (.kernel requested source) target),
      child.check requested = true → child.length < trace.length →
        has ⟨source, summarize pattern target⟩) :
    ∃ primitive : CheckedPrimitiveRule profiles, ∃ sameDemand : primitive.sourceView.demand = demand,
      ∃ prefixWitness : KernelReachKey.Witness (.literal demand current primitive.sourceView.current),
      ∃ keys row, lookup (.literal demand current primitive.sourceView.current) literalTable = some prefixWitness ∧
        boundaryRow? pattern current primitive sameDemand prefixWitness keys = some row ∧
        row.output = ⟨current, summarize pattern last⟩ ∧ ∀ key ∈ row.inputs, has key := by
  obtain ⟨primitive, sameDemand, literal, label, children, accepted, shorter⟩ :=
    TerminalNonProduct.terminalBoundary trace checked boundary closed
  obtain ⟨keys, plan, built, states, ready⟩ := plan_complete pattern children accepted primitive.kernel_boundary.2 has
    (fun requested source target child childChecked length =>
      known requested source target child childChecked (Nat.lt_of_le_of_lt length shorter))
  have computed : transition pattern primitive.right.label (keys.map Key.terminal) = some (summarize pattern last) := by
    rw [label, states, transition_summarize]
  cases stored : lookup (.literal demand current primitive.sourceView.current) literalTable with
  | none => exact False.elim (Bool.noConfusion (by simpa only [present, stored, Option.isSome_none] using literal : false = true))
  | some prefixWitness =>
    refine ⟨primitive, sameDemand, prefixWitness, keys,
      boundaryRow pattern current primitive sameDemand prefixWitness keys plan _ computed, stored, ?_, rfl, ready⟩
    simp only [boundaryRow?, built, Option.pbind_some' computed]

def literalRow (pattern : S.Assignment → Bool) (demand : Demand profiles) (current target : Kernel S)
    (witness : KernelReachKey.Witness (.literal demand current target)) :
    FiniteRuleClosure.Rule (Witness (profiles := profiles) pattern) where
  inputs := []
  output := ⟨current, summarize pattern (.kernel demand target)⟩
  apply _ := witnessOfTrace pattern witness.trace witness.checked

def literalRows (pattern : S.Assignment → Bool)
    (literalTable : Table (KernelReachKey.Witness (profiles := profiles))) :
    List (FiniteRuleClosure.Rule (Witness (profiles := profiles) pattern)) :=
  literalTable.filterMap fun entry => match entry with
    | ⟨.literal requested current target, witness⟩ => some (literalRow pattern requested current target witness)
    | ⟨.product .., _⟩ => none

/-- Every checked literal exit is already witnessed by the existing
kernel closure, so its summary is a zero-premise row. -/
theorem literalRows_complete {current : Kernel S} {target : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) target) (checked : trace.check demand = true)
    (literal : target.isKernel = true) (pattern : S.Assignment → Bool)
    {literalTable : Table (KernelReachKey.Witness (profiles := profiles))}
    (closed : Closed (KernelReachCatalogue.rules profiles) literalTable) :
    ∃ row ∈ literalRows pattern literalTable, row.inputs = [] ∧ row.output = ⟨current, summarize pattern target⟩ := by
  let endView := target.literal?.get ((Term.literal?_isSome _).trans literal)
  have requested : endView.demand = demand :=
    (congrArg Term.demand endView.literal).symm.trans (trace.demand_eq_of_check demand checked).symm
  have shape : target = .kernel demand endView.current :=
    endView.literal.trans (congrArg (fun d => Term.kernel d endView.current) requested)
  let atLiteral := trace.reindex rfl shape
  have present := closed_of_trace closed current endView.current atLiteral ((trace.check_reindex ..).trans checked)
  obtain ⟨⟨key, witness⟩, member, same⟩ := entry_of_present present
  change key = KernelReachKey.literal demand current endView.current at same
  subst key
  refine ⟨literalRow pattern demand current endView.current witness, ?_, rfl, ?_⟩
  · exact List.mem_filterMap.mpr ⟨_, member, rfl⟩
  · change Key.mk current (summarize pattern (.kernel demand endView.current)) =
      Key.mk current (summarize pattern target)
    rw [← shape]

end Thesis.Causality.NativeDemandEncoding.TerminalNonProductRules
