import Thesis.CausalTransport.NativeKernelReachabilityKeys

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping
open KernelReachKey

/-!
# Replay finite kernel boundary rules

This module turns the existing checked primitive catalogue into witness
constructors. A pair of root boundaries with the same operator can be
joined by literal child traces. Each child premise is keyed by its own
demand, and replay checks the original surrounding term.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

structure LiteralView (term : Term profiles) where
  demand : Demand profiles
  current : Kernel S
  literal : term = .kernel demand current

def Term.literal? : (term : Term profiles) → Option (LiteralView term)
  | .kernel demand current => some ⟨demand, current, rfl⟩
  | _ => none

theorem Term.literal?_isSome (term : Term profiles) : term.literal?.isSome = term.isKernel := by
  cases term <;> rfl

theorem Term.literal?_of_view (term : Term profiles) (view : LiteralView term) :
    term.literal? = some view := by
  cases view with
  | mk demand current literal =>
    cases literal
    rfl

def CheckedPrimitiveRule.sourceView (rule : CheckedPrimitiveRule profiles) : LiteralView rule.left :=
  rule.left.literal?.get ((Term.literal?_isSome _).trans rule.kernel_boundary.1)

theorem CheckedPrimitiveRule.sourceView_demand (rule : CheckedPrimitiveRule profiles) :
    rule.sourceView.demand = rule.entry.demand := by
  have same := congrArg Term.demand rule.sourceView.literal
  exact same.symm.trans (Term.demand_encode ..)

def CheckedPrimitiveRule.forward (rule : CheckedPrimitiveRule profiles) :
    RewriteTrace profiles (.kernel rule.sourceView.demand rule.sourceView.current) rule.right :=
  (RewriteTrace.single (⟨.primitive rule, false, []⟩ : RewriteOccurrence profiles)).reindex
    rule.sourceView.literal rfl

theorem CheckedPrimitiveRule.forward_checked (rule : CheckedPrimitiveRule profiles) :
    rule.forward.check rule.sourceView.demand = true := by
  rw [forward, RewriteTrace.check_reindex, RewriteTrace.check_eq_first, sourceView_demand]
  exact Bool.and_eq_true_iff.mpr ⟨Term.checkAnnotations_encode ..,
    by
      change NativeDemandTyping.check profiles (Term.encode profiles rule.entry.checked.left rule.entry.demand).erase
        rule.entry.demand = true
      rw [Term.erase_encode]
      exact (Bool.and_eq_true_iff.mp rule.entry.endpoints_checked).1⟩


def LiteralConditionDisjoint : ProbabilityTerm S → Prop
  | .kernel current => NodeSet.Disjoint current.action current.condition
  | _ => True

private theorem reflected_kernel_disjoint {left right : ProbabilityTerm S}
    (derivation : DoCalculusDerivation P.observedGraph left right)
    (reflected : (ProbabilityCode.reflectPrimitive? derivation).isSome = true) :
    LiteralConditionDisjoint left ∧ LiteralConditionDisjoint right := by
  cases derivation <;> try exact False.elim (Bool.noConfusion reflected)
  case doRule application =>
    cases application with
    | rule1 x y z w disjoint _ => exact ⟨NodeSet.disjoint_union_of disjoint.xz disjoint.xw, disjoint.xw⟩
    | rule2 x y z w disjoint _ => exact ⟨NodeSet.disjoint_union_left_of disjoint.xw disjoint.zw,
        NodeSet.disjoint_union_of disjoint.xz disjoint.xw⟩
    | rule3 x y z w disjoint _ => exact ⟨NodeSet.disjoint_union_left_of disjoint.xw disjoint.zw, disjoint.xw⟩
  case marginalization x y z w disjoint | chain x y z w disjoint | weightedChain x y z w disjoint =>
    exact ⟨disjoint.xw, trivial⟩
  case conditioning x y z w disjoint => exact ⟨NodeSet.disjoint_union_of disjoint.xz disjoint.xw, trivial⟩

theorem CheckedPrimitiveRule.kernel_disjoint (rule : CheckedPrimitiveRule profiles) :
    LiteralConditionDisjoint rule.left.erase ∧ LiteralConditionDisjoint rule.right.erase := by
  unfold CheckedPrimitiveRule.left CheckedPrimitiveRule.right
  rw [Term.erase_encode, Term.erase_encode]
  exact reflected_kernel_disjoint rule.entry.checked.derivation
    (ProbabilityCode.checkPrimitive_reflects _ _ _ _ rule.entry.decoded)

def Symbol.nonProductBoundary : Symbol profiles → Bool
  | .marginalize .. | .weightedMultiply .. | .divide .. => true
  | _ => false

def Symbol.strictBoundary : Symbol profiles → Bool
  | .multiply .. => true
  | _ => false

private theorem reflected_boundary_kind {left right : ProbabilityTerm S}
    (derivation : DoCalculusDerivation P.observedGraph left right)
    (reflected : (ProbabilityCode.reflectPrimitive? derivation).isSome = true)
    (requested : Demand profiles) :
    let term := Term.encode profiles right requested
    (term.isKernel || term.label.strictBoundary || term.label.nonProductBoundary) = true := by
  cases derivation <;> first | rfl | exact False.elim (Bool.noConfusion reflected)

theorem CheckedPrimitiveRule.boundary_kind (rule : CheckedPrimitiveRule profiles) :
    (rule.right.isKernel || rule.right.label.strictBoundary || rule.right.label.nonProductBoundary) = true :=
  reflected_boundary_kind rule.entry.checked.derivation
    (ProbabilityCode.checkPrimitive_reflects _ _ _ _ rule.entry.decoded) _

/-- Two occurrences with the same root label can be joined using exactly
one trace per aligned child. Replaying a left child before the right
child still retains the canonical routed demand at every occurrence. -/
def RewriteTrace.fromChildren (first last : Term profiles) (same : first.label = last.label)
    (children : ChildRewriteTraces profiles first.children last.children) :
    RewriteTrace profiles first last := by
  cases first <;> cases last <;> cases same
  case zero.zero | kernel.kernel => exact .nil _
  case marginalize.marginalize =>
    cases children with
    | cons trace _ => exact trace.under (.marginalize _ _)
  case evaluateAt.evaluateAt =>
    cases children with
    | cons trace _ => exact trace.under (.evaluateAt _ _)
  case add.add =>
    cases children with
    | cons left rest =>
      cases rest with
      | cons right _ => exact (left.under (.addLeft _ _)).append (right.under (.addRight _ _))
  case multiply.multiply =>
    cases children with
    | cons left rest =>
      cases rest with
      | cons right _ => exact (left.under (.multiplyLeft _ _)).append (right.under (.multiplyRight _ _))
  case weightedMultiply.weightedMultiply =>
    cases children with
    | cons left rest =>
      cases rest with
      | cons right _ => exact (left.under (.weightedLeft _ _)).append (right.under (.weightedRight _ _))
  case divide.divide =>
    cases children with
    | cons left rest =>
      cases rest with
      | cons right _ => exact (left.under (.divideLeft _ _)).append (right.under (.divideRight _ _))

structure ChildPlan (first last : List (Term profiles)) where
  premises : List (KernelReachKey profiles)
  replay : FiniteRuleClosure.Premises Witness premises → ChildRewriteTraces profiles first last

def childPlan? : (first last : List (Term profiles)) → Option (ChildPlan first last)
  | [], [] => some ⟨[], fun _ => .nil⟩
  | a :: as, b :: bs => do
    let x ← a.literal?
    let y ← b.literal?
    let rest ← childPlan? as bs
    if same : x.demand = y.demand then
      some ⟨.literal x.demand x.current y.current :: rest.premises, fun
        | .cons witness others =>
          .cons (witness.trace.reindex x.literal.symm
            (y.literal.trans (congrArg (fun demand => Term.kernel demand y.current) same.symm)).symm)
            (rest.replay others)⟩
    else none
  | _, _ => none

/-- Every checked child trace contributes a literal premise with length
at most the total projected length. This holds for an empty child demand
and for the empty list of children. -/
theorem childPlan?_complete {R : KernelReachKey profiles → Prop} {first last : List (Term profiles)} (traces : ChildRewriteTraces profiles first last)
    (checked : traces.check = true) (firstLiteral : first.all Term.isKernel = true)
    (lastLiteral : last.all Term.isKernel = true)
    (known : ∀ (requested : Demand profiles) (a b : Kernel S)
      (trace : RewriteTrace profiles (.kernel requested a) (.kernel requested b)),
      trace.check requested = true → trace.length ≤ traces.length →
        R (KernelReachKey.literal requested a b)) :
    ∃ plan, childPlan? first last = some plan ∧ ∀ key ∈ plan.premises, R key := by
  induction traces with
  | nil => exact ⟨_, rfl, fun _ member => False.elim (List.not_mem_nil member)⟩
  | @cons a b as bs trace rest ih =>
    obtain ⟨headChecked, tailChecked⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨aLiteral, asLiteral⟩ := Bool.and_eq_true_iff.mp firstLiteral
    obtain ⟨bLiteral, bsLiteral⟩ := Bool.and_eq_true_iff.mp lastLiteral
    let x := a.literal?.get ((Term.literal?_isSome _).trans aLiteral)
    let y := b.literal?.get ((Term.literal?_isSome _).trans bLiteral)
    have demandEq : a.demand = b.demand := trace.demand_eq_of_check a.demand headChecked
    have same : x.demand = y.demand :=
      (congrArg Term.demand x.literal).symm.trans (demandEq.trans (congrArg Term.demand y.literal))
    let head := trace.reindex x.literal
      (y.literal.trans (congrArg (fun demand => Term.kernel demand y.current) same.symm))
    have headOK : head.check x.demand = true := by
      have rootEq : a.demand = x.demand := congrArg Term.demand x.literal
      simpa only [head, RewriteTrace.check_reindex, ← rootEq] using headChecked
    have headLen : head.length ≤ (ChildRewriteTraces.cons trace rest).length := by
      simp only [head, RewriteTrace.length_reindex, ChildRewriteTraces.length]
      exact Nat.le_add_right ..
    obtain ⟨plan, tailPlan, premises⟩ := ih tailChecked asLiteral bsLiteral (fun demand a b trace accepted length =>
      known demand a b trace accepted (Nat.le_trans length (Nat.le_add_left ..)))
    have built : a.literal? = some x := Term.literal?_of_view _ _
    have builtRight : b.literal? = some y := Term.literal?_of_view _ _
    unfold childPlan?
    simp only [built, builtRight, tailPlan, Option.bind_eq_bind, Option.bind_some, dif_pos same, Option.some.injEq,
      exists_eq_left', List.mem_cons]
    intro key member
    rcases member with headKey | inTail
    · subst key
      exact known _ _ _ head headOK headLen
    · exact premises key inTail

end Thesis.Causality.NativeDemandEncoding
