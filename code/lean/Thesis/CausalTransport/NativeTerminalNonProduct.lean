import Thesis.CausalTransport.NativeKernelReachability

/-!
# Terminal non-product boundaries

A trace that ends at a non-product operator has a last root step. It
opens a checked primitive with literal children, followed by one shorter
trace per child at its original demand.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalNonProduct

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding KernelReachKey FiniteRuleClosure

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

/-- Locate the final root occurrence. Its suffix is entirely internal
to one outer label, and the original length accounts for this root
step separately from both other pieces. -/
theorem cutLastRoot {first last : Term profiles} (phases : RewritePhases profiles first last)
    (checked : phases.check demand = true) :
    (∃ inner : InternalRewriteTrace profiles first last,
      inner.toTrace.check demand = true ∧ inner.toTrace.length = phases.toTrace.length) ∨
    ∃ occurrence : RewriteOccurrence profiles, occurrence.context = [] ∧
      ∃ earlier : RewriteTrace profiles first occurrence.left,
      ∃ inner : InternalRewriteTrace profiles occurrence.right last,
        earlier.check demand = true ∧ occurrence.check demand = true ∧ inner.toTrace.check demand = true ∧
        earlier.length + 1 + inner.toTrace.length = phases.toTrace.length := by
  induction phases with
  | finish inner => exact Or.inl ⟨inner, checked, rfl⟩
  | root occurrence atRoot inner tail ih =>
    obtain ⟨before, atAndAfter⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨atChecked, after⟩ := Bool.and_eq_true_iff.mp atAndAfter
    rcases ih after with stays | found
    · obtain ⟨final, finalChecked, finalSize⟩ := stays
      refine Or.inr ⟨occurrence, atRoot, inner.toTrace, final, before, atChecked, finalChecked, ?_⟩
      change inner.toTrace.length + 1 + final.toTrace.length =
        (inner.toTrace.append (.cons occurrence tail.toTrace)).length
      rw [RewriteTrace.length_append, finalSize]
      change inner.toTrace.length + 1 + tail.toTrace.length = inner.toTrace.length + (tail.toTrace.length + 1)
      omega
    · obtain ⟨lastRoot, lastAtRoot, earlier, final, earlierChecked, lastChecked, finalChecked, finalSize⟩ := found
      let joined := inner.toTrace.append (.cons occurrence earlier)
      have joinedChecked : joined.check demand = true :=
        (inner.toTrace.check_append (.cons occurrence earlier) demand).trans before
      refine Or.inr ⟨lastRoot, lastAtRoot, joined, final, joinedChecked, lastChecked, finalChecked, ?_⟩
      change (inner.toTrace.append (.cons occurrence earlier)).length + 1 + final.toTrace.length =
        (inner.toTrace.append (.cons occurrence tail.toTrace)).length
      rw [RewriteTrace.length_append, RewriteTrace.length_append]
      change inner.toTrace.length + (earlier.length + 1) + 1 + final.toTrace.length =
        inner.toTrace.length + (tail.toTrace.length + 1)
      omega

private theorem forward_ending (occurrence : RewriteOccurrence profiles)
    (atRoot : occurrence.context = []) (nonProduct : occurrence.right.label.nonProductBoundary = true) :
    ∃ rule : CheckedPrimitiveRule profiles, occurrence = ⟨.primitive rule, false, []⟩ := by
  cases occurrence with
  | mk redex reversed context =>
    change context = [] at atRoot
    subst context
    cases redex with
    | primitive rule =>
      cases reversed
      · exact ⟨rule, rfl⟩
      · change rule.left.label.nonProductBoundary = true at nonProduct
        rw [rule.sourceView.literal] at nonProduct
        cases nonProduct
    | multiplyComm => cases reversed <;> cases nonProduct
    | multiplyAssoc => cases reversed <;> cases nonProduct

private def boundaryLabel (label : Symbol profiles) : Bool :=
  match label with
  | .kernel .. => true
  | _ => label.strictBoundary || label.nonProductBoundary

private theorem boundaryLabel_term (term : Term profiles) :
    boundaryLabel term.label = (term.isKernel || term.label.strictBoundary || term.label.nonProductBoundary) := by
  cases term <;> rfl

private theorem root_reaches_boundary (occurrence : RewriteOccurrence profiles) (atRoot : occurrence.context = []) :
    boundaryLabel occurrence.right.label = true := by
  cases occurrence with
  | mk redex reversed context =>
    change context = [] at atRoot
    subst context
    cases redex with
    | primitive rule =>
      cases reversed
      · change boundaryLabel rule.right.label = true
        rw [boundaryLabel_term]
        exact rule.boundary_kind
      · change boundaryLabel rule.left.label = true
        rw [rule.sourceView.literal]
        rfl
    | multiplyComm => cases reversed <;> rfl
    | multiplyAssoc => cases reversed <;> rfl

/-- Every checked kernel trace ends at a literal, a strict product or
one of the three non-product operators emitted by a ground rule. -/
theorem terminalKind {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true) :
    (last.isKernel || last.label.strictBoundary || last.label.nonProductBoundary) = true := by
  rw [← boundaryLabel_term]
  rcases cutLastRoot trace.phases ((trace.phases_check demand).trans checked) with stays | found
  · obtain ⟨inner, _, _⟩ := stays
    rw [← inner.label_eq]
    rfl
  · obtain ⟨root, atRoot, _, final, _, _, _, _⟩ := found
    rw [← final.label_eq]
    exact root_reaches_boundary root atRoot

private theorem term_demand (term : Term profiles) (checked : term.checkAnnotations demand = true) :
    term.demand = demand := by
  have root := (congrArg Term.demand ((Term.checkAnnotations_exact ..).mp checked)).symm
  rwa [Term.demand_encode] at root

/-- A non-product exit consists of a known literal prefix, one checked
forward boundary, and ordered shorter child traces. The child checker
uses each primitive's actual routed demand. -/
theorem terminalBoundary {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (boundary : last.label.nonProductBoundary = true)
    {table : Table (Witness (profiles := profiles))} (closed : Closed (KernelReachCatalogue.rules profiles) table) :
    ∃ rule : CheckedPrimitiveRule profiles, rule.sourceView.demand = demand ∧
      present table (.literal demand current rule.sourceView.current) = true ∧
      rule.right.label = last.label ∧
      ∃ children : ChildRewriteTraces profiles rule.right.children last.children,
        children.check = true ∧ children.length < trace.length := by
  rcases cutLastRoot trace.phases ((trace.phases_check demand).trans checked) with stays | found
  · obtain ⟨inner, _, _⟩ := stays
    have same := congrArg Symbol.nonProductBoundary inner.label_eq
    exact False.elim (Bool.noConfusion (same.trans boundary))
  · obtain ⟨root, atRoot, earlier, inner, earlierChecked, rootChecked, innerChecked, lengths⟩ := found
    have launches : root.right.label.nonProductBoundary = true :=
      (congrArg Symbol.nonProductBoundary inner.label_eq).trans boundary
    obtain ⟨rule, exactRoot⟩ := forward_ending root atRoot launches
    subst root
    have rootAnnotations := (Bool.and_eq_true_iff.mp rootChecked).1
    change rule.left.checkAnnotations demand = true at rootAnnotations
    have requested : rule.sourceView.demand = demand :=
      (congrArg Term.demand rule.sourceView.literal).symm.trans (term_demand rule.left rootAnnotations)
    let before := earlier.reindex rfl (rule.sourceView.literal.trans
      (congrArg (fun requested => Term.kernel requested rule.sourceView.current) requested))
    have known := closed_of_trace closed current rule.sourceView.current before
      ((earlier.check_reindex ..).trans earlierChecked)
    have final := lengths.trans (congrArg RewriteTrace.length trace.phases_toTrace)
    have smaller : inner.toTrace.length < trace.length := by omega
    refine ⟨rule, requested, known, inner.label_eq, inner.projectChildren,
      inner.check_projectChildren demand innerChecked, ?_⟩
    exact inner.length_projectChildren.symm ▸ smaller

/-- Rebuild the original root label from a checked child list. Exposing
the rebuilt term and its layout lets the finite state transition compute
the exact same summary after replacement. -/
def assembleChildren (first : Term profiles) {children : List (Term profiles)}
    (paths : ChildRewriteTraces profiles first.children children) :
    {target : Term profiles // first.label = target.label ∧ target.children = children} := by
  cases first with
  | zero requested =>
    cases paths
    exact ⟨.zero requested, rfl, rfl⟩
  | kernel requested current =>
    cases paths
    exact ⟨.kernel requested current, rfl, rfl⟩
  | marginalize requested nodes term =>
    cases paths with
    | @cons _ replacement _ _ _ rest =>
      cases rest
      exact ⟨.marginalize requested nodes replacement, rfl, rfl⟩
  | evaluateAt requested reference term =>
    cases paths with
    | @cons _ replacement _ _ _ rest =>
      cases rest
      exact ⟨.evaluateAt requested reference replacement, rfl, rfl⟩
  | add requested first second =>
    cases paths with
    | @cons _ left _ _ _ rest =>
      cases rest with
      | @cons _ right _ _ _ tail =>
        cases tail
        exact ⟨.add requested left right, rfl, rfl⟩
  | multiply requested first second =>
    cases paths with
    | @cons _ left _ _ _ rest =>
      cases rest with
      | @cons _ right _ _ _ tail =>
        cases tail
        exact ⟨.multiply requested left right, rfl, rfl⟩
  | weightedMultiply requested first second =>
    cases paths with
    | @cons _ left _ _ _ rest =>
      cases rest with
      | @cons _ right _ _ _ tail =>
        cases tail
        exact ⟨.weightedMultiply requested left right, rfl, rfl⟩
  | divide requested first second =>
    cases paths with
    | @cons _ left _ _ _ rest =>
      cases rest with
      | @cons _ right _ _ _ tail =>
        cases tail
        exact ⟨.divide requested left right, rfl, rfl⟩

end Thesis.Causality.NativeDemandEncoding.TerminalNonProduct
