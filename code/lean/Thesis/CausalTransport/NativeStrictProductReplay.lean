import Thesis.CausalTransport.NativeStrictProductRuns

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Replay a strict-product factor run

A nonempty factor list represents a right-associated strict product, with
no added unit. Every list permutation is realized by literal associativity
and commutativity steps. To replay a local move, expose its block by
reassociation, run the supplied occurrence inside the surrounding factors,
and regroup. Validity is then inherited from the actual checked source.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

namespace RewriteTrace

def single (occurrence : RewriteOccurrence profiles) :
    RewriteTrace profiles occurrence.left occurrence.right :=
  .cons occurrence (.nil _)

def under (frame : Frame profiles) {source target : Term profiles} :
    RewriteTrace profiles source target → RewriteTrace profiles (frame.fill source) (frame.fill target)
  | .nil _ => .nil _
  | .cons step rest => .cons (step.under frame) (under frame rest)

def reverse {source target : Term profiles} :
    RewriteTrace profiles source target → RewriteTrace profiles target source
  | .nil _ => .nil _
  | .cons step rest => (reverse rest).append
      ((single step.reverse).reindex step.reverse_left step.reverse_right)

end RewriteTrace

namespace Term

/-- Only nonempty lists are replayed. A caller supplies the unit
representative in the separate case where every factor has been elided. -/
def strictProduct (demand : Demand profiles) : List (Term profiles) → Term profiles
  | [] => .kernel demand ⟨NodeSet.empty, NodeSet.empty, NodeSet.empty⟩
  | [factor] => factor
  | first :: second :: rest => .multiply demand first (strictProduct demand (second :: rest))

private def regroup (demand : Demand profiles) (left right : List (Term profiles))
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ []) :
    RewriteTrace profiles (.multiply demand (strictProduct demand left) (strictProduct demand right))
      (strictProduct demand (left ++ right)) :=
  match left with
  | [] => False.elim (leftNonempty rfl)
  | [_] =>
    match right with
    | [] => False.elim (rightNonempty rfl)
    | _ :: _ => .nil _
  | first :: second :: rest =>
    let assoc : RewriteOccurrence profiles :=
      ⟨.multiplyAssoc demand first (strictProduct demand (second :: rest)) (strictProduct demand right), false, []⟩
    (RewriteTrace.single assoc).append
      ((regroup demand (second :: rest) right (List.cons_ne_nil _ _) rightNonempty).under
        (.multiplyRight demand first))
termination_by structural left

/-- Expose a contiguous nonempty block in a product of the supplied
factors. The input block trace uses the precise right-associated syntax. -/
private def replayBlock (demand : Demand profiles) (before after : List (Term profiles))
    {source target : List (Term profiles)} (sourceNonempty : source ≠ []) (targetNonempty : target ≠ [])
    (trace : RewriteTrace profiles (strictProduct demand source) (strictProduct demand target)) :
    RewriteTrace profiles (strictProduct demand (before ++ source ++ after))
      (strictProduct demand (before ++ target ++ after)) := by
  cases before with
  | nil =>
    cases after with
    | nil =>
      exact trace.reindex (congrArg (strictProduct demand) (List.append_nil source).symm)
        (congrArg (strictProduct demand) (List.append_nil target).symm)
    | cons first rest =>
      exact (regroup demand source (first :: rest) sourceNonempty (List.cons_ne_nil _ _)).reverse.append
        ((trace.under (.multiplyLeft demand (strictProduct demand (first :: rest)))).append
          (regroup demand target (first :: rest) targetNonempty (List.cons_ne_nil _ _)))
  | cons first rest =>
    let before := first :: rest
    have sn : before ++ source ≠ [] := List.cons_ne_nil _ _
    have tn : before ++ target ≠ [] := List.cons_ne_nil _ _
    let withBefore := (regroup demand before source (List.cons_ne_nil _ _) sourceNonempty).reverse.append
      ((trace.under (.multiplyRight demand (strictProduct demand before))).append
        (regroup demand before target (List.cons_ne_nil _ _) targetNonempty))
    cases after with
    | nil =>
      exact withBefore.reindex (congrArg (strictProduct demand) (List.append_nil _).symm)
        (congrArg (strictProduct demand) (List.append_nil _).symm)
    | cons next rest =>
      exact (regroup demand (before ++ source) (next :: rest) sn (List.cons_ne_nil _ _)).reverse.append
        ((withBefore.under (.multiplyLeft demand (strictProduct demand (next :: rest)))).append
          (regroup demand (before ++ target) (next :: rest) tn (List.cons_ne_nil _ _)))

private theorem replayPerm (demand : Demand profiles) {source target : List (Term profiles)}
    (order : source.Perm target) :
    Nonempty (RewriteTrace profiles (strictProduct demand source) (strictProduct demand target)) := by
  induction order with
  | nil => exact ⟨.nil _⟩
  | @cons first source target order ih =>
    obtain ⟨trace⟩ := ih
    cases source with
    | nil =>
      have empty := order.symm.eq_nil
      subst target
      exact ⟨.nil _⟩
    | cons head rest =>
      cases target with
      | nil => exact False.elim ((List.cons_ne_nil _ _) (order.eq_nil))
      | cons next suffix => exact ⟨trace.under (.multiplyRight demand first)⟩
  | swap first second rest =>
    let swap : RewriteOccurrence profiles := ⟨.multiplyComm demand second first, false, []⟩
    exact ⟨replayBlock demand [] rest (source := [second, first]) (target := [first, second])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (RewriteTrace.single swap)⟩
  | trans _ _ leftIH rightIH =>
    obtain ⟨left⟩ := leftIH
    obtain ⟨right⟩ := rightIH
    exact ⟨left.append right⟩

end Term

namespace StrictProductMove

/-- Rebuild the multiplication tree around the exact move. Source
verification is separate so it is still required for an empty run. -/
theorem replay {demand : Demand profiles} {source target : List (Term profiles)}
    (step : StrictProductMove demand source target) :
    Nonempty (RewriteTrace profiles (Term.strictProduct demand source) (Term.strictProduct demand target)) := by
  cases step with
  | perm order => exact Term.replayPerm demand order
  | focus before after occurrence _ _ _ =>
    exact ⟨Term.replayBlock demand before after (source := [occurrence.left]) (target := [occurrence.right])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (.single occurrence)⟩
  | split before after chain =>
    let single := RewriteTrace.single (⟨.primitive chain.rule, false, []⟩ : RewriteOccurrence profiles)
    exact ⟨Term.replayBlock demand before after (source := [chain.source]) (target := [chain.first, chain.second])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (single.reindex chain.source_eq chain.target_eq)⟩
  | merge before after chain =>
    let single := RewriteTrace.single (⟨.primitive chain.rule, false, []⟩ : RewriteOccurrence profiles)
    exact ⟨Term.replayBlock demand before after (source := [chain.first, chain.second]) (target := [chain.source])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (single.reindex chain.source_eq chain.target_eq).reverse⟩

end StrictProductMove

namespace StrictProductRun

theorem replay {demand : Demand profiles} {source target : List (Term profiles)}
    (run : StrictProductRun demand source target)
    (accepted : (RewriteTrace.nil (Term.strictProduct demand source)).check demand = true) :
    ∃ trace : RewriteTrace profiles (Term.strictProduct demand source) (Term.strictProduct demand target),
      trace.check demand = true := by
  suffices Nonempty (RewriteTrace profiles (Term.strictProduct demand source) (Term.strictProduct demand target)) by
    obtain ⟨trace⟩ := this
    exact ⟨trace, (trace.check_eq_first demand).trans accepted⟩
  clear accepted
  induction run with
  | nil => exact ⟨.nil _⟩
  | cons step _ ih =>
    obtain ⟨head⟩ := step.replay
    obtain ⟨tail⟩ := ih
    exact ⟨head.append tail⟩

end StrictProductRun

end Thesis.Causality.NativeDemandEncoding
