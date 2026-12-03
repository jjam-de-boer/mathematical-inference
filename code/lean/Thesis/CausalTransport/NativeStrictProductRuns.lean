import Thesis.CausalTransport.NativeStrictProductOccurrences
import Thesis.CausalTransport.NativeRewriteBoundaries

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Flatten checked strict-product phases

A factor-list run has exactly three kinds of moves. A local occurrence
rewrites one whole factor, a checked chain leaf splits or merges two
literal kernels, and a permutation changes only the order of factors.
The context stays literal outside the changed block. All leaf and local
checks use the same outer demand carried by the strict product.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

/-- Toward the product side, the two literal outcomes are disjoint and
partition the source mask. The rule certificate retains its own graph and
support checks, including when either outcome is empty. -/
structure StrictChain (profiles : List (NativeTemplateInstance P)) (demand : Demand profiles) where
  x : NodeSet S
  y : NodeSet S
  z : NodeSet S
  w : NodeSet S
  disjoint : FourWayDisjoint x y z w
  rule : CheckedPrimitiveRule profiles
  source_eq : rule.left = .kernel demand ⟨NodeSet.union y z, x, w⟩
  target_eq : rule.right = .multiply demand
    (.kernel demand ⟨y, x, NodeSet.union z w⟩) (.kernel demand ⟨z, x, w⟩)

namespace StrictChain

variable {demand : Demand profiles}

def source (chain : StrictChain profiles demand) : Term profiles :=
  .kernel demand ⟨NodeSet.union chain.y chain.z, chain.x, chain.w⟩

def first (chain : StrictChain profiles demand) : Term profiles :=
  .kernel demand ⟨chain.y, chain.x, NodeSet.union chain.z chain.w⟩

def second (chain : StrictChain profiles demand) : Term profiles :=
  .kernel demand ⟨chain.z, chain.x, chain.w⟩

end StrictChain

inductive StrictProductMove (demand : Demand profiles) :
    List (Term profiles) → List (Term profiles) → Prop where
  | perm {source target} (order : source.Perm target) : StrictProductMove demand source target
  | focus (before after : List (Term profiles)) (occurrence : RewriteOccurrence profiles)
      (sourceFactor : occurrence.left.strictFactors = [occurrence.left])
      (targetFactor : occurrence.right.strictFactors = [occurrence.right])
      (accepted : occurrence.check demand = true) :
      StrictProductMove demand (before ++ [occurrence.left] ++ after)
        (before ++ [occurrence.right] ++ after)
  | split (before after : List (Term profiles)) (chain : StrictChain profiles demand) :
      StrictProductMove demand (before ++ [chain.source] ++ after)
        (before ++ [chain.first, chain.second] ++ after)
  | merge (before after : List (Term profiles)) (chain : StrictChain profiles demand) :
      StrictProductMove demand (before ++ [chain.first, chain.second] ++ after)
        (before ++ [chain.source] ++ after)

namespace StrictProductMove

variable {demand : Demand profiles}

theorem symm {source target : List (Term profiles)}
    (move : StrictProductMove demand source target) : StrictProductMove demand target source := by
  cases move with
  | perm order => exact .perm order.symm
  | focus before after occurrence sourceFactor targetFactor accepted =>
    have reverseAccepted : occurrence.reverse.check demand = true := by
      unfold RewriteOccurrence.check
      rw [occurrence.reverse_left]
      exact Bool.and_eq_true_iff.mpr (occurrence.target_checks_of_check demand accepted)
    simpa only [RewriteOccurrence.reverse_left, RewriteOccurrence.reverse_right] using
      StrictProductMove.focus before after occurrence.reverse
        (by rw [occurrence.reverse_left]; exact targetFactor)
        (by rw [occurrence.reverse_right]; exact sourceFactor) reverseAccepted
  | split before after chain => exact .merge before after chain
  | merge before after chain => exact .split before after chain

private theorem primitive (before after : List (Term profiles)) (rule : CheckedPrimitiveRule profiles)
    (accepted : (RewriteOccurrence.mk (.primitive rule) false []).check demand = true) :
    StrictProductMove demand (before ++ rule.left.strictFactors ++ after)
      (before ++ rule.right.strictFactors ++ after) := by
  have sourceFactor : rule.left.strictFactors = [rule.left] := by
    have isLiteral := rule.kernel_boundary.1
    cases shape : rule.left <;> try rfl
    rw [shape] at isLiteral
    exact False.elim (Bool.noConfusion isLiteral)
  cases shape : rule.right with
  | multiply label first second =>
    obtain ⟨x, y, z, w, disjoint, source, target⟩ :=
      rule.strict_product_split label first second shape
    have annotations := (Bool.and_eq_true_iff.mp accepted).1
    change rule.left.checkAnnotations demand = true at annotations
    have labelEq : rule.entry.demand = demand := by
      rw [source] at annotations
      have canonical := (Term.checkAnnotations_exact ..).mp annotations
      exact (congrArg Term.demand canonical).symm
    let chain : StrictChain profiles demand :=
      ⟨x, y, z, w, disjoint, rule, by rw [← labelEq]; exact source,
        by rw [← labelEq]; exact target⟩
    rw [chain.source_eq, shape.symm.trans chain.target_eq]
    exact .split before after chain
  | _ =>
    rw [sourceFactor]
    have targetFactor : rule.right.strictFactors = [rule.right] := by rw [shape]; rfl
    rw [← shape, targetFactor]
    exact .focus before after ⟨.primitive rule, false, []⟩ sourceFactor targetFactor accepted

private theorem root (before after : List (Term profiles)) (redex : RewriteRedex profiles)
    (accepted : (RewriteOccurrence.mk redex false []).check demand = true) :
    StrictProductMove demand (before ++ redex.left.strictFactors ++ after)
      (before ++ redex.right.strictFactors ++ after) := by
  cases redex with
  | primitive rule => exact primitive before after rule accepted
  | multiplyComm label first second =>
    exact .perm (((RewriteRedex.strictFactors_multiplyComm label first second).append_left before).append_right after)
  | multiplyAssoc label first second third =>
    rw [RewriteRedex.strictFactors_multiplyAssoc]
    exact .perm (.refl _)

/-- Classify a literal checked occurrence using its first non-product
frame, if any. A root AC rule contributes only its factor permutation. -/
theorem ofOccurrence (occurrence : RewriteOccurrence profiles)
    (accepted : occurrence.check demand = true) :
    StrictProductMove demand occurrence.left.strictFactors occurrence.right.strictFactors := by
  have ends := occurrence.strictFactors_endpoints
  rw [ends.1, ends.2]
  have focused := occurrence.check_atStrictProductFocus demand accepted
  generalize focusEq : Frame.strictProductFocus occurrence.context = focus at ends focused ⊢
  cases focus with
  | mk before context after =>
    cases occurrence with
    | mk redex reversed frames =>
      have localEq : (RewriteOccurrence.mk redex reversed frames).atStrictProductFocus =
          ⟨redex, reversed, context⟩ := by unfold RewriteOccurrence.atStrictProductFocus; rw [focusEq]
      rw [localEq] at focused ⊢
      cases context with
      | nil =>
        cases reversed
        · exact root before after redex focused
        · have rev : (RewriteOccurrence.mk redex false []).check demand = true := by
            exact Bool.and_eq_true_iff.mpr
              ((RewriteOccurrence.mk redex true []).target_checks_of_check demand focused)
          exact (root before after redex rev).symm
      | cons frame rest =>
        have nonempty : (Frame.strictProductFocus frames).context ≠ [] := by
          rw [focusEq]
          exact List.cons_ne_nil _ _
        have leftFactor := Frame.strictFactors_focused_nonempty frames
          (if reversed then redex.right else redex.left) nonempty
        have rightFactor := Frame.strictFactors_focused_nonempty frames
          (if reversed then redex.left else redex.right) nonempty
        rw [focusEq] at leftFactor rightFactor
        change (RewriteOccurrence.mk redex reversed (frame :: rest)).left.strictFactors =
          [(RewriteOccurrence.mk redex reversed (frame :: rest)).left] at leftFactor
        change (RewriteOccurrence.mk redex reversed (frame :: rest)).right.strictFactors =
          [(RewriteOccurrence.mk redex reversed (frame :: rest)).right] at rightFactor
        rw [leftFactor, rightFactor]
        exact .focus before after ⟨redex, reversed, frame :: rest⟩ leftFactor rightFactor focused

end StrictProductMove

/-- A finite multiset run, using concrete list representatives and
retaining literal occurrences for the steps that change factors. -/
inductive StrictProductRun (demand : Demand profiles) :
    List (Term profiles) → List (Term profiles) → Prop where
  | nil (factors : List (Term profiles)) : StrictProductRun demand factors factors
  | cons {first next last} (step : StrictProductMove demand first next)
      (rest : StrictProductRun demand next last) : StrictProductRun demand first last

theorem RewriteTrace.strictProductRun {first last : Term profiles}
    (trace : RewriteTrace profiles first last) (demand : Demand profiles)
    (accepted : trace.check demand = true) :
    StrictProductRun demand first.strictFactors last.strictFactors := by
  induction trace with
  | nil => exact .nil _
  | cons occurrence rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp accepted
    exact .cons (.ofOccurrence occurrence head) (ih tail)

end Thesis.Causality.NativeDemandEncoding
