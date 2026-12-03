import Thesis.CausalTransport.NativeRewritePhases

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Projecting an internal phase to its children

An internal phase fixes the literal outer operator, including its
marginalization set or evaluation reference. Each step belongs to
exactly one child. Its checked outer frame recovers the demand of that
child, which may be empty under a defined zero weight.

The projected paths keep the order of steps within each child and have
the original child endpoints. Their total number of occurrences is the
length of the phase. This gives a decreasing measure when the phase was
entered by a ground expansion in a larger trace.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

private theorem demand_eq_of_annotations (term : Term profiles) (requested : Demand profiles)
    (accepted : term.checkAnnotations requested = true) : requested = term.demand := by
  have same := congrArg Term.demand ((Term.checkAnnotations_exact term requested).mp accepted)
  simpa only [Term.demand_encode] using same

private theorem check_self_of_checks (term : Term profiles) (requested : Demand profiles)
    (accepted : term.checkAnnotations requested = true ∧
      NativeDemandTyping.check profiles term.erase requested = true) :
    term.check = true := by
  have same := demand_eq_of_annotations term requested accepted.1
  subst requested
  exact Bool.and_eq_true_iff.mpr accepted

namespace RewriteTrace

def length {first last : Term profiles} : RewriteTrace profiles first last → Nat
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

theorem demand_eq_of_check {first last : Term profiles} (trace : RewriteTrace profiles first last)
    (requested : Demand profiles) (accepted : trace.check requested = true) :
    first.demand = last.demand := by
  have start := (trace.check_iff_first requested).mp accepted
  have finish := trace.target_checks_of_check requested accepted
  exact (demand_eq_of_annotations first requested start.1).symm.trans
    (demand_eq_of_annotations last requested finish.1)

end RewriteTrace

private theorem inner_check (frame : Frame profiles) (occurrence : RewriteOccurrence profiles)
    (requested : Demand profiles) (accepted : (occurrence.under frame).check requested = true) :
    occurrence.check occurrence.left.demand = true := by
  have source := Bool.and_eq_true_iff.mp accepted
  have inner := Frame.inner_checks_of_fill frame occurrence.left requested source
  exact check_self_of_checks occurrence.left _ inner

private theorem exists_frame_of_mem_children (term child : Term profiles) (member : child ∈ term.children) :
    ∃ frame : Frame profiles, frame.fill child = term := by
  cases term with
  | zero _ | kernel _ _ => exact False.elim (List.not_mem_nil member)
  | marginalize demand nodes inner =>
      have same := List.mem_singleton.mp member
      exact ⟨.marginalize demand nodes, congrArg (Term.marginalize demand nodes) same⟩
  | evaluateAt demand reference inner =>
      have same := List.mem_singleton.mp member
      exact ⟨.evaluateAt demand reference, congrArg (Term.evaluateAt demand reference) same⟩
  | add demand left right =>
      rcases List.mem_cons.mp member with same | member
      · exact ⟨.addLeft demand right, congrArg (fun t => Term.add demand t right) same⟩
      · exact ⟨.addRight demand left, congrArg (Term.add demand left) (List.mem_singleton.mp member)⟩
  | multiply demand left right =>
      rcases List.mem_cons.mp member with same | member
      · exact ⟨.multiplyLeft demand right, congrArg (fun t => Term.multiply demand t right) same⟩
      · exact ⟨.multiplyRight demand left, congrArg (Term.multiply demand left) (List.mem_singleton.mp member)⟩
  | weightedMultiply demand weight factor =>
      rcases List.mem_cons.mp member with same | member
      · exact ⟨.weightedLeft demand factor, congrArg (fun t => Term.weightedMultiply demand t factor) same⟩
      · exact ⟨.weightedRight demand weight, congrArg (Term.weightedMultiply demand weight) (List.mem_singleton.mp member)⟩
  | divide demand numerator denominator =>
      rcases List.mem_cons.mp member with same | member
      · exact ⟨.divideLeft demand denominator, congrArg (fun t => Term.divide demand t denominator) same⟩
      · exact ⟨.divideRight demand numerator, congrArg (Term.divide demand numerator) (List.mem_singleton.mp member)⟩

private theorem children_checked (term : Term profiles) (requested : Demand profiles)
    (accepted : term.checkAnnotations requested = true ∧
      NativeDemandTyping.check profiles term.erase requested = true) :
    ∀ child ∈ term.children, child.check = true := by
  intro child member
  obtain ⟨frame, same⟩ := exists_frame_of_mem_children term child member
  rw [← same] at accepted
  exact check_self_of_checks child _ (Frame.inner_checks_of_fill frame child requested accepted)

/-- One literal path per child, in the order of the outer operator's
argument list. The checker uses each initial child's own encoded demand. -/
inductive ChildRewriteTraces (profiles : List (NativeTemplateInstance P)) :
    List (Term profiles) → List (Term profiles) → Type where
  | nil : ChildRewriteTraces profiles [] []
  | cons {first last firsts lasts} (trace : RewriteTrace profiles first last)
      (rest : ChildRewriteTraces profiles firsts lasts) :
      ChildRewriteTraces profiles (first :: firsts) (last :: lasts)

namespace ChildRewriteTraces

def check {firsts lasts : List (Term profiles)} : ChildRewriteTraces profiles firsts lasts → Bool
  | .nil => true
  | .cons (first := first) trace rest => trace.check first.demand && rest.check

def length {firsts lasts : List (Term profiles)} : ChildRewriteTraces profiles firsts lasts → Nat
  | .nil => 0
  | .cons trace rest => trace.length + rest.length

def refl (terms : List (Term profiles)) : ChildRewriteTraces profiles terms terms :=
  match terms with
  | [] => .nil
  | term :: rest => .cons (.nil term) (refl rest)

theorem check_refl (terms : List (Term profiles)) (accepted : ∀ term ∈ terms, term.check = true) :
    (refl terms).check = true := by
  induction terms with
  | nil => rfl
  | cons term rest ih =>
      exact Bool.and_eq_true_iff.mpr ⟨accepted term List.mem_cons_self,
        ih (fun child listed => accepted child (List.mem_cons_of_mem term listed))⟩

theorem length_refl (terms : List (Term profiles)) : (refl terms).length = 0 := by
  induction terms with
  | nil => rfl
  | cons _ rest ih =>
      change 0 + (refl rest).length = 0
      rw [ih]

def prependFirst {firsts lasts : List (Term profiles)} (occurrence : RewriteOccurrence profiles) :
    ChildRewriteTraces profiles (occurrence.right :: firsts) lasts →
      ChildRewriteTraces profiles (occurrence.left :: firsts) lasts
  | .cons trace rest => .cons (.cons occurrence trace) rest

def prependSecond {sibling : Term profiles} {firsts lasts : List (Term profiles)}
    (occurrence : RewriteOccurrence profiles) :
    ChildRewriteTraces profiles (sibling :: occurrence.right :: firsts) lasts →
      ChildRewriteTraces profiles (sibling :: occurrence.left :: firsts) lasts
  | .cons trace rest => .cons trace (rest.prependFirst occurrence)

theorem check_prependFirst {firsts lasts : List (Term profiles)} (occurrence : RewriteOccurrence profiles)
    (tail : ChildRewriteTraces profiles (occurrence.right :: firsts) lasts)
    (accepted : occurrence.check occurrence.left.demand = true) (checked : tail.check = true) :
    (tail.prependFirst occurrence).check = true := by
  cases tail with
  | cons trace rest =>
      change ((RewriteTrace.cons occurrence trace).check occurrence.left.demand && rest.check) = true
      rw [RewriteTrace.check_eq_first]
      exact Bool.and_eq_true_iff.mpr ⟨accepted, (Bool.and_eq_true_iff.mp checked).2⟩

theorem check_prependSecond {sibling : Term profiles} {firsts lasts : List (Term profiles)}
    (occurrence : RewriteOccurrence profiles)
    (tail : ChildRewriteTraces profiles (sibling :: occurrence.right :: firsts) lasts)
    (accepted : occurrence.check occurrence.left.demand = true) (checked : tail.check = true) :
    (tail.prependSecond occurrence).check = true := by
  cases tail with
  | cons trace rest =>
      have parts := Bool.and_eq_true_iff.mp checked
      exact Bool.and_eq_true_iff.mpr ⟨parts.1, check_prependFirst occurrence rest accepted parts.2⟩

theorem length_prependFirst {firsts lasts : List (Term profiles)} (occurrence : RewriteOccurrence profiles)
    (tail : ChildRewriteTraces profiles (occurrence.right :: firsts) lasts) :
    (tail.prependFirst occurrence).length = tail.length + 1 := by
  cases tail with
  | cons trace rest =>
      change trace.length + 1 + rest.length = trace.length + rest.length + 1
      rw [Nat.add_assoc, Nat.add_comm 1 rest.length, ← Nat.add_assoc]

theorem length_prependSecond {sibling : Term profiles} {firsts lasts : List (Term profiles)}
    (occurrence : RewriteOccurrence profiles)
    (tail : ChildRewriteTraces profiles (sibling :: occurrence.right :: firsts) lasts) :
    (tail.prependSecond occurrence).length = tail.length + 1 := by
  cases tail with
  | cons trace rest =>
      change trace.length + (rest.prependFirst occurrence).length = trace.length + rest.length + 1
      rw [length_prependFirst, Nat.add_assoc]

end ChildRewriteTraces

private def projectOccurrence (frame : Frame profiles) (occurrence : RewriteOccurrence profiles)
    {lasts : List (Term profiles)}
    (tail : ChildRewriteTraces profiles (frame.fill occurrence.right).children lasts) :
    ChildRewriteTraces profiles (frame.fill occurrence.left).children lasts :=
  match frame with
  | .marginalize .. | .evaluateAt .. | .addLeft .. | .multiplyLeft .. | .weightedLeft .. | .divideLeft .. =>
      tail.prependFirst occurrence
  | .addRight .. | .multiplyRight .. | .weightedRight .. | .divideRight .. =>
      tail.prependSecond occurrence

private theorem check_projectOccurrence (frame : Frame profiles) (occurrence : RewriteOccurrence profiles)
    {lasts : List (Term profiles)}
    (tail : ChildRewriteTraces profiles (frame.fill occurrence.right).children lasts)
    (accepted : occurrence.check occurrence.left.demand = true) (checked : tail.check = true) :
    (projectOccurrence frame occurrence tail).check = true := by
  cases frame
  case marginalize | evaluateAt | addLeft | multiplyLeft | weightedLeft | divideLeft =>
    exact ChildRewriteTraces.check_prependFirst occurrence tail accepted checked
  case addRight | multiplyRight | weightedRight | divideRight =>
    exact ChildRewriteTraces.check_prependSecond occurrence tail accepted checked

private theorem length_projectOccurrence (frame : Frame profiles) (occurrence : RewriteOccurrence profiles)
    {lasts : List (Term profiles)}
    (tail : ChildRewriteTraces profiles (frame.fill occurrence.right).children lasts) :
    (projectOccurrence frame occurrence tail).length = tail.length + 1 := by
  cases frame
  case marginalize | evaluateAt | addLeft | multiplyLeft | weightedLeft | divideLeft =>
    exact ChildRewriteTraces.length_prependFirst occurrence tail
  case addRight | multiplyRight | weightedRight | divideRight =>
    exact ChildRewriteTraces.length_prependSecond occurrence tail

namespace InternalRewriteTrace

def projectChildren {first last : Term profiles} (phase : InternalRewriteTrace profiles first last) :
    ChildRewriteTraces profiles first.children last.children :=
  match phase with
  | .nil term => .refl term.children
  | .cons frame occurrence tail => projectOccurrence frame occurrence tail.projectChildren

theorem check_projectChildren {first last : Term profiles} (phase : InternalRewriteTrace profiles first last)
    (requested : Demand profiles) (accepted : phase.toTrace.check requested = true) :
    phase.projectChildren.check = true := by
  induction phase with
  | nil term =>
      exact ChildRewriteTraces.check_refl term.children
        (children_checked term requested (Bool.and_eq_true_iff.mp accepted))
  | cons frame occurrence tail ih =>
      have parts := Bool.and_eq_true_iff.mp accepted
      exact check_projectOccurrence frame occurrence tail.projectChildren
        (inner_check frame occurrence requested parts.1) (ih parts.2)

theorem length_projectChildren {first last : Term profiles} (phase : InternalRewriteTrace profiles first last) :
    phase.projectChildren.length = phase.toTrace.length := by
  induction phase with
  | nil term => exact ChildRewriteTraces.length_refl term.children
  | cons frame occurrence tail ih =>
      change (projectOccurrence frame occurrence tail.projectChildren).length = tail.toTrace.length + 1
      rw [length_projectOccurrence, ih]

end InternalRewriteTrace

end Thesis.Causality.NativeDemandEncoding
