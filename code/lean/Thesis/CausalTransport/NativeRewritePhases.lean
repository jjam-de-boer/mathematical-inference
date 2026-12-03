import Thesis.CausalTransport.NativeRewriteTraces

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Root occurrences and internal phases of checked rewrite traces

An occurrence with an empty frame list is a root step. Between root steps
all rewrites take place in the children of one fixed outer operator.
The decomposition retains the literal endpoints and supports the
original check at the explicit demand, even for an empty phase.

An AC step at a strict product root is a root step here. The decomposition
does not assign a fixed child position through an AC rearrangement.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

namespace RewriteTrace

def append {first middle last : Term profiles} :
    RewriteTrace profiles first middle → RewriteTrace profiles middle last → RewriteTrace profiles first last
  | .nil _, tail => tail
  | .cons occurrence rest, tail => .cons occurrence (append rest tail)

theorem check_append {first middle last : Term profiles} (initial : RewriteTrace profiles first middle)
    (tail : RewriteTrace profiles middle last) (requested : Demand profiles) :
    (initial.append tail).check requested = initial.check requested := by
  rw [check_eq_first, check_eq_first]

end RewriteTrace

/-- Each occurrence in an internal phase has an explicit outer frame.
The operator at the root stays fixed throughout the phase. -/
inductive InternalRewriteTrace (profiles : List (NativeTemplateInstance P)) :
    Term profiles → Term profiles → Type where
  | nil (term) : InternalRewriteTrace profiles term term
  | cons (frame : Frame profiles) (occurrence : RewriteOccurrence profiles) {last}
      (tail : InternalRewriteTrace profiles (frame.fill occurrence.right) last) :
      InternalRewriteTrace profiles (frame.fill occurrence.left) last

namespace InternalRewriteTrace

def toTrace {first last : Term profiles} :
    InternalRewriteTrace profiles first last → RewriteTrace profiles first last
  | .nil term => .nil term
  | .cons frame occurrence tail => .cons (occurrence.under frame) tail.toTrace

private theorem frame_fill_label (frame : Frame profiles) (first last : Term profiles) :
    (frame.fill first).label = (frame.fill last).label := by
  cases frame <;> rfl

theorem label_eq {first last : Term profiles} (phase : InternalRewriteTrace profiles first last) :
    first.label = last.label := by
  induction phase with
  | nil _ => rfl
  | cons frame occurrence _ ih => exact (frame_fill_label frame occurrence.left occurrence.right).trans ih

end InternalRewriteTrace

/-- The internal prefix ends at the literal source of the following root
occurrence. Either the prefix finishes the trace or the root occurrence
is followed by another decomposition. -/
inductive RewritePhases (profiles : List (NativeTemplateInstance P)) :
    Term profiles → Term profiles → Type where
  | finish {first last} (phase : InternalRewriteTrace profiles first last) :
      RewritePhases profiles first last
  | root {first last} (occurrence : RewriteOccurrence profiles)
      (atRoot : occurrence.context = [])
      (phase : InternalRewriteTrace profiles first occurrence.left)
      (tail : RewritePhases profiles occurrence.right last) :
      RewritePhases profiles first last

namespace RewritePhases

def toTrace {first last : Term profiles} :
    RewritePhases profiles first last → RewriteTrace profiles first last
  | .finish phase => phase.toTrace
  | .root occurrence _ phase tail => phase.toTrace.append (.cons occurrence tail.toTrace)

/-- Check each phase and root boundary at the application's same demand.
An empty phase checks its one literal vertex. -/
def check {first last : Term profiles} :
    RewritePhases profiles first last → Demand profiles → Bool
  | .finish phase, requested => phase.toTrace.check requested
  | .root occurrence _ phase tail, requested =>
      phase.toTrace.check requested && (occurrence.check requested && tail.check requested)

theorem check_eq_toTrace {first last : Term profiles} (phases : RewritePhases profiles first last)
    (requested : Demand profiles) : phases.check requested = phases.toTrace.check requested := by
  induction phases with
  | finish _ => rfl
  | root occurrence _ phase tail ih =>
      change (phase.toTrace.check requested && (occurrence.check requested && tail.check requested)) =
        (phase.toTrace.append (.cons occurrence tail.toTrace)).check requested
      rw [RewriteTrace.check_append, ih]
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro checked
        exact (Bool.and_eq_true_iff.mp checked).1
      · intro checked
        have atRoot := phase.toTrace.target_checks_of_check requested checked
        have rootChecked : occurrence.check requested = true := Bool.and_eq_true_iff.mpr atRoot
        have rest := (tail.toTrace.check_iff_first requested).mpr
          (occurrence.target_checks_of_check requested rootChecked)
        exact Bool.and_eq_true_iff.mpr ⟨checked, Bool.and_eq_true_iff.mpr ⟨rootChecked, rest⟩⟩

def prepend {last : Term profiles} (frame : Frame profiles) (occurrence : RewriteOccurrence profiles) :
    RewritePhases profiles (frame.fill occurrence.right) last →
      RewritePhases profiles (frame.fill occurrence.left) last
  | .finish phase => .finish (.cons frame occurrence phase)
  | .root boundary atRoot phase tail => .root boundary atRoot (.cons frame occurrence phase) tail

theorem toTrace_prepend {last : Term profiles} (frame : Frame profiles) (occurrence : RewriteOccurrence profiles)
    (phases : RewritePhases profiles (frame.fill occurrence.right) last) :
    (phases.prepend frame occurrence).toTrace = .cons (occurrence.under frame) phases.toTrace := by
  cases phases <;> rfl

end RewritePhases

namespace RewriteTrace

/-- Read the outermost frame from each occurrence and put each consecutive
run of internal occurrences before the next root occurrence. -/
def phases {first last : Term profiles} : RewriteTrace profiles first last → RewritePhases profiles first last
  | .nil term => .finish (.nil term)
  | .cons ⟨redex, reversed, []⟩ tail =>
      .root ⟨redex, reversed, []⟩ rfl (.nil _) tail.phases
  | .cons ⟨redex, reversed, frame :: context⟩ tail =>
      tail.phases.prepend frame ⟨redex, reversed, context⟩

/-- Splitting and rejoining preserves the actual occurrence sequence.
In particular its original Boolean check is unchanged. -/
theorem phases_toTrace {first last : Term profiles} (trace : RewriteTrace profiles first last) :
    trace.phases.toTrace = trace := by
  induction trace with
  | nil _ => rfl
  | cons occurrence tail ih =>
      cases occurrence with
      | mk redex reversed context =>
          cases context with
          | nil => exact congrArg (RewriteTrace.cons _) ih
          | cons frame context =>
              change ((tail.phases).prepend frame ⟨redex, reversed, context⟩).toTrace = _
              rw [RewritePhases.toTrace_prepend]
              exact congrArg (RewriteTrace.cons ⟨redex, reversed, frame :: context⟩) ih

theorem phases_check {first last : Term profiles} (trace : RewriteTrace profiles first last)
    (requested : Demand profiles) : trace.phases.check requested = trace.check requested := by
  rw [RewritePhases.check_eq_toTrace, phases_toTrace]

end RewriteTrace

end Thesis.Causality.NativeDemandEncoding
