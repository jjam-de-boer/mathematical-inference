import Thesis.CausalTransport.NativeRewritePhases

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Locate a checked occurrence in a flattened strict product

Flatten only consecutive strict multiplication nodes. Weighted products,
divisions, and all other operators remain whole factors. Removing the
outer strict multiplication frames of a single occurrence exposes exactly
the changed block of factors and preserves the literal factors around it.
Strict commutativity and associativity preserve the factor multiset.

This describes one occurrence, so it remains valid at any nesting depth.
In particular it does not match factors from distinct intermediate trees
by their numerical values or support states.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

namespace Term

def strictFactors : Term profiles → List (Term profiles)
  | .multiply _ first second => first.strictFactors ++ second.strictFactors
  | term => [term]

end Term

/-- The factor block before and after the occurrence, together with the
remaining literal frames from the first non-product operator inward. -/
structure StrictProductFocus (profiles : List (NativeTemplateInstance P)) where
  before : List (Term profiles)
  context : List (Frame profiles)
  after : List (Term profiles)

namespace Frame

def strictProductFocus : List (Frame profiles) → StrictProductFocus profiles
  | .multiplyLeft _ fixed :: rest =>
      let focus := strictProductFocus rest
      { focus with after := focus.after ++ fixed.strictFactors }
  | .multiplyRight _ fixed :: rest =>
      let focus := strictProductFocus rest
      { focus with before := fixed.strictFactors ++ focus.before }
  | context => ⟨[], context, []⟩

theorem strictFactors_fillList (context : List (Frame profiles)) (term : Term profiles) :
    (Frame.fillList context term).strictFactors =
      (strictProductFocus context).before ++
        (Frame.fillList (strictProductFocus context).context term).strictFactors ++
        (strictProductFocus context).after := by
  induction context with
  | nil => simp only [fillList, strictProductFocus, List.nil_append, List.append_nil]
  | cons frame rest ih =>
      cases frame <;>
        simp only [fillList, strictProductFocus, List.nil_append, List.append_nil]
      case multiplyLeft | multiplyRight =>
        simp only [fill, Term.strictFactors, ih, List.append_assoc]

/-- If a frame remains, it lies inside one non-product factor. -/
theorem strictFactors_focused_nonempty (context : List (Frame profiles)) (term : Term profiles)
    (hasFrame : (strictProductFocus context).context ≠ []) :
    (Frame.fillList (strictProductFocus context).context term).strictFactors =
      [Frame.fillList (strictProductFocus context).context term] := by
  induction context with
  | nil => exact False.elim (hasFrame rfl)
  | cons frame rest ih =>
      cases frame <;> first | rfl | exact ih hasFrame

end Frame

namespace RewriteOccurrence

/-- Keep the same redex and orientation while moving from a whole term
to its changed block of strict factors. -/
def atStrictProductFocus (occurrence : RewriteOccurrence profiles) : RewriteOccurrence profiles :=
  { occurrence with context := (Frame.strictProductFocus occurrence.context).context }

theorem strictFactors_endpoints (occurrence : RewriteOccurrence profiles) :
    occurrence.left.strictFactors =
      (Frame.strictProductFocus occurrence.context).before ++ occurrence.atStrictProductFocus.left.strictFactors ++
        (Frame.strictProductFocus occurrence.context).after ∧
    occurrence.right.strictFactors =
      (Frame.strictProductFocus occurrence.context).before ++ occurrence.atStrictProductFocus.right.strictFactors ++
        (Frame.strictProductFocus occurrence.context).after :=
  ⟨Frame.strictFactors_fillList _ _, Frame.strictFactors_fillList _ _⟩

/-- Stripping strict multiplication frames requires the original support
check at the same demand. Unlike a weighted frame, each stripped frame
demands its hole at every requested cell. -/
theorem check_atStrictProductFocus (occurrence : RewriteOccurrence profiles) (requested : Demand profiles)
    (accepted : occurrence.check requested = true) :
    occurrence.atStrictProductFocus.check requested = true := by
  cases occurrence with
  | mk redex reversed context =>
    induction context with
    | nil => exact accepted
    | cons frame rest ih =>
      cases frame <;> try exact accepted
      case multiplyLeft demand fixed =>
        have inner := Frame.inner_checks_of_fill (.multiplyLeft demand fixed)
          (RewriteOccurrence.left ⟨redex, reversed, rest⟩) requested (Bool.and_eq_true_iff.mp accepted)
        exact ih (Bool.and_eq_true_iff.mpr inner)
      case multiplyRight demand fixed =>
        have inner := Frame.inner_checks_of_fill (.multiplyRight demand fixed)
          (RewriteOccurrence.left ⟨redex, reversed, rest⟩) requested (Bool.and_eq_true_iff.mp accepted)
        exact ih (Bool.and_eq_true_iff.mpr inner)

end RewriteOccurrence

namespace RewriteRedex

theorem strictFactors_multiplyComm (requested : Demand profiles)
    (first second : Term profiles) :
    List.Perm (RewriteRedex.multiplyComm requested first second).left.strictFactors
      (RewriteRedex.multiplyComm requested first second).right.strictFactors :=
  List.perm_append_comm

theorem strictFactors_multiplyAssoc (requested : Demand profiles)
    (first second third : Term profiles) :
    (RewriteRedex.multiplyAssoc requested first second third).left.strictFactors =
      (RewriteRedex.multiplyAssoc requested first second third).right.strictFactors :=
  List.append_assoc _ _ _

end RewriteRedex

end Thesis.Causality.NativeDemandEncoding
