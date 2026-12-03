import Thesis.CausalTransport.NativeRewritePhases

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Literal kernel boundaries of ground rewrites

Every forward checked primitive begins at a literal kernel. A primitive
that creates an operator places literal kernels in its children. The
only primitive that creates a strict product is the ordinary chain
rule, whose two outcome sets partition the original outcome.
Reversal exchanges the same exact boundaries.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

namespace Term

def isKernel : Term profiles → Bool
  | .kernel .. => true
  | _ => false

end Term

private theorem reflected_kernel_boundary {left right : ProbabilityTerm S}
    (derivation : DoCalculusDerivation P.observedGraph left right)
    (reflected : (ProbabilityCode.reflectPrimitive? derivation).isSome = true)
    (requested : Demand profiles) :
    (Term.encode profiles left requested).isKernel = true ∧
      (Term.encode profiles right requested).children.all Term.isKernel = true := by
  cases derivation <;> first | exact ⟨rfl, rfl⟩ | exact False.elim (Bool.noConfusion reflected)

private theorem reflected_strict_product {left right : ProbabilityTerm S}
    (derivation : DoCalculusDerivation P.observedGraph left right)
    (reflected : (ProbabilityCode.reflectPrimitive? derivation).isSome = true)
    (requested actual : Demand profiles) (first second : Term profiles)
    (shape : Term.encode profiles right requested = .multiply actual first second) :
    ∃ x y z w : NodeSet S, FourWayDisjoint x y z w ∧
      Term.encode profiles left requested = .kernel requested ⟨NodeSet.union y z, x, w⟩ ∧
      Term.encode profiles right requested =
        .multiply requested (.kernel requested ⟨y, x, NodeSet.union z w⟩) (.kernel requested ⟨z, x, w⟩) := by
  cases derivation
  case chain x y z w disjoint => exact ⟨x, y, z, w, disjoint, rfl, rfl⟩
  all_goals first | exact False.elim (Bool.noConfusion reflected) | cases shape

namespace CheckedPrimitiveRule

theorem kernel_boundary (rule : CheckedPrimitiveRule profiles) :
    rule.left.isKernel = true ∧ rule.right.children.all Term.isKernel = true :=
  reflected_kernel_boundary rule.entry.checked.derivation
    (ProbabilityCode.checkPrimitive_reflects _ _ _ _ rule.entry.decoded) rule.entry.demand

/-- A ground expansion into a strict product is the checked chain split.
In particular, one empty piece leaves the other outcome set intact. -/
theorem strict_product_split (rule : CheckedPrimitiveRule profiles)
    (actual : Demand profiles) (first second : Term profiles)
    (shape : rule.right = .multiply actual first second) :
    ∃ x y z w : NodeSet S, FourWayDisjoint x y z w ∧
      rule.left = .kernel rule.entry.demand ⟨NodeSet.union y z, x, w⟩ ∧
      rule.right =
        .multiply rule.entry.demand (.kernel rule.entry.demand ⟨y, x, NodeSet.union z w⟩)
          (.kernel rule.entry.demand ⟨z, x, w⟩) :=
  reflected_strict_product rule.entry.checked.derivation
    (ProbabilityCode.checkPrimitive_reflects _ _ _ _ rule.entry.decoded) rule.entry.demand actual first second shape

end CheckedPrimitiveRule
end Thesis.Causality.NativeDemandEncoding
