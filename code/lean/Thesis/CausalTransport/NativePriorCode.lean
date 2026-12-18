import Thesis.CausalTransport.BoundedNativeCatalogue
import Thesis.Probability.Distros.FixedWidthPriorCode

/-!
# Decodable descriptions for bounded native causal models

A graph projection is declared first. Catalogue addresses describe its
compatible finite mechanism templates, value conversions and independent
source factor laws under explicit alphabet and denominator bounds. A
decoded address carries the actual native model, with the original
projection and factor proofs. This language is conditional on the
graph and the bounds. Its address lengths by themselves give no
preference among same-width descriptions.
-/

namespace Thesis.Causality.FiniteLatentProjection

open Probability Probability.Distros
open Probability.Distros.PrefixPriorCode

variable {S : ObservedSignature.{0}}

/-- Complete fixed-width addresses of the bounded catalogue. Extra
addresses are rejected. Repetition and semantic identities are kept
until a declared map pushes the prior to model classes. -/
def nativePriorCode (P : FiniteLatentProjection S) (nodes sources denominators : Nat) :
    Tree (NativeTemplateInstance P) :=
  Tree.forCatalogue (P.boundedNativeCatalogue nodes sources denominators)

theorem nativePriorCode_decode_mem (P : FiniteLatentProjection S) (nodes sources denominators : Nat)
    {word : List Bool} {entry : NativeTemplateInstance P}
    (decoded : (P.nativePriorCode nodes sources denominators).decode word = some entry) :
    entry ∈ P.boundedNativeCatalogue nodes sources denominators :=
  (Tree.mem_catalogue_iff_decoded _ _).mpr ⟨word, decoded⟩

theorem nativePriorCode_decode_bounds (P : FiniteLatentProjection S) (nodes sources denominators : Nat)
    {word : List Bool} {entry : NativeTemplateInstance P}
    (decoded : (P.nativePriorCode nodes sources denominators).decode word = some entry) :
    (∀ vertex, entry.template.entry.shape.nodeCard vertex ≤ nodes) ∧
      (∀ vertex, entry.template.entry.shape.sourceCard vertex ≤ sources) ∧
        ∀ vertex, (entry.factors vertex).den ≤ denominators := by
  have listed := P.nativePriorCode_decode_mem nodes sources denominators decoded
  have template := P.boundedNativeCatalogue_template_mem nodes sources denominators entry listed
  have shape := P.hiddenDAG.nativeTemplateCatalogue_bounded_of_mem nodes sources entry.template template
  exact ⟨shape.1, shape.2, P.boundedNativeCatalogue_factor_den nodes sources denominators entry listed⟩

/-- All native instances with the declared bounds have a description
of their canonical factor presentation. This preserves the native
interventional law for every setting and event. -/
theorem nativePriorCode_complete (P : FiniteLatentProjection S) (nodes sources denominators : Nat)
    (entry : NativeTemplateInstance P)
    (nodeBound : ∀ vertex, entry.template.entry.shape.nodeCard vertex ≤ nodes)
    (sourceBound : ∀ vertex, entry.template.entry.shape.sourceCard vertex ≤ sources)
    (denominatorBound : ∀ vertex, (entry.factors vertex).den ≤ denominators) :
    (∃ word, (P.nativePriorCode nodes sources denominators).decode word = some entry.canonical) ∧
      ∀ intervention : HardIntervention S, ∀ event : Event S.Assignment,
        QProb.Equiv (entry.canonical.model.interventionalValue intervention event)
          (entry.model.interventionalValue intervention event) :=
  ⟨(Tree.mem_catalogue_iff_decoded _ _).mp
      (P.canonical_mem_boundedNativeCatalogue_of_bounds nodes sources denominators entry
        nodeBound sourceBound denominatorBound),
    entry.canonical_interventionalValue⟩

end Thesis.Causality.FiniteLatentProjection
