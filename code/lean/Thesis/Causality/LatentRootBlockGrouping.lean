import Thesis.Causality.Model
import Thesis.Probability.FiniteProductGrouping

namespace Thesis.Causality

open Probability

/-!
# Group independent latent-root coordinates into supplied blocks

The owner map assigns every original root to one block. A child of that
root must have access to the block. Extra incidences in the new graph
do not affect the simulated mechanism, which projects out exactly its
old inputs. A graph-specific client must separately justify any new
incidences against its required observed projection.

The block factors are finite products of the owned old factors. Both
pointwise execution and every hard-intervention event law survive
decoding the blocks, including when a block contains no old roots.
-/

universe u v
variable {S : ObservedSignature.{u}}

/-- The data and local-read condition for grouping an existing root law. -/
structure LatentRootLayout (latent : LatentExtension.{u, v} S) where
  count : Nat
  owner : Fin latent.count → Fin count
  incident : Fin count → Fin S.count → Bool
  covers : ∀ root child, latent.incident root child = true → incident (owner root) child = true

namespace FiniteLatentSCM

variable (model : FiniteLatentSCM.{u, v} S) (layout : LatentRootLayout model.latent)

def blockGroupedLatent : LatentExtension.{u, v} S where
  count := layout.count
  Value := FiniteProductGrouping.Block model.latent.Value layout.owner
  valueEnumeration := FiniteProductGrouping.blockEnumeration layout.owner model.latent.valueEnumeration
  value_complete := FiniteProductGrouping.blockEnumeration_complete layout.owner
    model.latent.valueEnumeration model.latent.value_complete
  valueDecidableEq := FiniteProductGrouping.blockDecidableEq layout.owner model.latent.valueDecidableEq
  incident := layout.incident

/-- A child reads an old source only from that source's owned block. The
coverage field makes that whole block accessible at the child. -/
def blockGroupedInputs (child : Fin S.count)
    (inputs : (model.blockGroupedLatent layout).Inputs child) : model.latent.Inputs child :=
  fun root incident =>
    (inputs (layout.owner root) (layout.covers root child incident)) root rfl

/-- Actual independent block factors and their actual product prior are
installed. The original joint law is a proved comparison, not an input field. -/
def blockGroupedModel : FiniteLatentSCM.{u, v} S where
  latent := model.blockGroupedLatent layout
  factor := FiniteProductGrouping.factor layout.owner model.factor
  prior := FiniteProductGrouping.prior layout.owner model.factor
  product_law := FiniteProductGrouping.product_law layout.owner model.factor
  mechanism := fun child parents inputs => model.mechanism child parents (model.blockGroupedInputs layout child inputs)

def decodeRootBlocks (blocks : (model.blockGroupedLatent layout).Assignment) : model.latent.Assignment :=
  FiniteProductGrouping.decode layout.owner blocks

/-- Pointwise simulation uses the observed topological order, with exactly
the same public intervention values and no factual-equation substitution. -/
theorem blockGroupedModel_evalNodeUnder (target : (child : Fin S.count) → Option (S.Value child))
    (blocks : (model.blockGroupedLatent layout).Assignment) (child : Fin S.count) :
    (model.blockGroupedModel layout).evalNodeUnder target blocks child =
      model.evalNodeUnder target (model.decodeRootBlocks layout blocks) child := by
  rw [evalNodeUnder, evalNodeUnder]
  unfold equationUnder
  cases selected : target child with
  | some value => rfl
  | none =>
      change model.mechanism child
          (fun parent _ => (model.blockGroupedModel layout).evalNodeUnder target blocks parent)
          (fun root _ => blocks (layout.owner root) root rfl) =
        model.mechanism child
          (fun parent _ => model.evalNodeUnder target (model.decodeRootBlocks layout blocks) parent)
          (fun root _ => blocks (layout.owner root) root rfl)
      have parentsAgree :
          (fun parent (_ : S.directed parent child = true) =>
            (model.blockGroupedModel layout).evalNodeUnder target blocks parent) =
          (fun parent (_ : S.directed parent child = true) =>
            model.evalNodeUnder target (model.decodeRootBlocks layout blocks) parent) := by
        funext parent edge
        exact blockGroupedModel_evalNodeUnder target blocks parent
      rw [parentsAgree]
termination_by child.val
decreasing_by exact S.directed_earlier edge

theorem blockGroupedModel_evalUnder (target : (child : Fin S.count) → Option (S.Value child))
    (blocks : (model.blockGroupedLatent layout).Assignment) :
    (model.blockGroupedModel layout).evalUnder target blocks =
      model.evalUnder target (model.decodeRootBlocks layout blocks) := by
  funext child
  exact model.blockGroupedModel_evalNodeUnder layout target blocks child

/-- Preserve all causal event probabilities, not only factual cells or a
preselected target list. The finite source alphabets are not yet compressed. -/
theorem blockGroupedModel_interventionalValue (target : (child : Fin S.count) → Option (S.Value child))
    (event : Event S.Assignment) :
    QProb.Equiv ((model.blockGroupedModel layout).interventionalValue target event)
      (model.interventionalValue target event) := by
  have units := (model.blockGroupedModel layout).prior.probVal_congr _ _
    (fun blocks => congrArg event (model.blockGroupedModel_evalUnder layout target blocks))
  have law := FiniteProductGrouping.decoded_probVal layout.owner model.factor
    model.prior model.product_law model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq
    (fun roots => event (model.evalUnder target roots))
  exact QProb.equiv_trans ((model.blockGroupedModel layout).interventionalValue_eq target event)
    (QProb.equiv_trans units (QProb.equiv_trans law (QProb.equiv_symm (model.interventionalValue_eq target event))))

theorem blockGroupedModel_observationalValue (event : Event S.Assignment) :
    QProb.Equiv ((model.blockGroupedModel layout).observationalValue event) (model.observationalValue event) :=
  model.blockGroupedModel_interventionalValue layout (noIntervention S) event

theorem blockGroupedModel_eventPositive_iff (target : (child : Fin S.count) → Option (S.Value child))
    (evidence : Event S.Assignment) :
    ((model.blockGroupedModel layout).interventionalDist target).EventPositive evidence ↔
      (model.interventionalDist target).EventPositive evidence :=
  QProb.equiv_num_pos_iff (model.blockGroupedModel_interventionalValue layout target evidence)

end FiniteLatentSCM
end Thesis.Causality
