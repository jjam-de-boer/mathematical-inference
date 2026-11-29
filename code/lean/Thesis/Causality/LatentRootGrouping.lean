import Thesis.Causality.CliqueRootGraph
import Thesis.Causality.LatentRootBlockGrouping

namespace Thesis.Causality

open Probability

/-!
# Group arbitrary latent roots into the fixed clique-root incidence slots

For an input model with the stated observed projection, every root's actual
child mask is a bidirected clique. Compute that mask's index in the graph's
fixed list, then group exactly the old coordinates with that index. The
probability adapter constructs complete independent block factors; it does
not replace a multi-child cause by independent pair causes or identify the
different coordinates which happen to share a block.

The new mechanism recovers each old input from its one owned block, which
is an allowed input at every original child. Structural recursion proves
evaluation preservation for every block assignment and hard intervention.
The full decoded prior law then gives every interventional event probability,
including zero cells, without observational positivity or a canonical-root
premise. Empty/private masks remain available as in the graph construction.

This produces a latent-root SCM with a graph-fixed number of roots. Realizing
it as a `FiniteHiddenDAGSCM` on `cliqueRootProjection` is proved separately in
the downstream `CliqueRootNative` adapter. `ProjectionTemplateRepresentation`
then applies bounded native-template coverage to that actual realization.
-/

universe u v
variable {S : ObservedSignature.{u}}

namespace FiniteLatentSCM

variable (model : FiniteLatentSCM.{u, v} S) (graph : ObservedGraph S)
variable (projected : ∀ left right, model.latent.projectedBidirected left right = graph.bidirected left right)

include projected in
theorem rootChildMask_isClique (root : Fin model.latent.count) : graph.IsClique (model.latent.incident root) := by
  intro left right leftIncident rightIncident different
  rw [← projected left right]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨?_, (finAny_eq_true_iff _).mpr ⟨root, Bool.and_eq_true_iff.mpr ⟨leftIncident, rightIncident⟩⟩⟩
  cases tested : Nat.beq left.val right.val with
  | false => rfl
  | true => exact False.elim (different (Fin.ext (Nat.eq_of_beq_eq_true tested)))

/-- The old child mask is data, so its exact finite-list index is computed.
No root, mask, source value or group is extracted from a bare existence proof. -/
def cliqueGroupOwner (root : Fin model.latent.count) : Fin graph.cliqueRootCount :=
  graph.cliqueRootOf (model.latent.incident root) (model.rootChildMask_isClique graph projected root)

theorem cliqueGroupOwner_mask (root : Fin model.latent.count) :
    graph.cliqueRootMask (model.cliqueGroupOwner graph projected root) = model.latent.incident root :=
  graph.cliqueRootMask_of _ (model.rootChildMask_isClique graph projected root)

def cliqueRootLayout : LatentRootLayout model.latent where
  count := graph.cliqueRootCount
  owner := model.cliqueGroupOwner graph projected
  incident := graph.cliqueRootMask
  covers := by
    intro root child present
    rw [model.cliqueGroupOwner_mask graph projected root]
    exact present

def cliqueGroupedLatent : LatentExtension.{u, v} S :=
  model.blockGroupedLatent (model.cliqueRootLayout graph projected)

def cliqueGroupedInputs (child : Fin S.count)
    (inputs : (model.cliqueGroupedLatent graph projected).Inputs child) : model.latent.Inputs child :=
  model.blockGroupedInputs (model.cliqueRootLayout graph projected) child inputs

def cliqueGroupedModel : FiniteLatentSCM.{u, v} S :=
  model.blockGroupedModel (model.cliqueRootLayout graph projected)

theorem cliqueGroupedModel_projectedGraph (left right : Fin S.count) :
    (model.cliqueGroupedModel graph projected).latent.projectedBidirected left right = graph.bidirected left right :=
  graph.cliqueRootIncident_projected left right

def decodeCliqueGroups (blocks : (model.cliqueGroupedLatent graph projected).Assignment) : model.latent.Assignment :=
  model.decodeRootBlocks (model.cliqueRootLayout graph projected) blocks

theorem cliqueGroupedModel_evalNodeUnder (target : (child : Fin S.count) → Option (S.Value child))
    (blocks : (model.cliqueGroupedLatent graph projected).Assignment) (child : Fin S.count) :
    (model.cliqueGroupedModel graph projected).evalNodeUnder target blocks child =
      model.evalNodeUnder target (model.decodeCliqueGroups graph projected blocks) child :=
  model.blockGroupedModel_evalNodeUnder (model.cliqueRootLayout graph projected) target blocks child

theorem cliqueGroupedModel_evalUnder (target : (child : Fin S.count) → Option (S.Value child))
    (blocks : (model.cliqueGroupedLatent graph projected).Assignment) :
    (model.cliqueGroupedModel graph projected).evalUnder target blocks =
      model.evalUnder target (model.decodeCliqueGroups graph projected blocks) :=
  model.blockGroupedModel_evalUnder (model.cliqueRootLayout graph projected) target blocks

theorem cliqueGroupedModel_interventionalValue (target : (child : Fin S.count) → Option (S.Value child))
    (event : Event S.Assignment) :
    QProb.Equiv ((model.cliqueGroupedModel graph projected).interventionalValue target event)
      (model.interventionalValue target event) :=
  model.blockGroupedModel_interventionalValue (model.cliqueRootLayout graph projected) target event

theorem cliqueGroupedModel_observationalValue (event : Event S.Assignment) :
    QProb.Equiv ((model.cliqueGroupedModel graph projected).observationalValue event) (model.observationalValue event) :=
  model.cliqueGroupedModel_interventionalValue graph projected (noIntervention S) event

theorem cliqueGroupedModel_eventPositive_iff (target : (child : Fin S.count) → Option (S.Value child))
    (evidence : Event S.Assignment) :
    ((model.cliqueGroupedModel graph projected).interventionalDist target).EventPositive evidence ↔
      (model.interventionalDist target).EventPositive evidence :=
  QProb.equiv_num_pos_iff (model.cliqueGroupedModel_interventionalValue graph projected target evidence)

end FiniteLatentSCM
end Thesis.Causality
