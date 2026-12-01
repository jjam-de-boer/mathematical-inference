import Thesis.CausalTransport.SoundnessRules.Product

/-!
# Rule 3: insertion and deletion of actions

The path test removes the incoming arrows to the existing actions and to
`Z(W)`, the extra actions selected by the graph's non-ancestor criterion.
The proof identifies the conditioning factors connected to the outcome
and proves their invariance under the extra intervention. The common and
residual factors then yield a rectangle for each interventional law.
-/

namespace Thesis
namespace Causality

open Probability

namespace Kernel

/-- Empty `Z` makes rule 3 an identity of kernels. -/
def rule3RectangularWitness_of_empty_z
    (model : FiniteLatentSCM S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hz : NodeSet.isEmpty z = true) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  ProductRectangularCrossProductWitnessAt.of_kernel_eq model
    (rule3Left x y z w) (rule3Right x y z w) assignment
    (rule3Left_eq_rule3Right_of_empty_z x y z w hz)

/-- When `Z(W) = Z`, `Y` is evaluated the same under `do(X)` and
`do(X ∪ Z)`, because d-separation in `G_{\overline{X ∪ Z}}` forbids `Z`
from ancestoring `Y`. -/
theorem agreesOn_rule3Y_eq_of_z_avoids_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (hrem : G.nonAncestorsOf (GraphMutilation.bar x) z w = z)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (roots : model.latent.Assignment) :
    Kernel.agreesOn y assignment
        (model.evalUnder
          ((rule3Left x y z w).intervention assignment) roots) =
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((rule3Right x y z w).intervention assignment) roots) := by
  unfold Kernel.agreesOn
  apply finAll_congr
  intro child
  cases hy : y child with
  | false =>
      rfl
  | true =>
      have hanc :
          FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) y child =
            true :=
        FiniteLatentSCM.observedAncestorOf_self G
          (GraphMutilation.bar (NodeSet.union x z)) y hy
      have hclosed :=
        FiniteLatentSCM.observedAncestorOf_backwardClosedUnder model G
          (NodeSet.union x z) y assignment
      have hagree :
          forall i, FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) y i =
              true ->
            ((rule3Left x y z w).intervention assignment i) =
              ((rule3Right x y z w).intervention assignment i) := by
        intro i hi
        have hz : z i = false := by
          cases hzi : z i with
          | false =>
              rfl
          | true =>
              have hfalse :=
                FiniteLatentSCM.rule3_z_not_ancestral_of_z_avoids_w G x y z w
                  disjoint hrem separated hzi
              simpa [FiniteLatentSCM.ancestralInBar] using
                (hfalse.symm.trans hi)
        have hinterL :
            (rule3Left x y z w).intervention assignment i =
              (if NodeSet.union x z i then some (assignment i)
                else none) := by
          simp [rule3Left, Kernel.intervention]
        have hinterR :
            (rule3Right x y z w).intervention assignment i =
              (if x i then some (assignment i) else none) := by
          simp [rule3Right, Kernel.intervention]
        have hxZ : NodeSet.union x z i = x i := by
          simp [NodeSet.union, hz]
        simp [hinterL, hinterR, hxZ]
      have heval :=
        FiniteLatentSCM.evalUnder_eq_on_of_intervention_agree_on_closed
          model
          ((rule3Left x y z w).intervention assignment)
          ((rule3Right x y z w).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) y)
          roots hclosed hagree child hanc
      simp [heval]

theorem agreesOn_rule3Y_eq_of_empty_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (hw : NodeSet.isEmpty w = true)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (roots : model.latent.Assignment) :
    Kernel.agreesOn y assignment
        (model.evalUnder
          ((rule3Left x y z w).intervention assignment) roots) =
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((rule3Right x y z w).intervention assignment) roots) :=
  agreesOn_rule3Y_eq_of_z_avoids_w model G x y z w assignment disjoint
    (ObservedGraph.nonAncestorsOf_of_isEmpty G (GraphMutilation.bar x) z w hw)
    separated roots

/-- Evaluation agrees nodewise after adding `do(Z)` whenever no selected
`Z` vertex reaches the observed family in `G_{\overline{X ∪ Z}}`. -/
theorem evalUnder_bar_union_eq_on_of_z_not_ancestral
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x z nodes : NodeSet S) (assignment : S.Assignment)
    (zAvoids : forall i, z i = true ->
      FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) nodes i = false)
    (roots : model.latent.Assignment) :
    forall child, nodes child = true ->
      model.evalUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x z)
            NodeSet.empty).intervention assignment) roots child =
        model.evalUnder
          ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
          roots child := by
  intro child childInNodes
  have childAncestor :
      FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) nodes child =
        true :=
    FiniteLatentSCM.observedAncestorOf_self G
      (GraphMutilation.bar (NodeSet.union x z)) nodes childInNodes
  have closed :=
    FiniteLatentSCM.observedAncestorOf_backwardClosedUnder model G
      (NodeSet.union x z) nodes assignment
  have interventionsAgree : forall i,
      FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) nodes i = true ->
        ((Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment i) =
          ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment
            i) := by
    intro i ancestor
    have outsideZ : z i = false := by
      cases selected : z i with
      | false => rfl
      | true =>
          have impossible := zAvoids i selected
          rw [ancestor] at impossible
          contradiction
    have unionAtI : NodeSet.union x z i = x i := by
      simp [NodeSet.union, outsideZ]
    simp [Kernel.intervention, unionAtI]
  exact FiniteLatentSCM.evalUnder_eq_on_of_intervention_agree_on_closed
    model
    ((Kernel.mk NodeSet.empty (NodeSet.union x z)
      NodeSet.empty).intervention assignment)
    ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
    (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) nodes)
    roots closed interventionsAgree child childAncestor

/--
A cylinder is invariant under adding `do(Z)` whenever no `Z` vertex reaches
its nodes in `G_{\overline{X ∪ Z}}`.

The ancestral set is backward-closed for the heavier intervention.  On that
set the two interventions agree, because a selected `Z` coordinate would
contradict the supplied non-ancestry fact.  This lemma is stated independently
of rule 3 so a future common block of `W` can use it directly.
-/
theorem agreesOn_evalUnder_bar_union_eq_of_z_not_ancestral
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x z nodes : NodeSet S) (assignment : S.Assignment)
    (zAvoids : forall i, z i = true ->
      FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) nodes i = false)
    (roots : model.latent.Assignment) :
    Kernel.agreesOn nodes assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x z)
            NodeSet.empty).intervention assignment) roots) =
      Kernel.agreesOn nodes assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
          roots) := by
  unfold Kernel.agreesOn
  apply finAll_congr
  intro child
  cases hnodes : nodes child with
  | false => rfl
  | true =>
      have evaluated :=
        evalUnder_bar_union_eq_on_of_z_not_ancestral model G x z nodes
          assignment zAvoids roots child hnodes
      simp [evaluated]

/--
The conditioned `W` vertices that can be reached from `Z` in
`G_{\overline{X ∪ Z}}`.  These are exactly the vertices whose agreement
cylinder may change when `do(Z)` is added; they form the residual block of the
rule-3 node split.
-/
def rule3WInterventionSensitive (G : ObservedGraph S)
    (x z w : NodeSet S) : NodeSet S :=
  fun child =>
    w child &&
      NodeSet.meetsBool
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
          (NodeSet.singleton child)) z

/-- The complementary `W` block is pointwise invariant under adding
`do(Z)`. -/
def rule3WInterventionInvariant (G : ObservedGraph S)
    (x z w : NodeSet S) : NodeSet S :=
  NodeSet.diff w (rule3WInterventionSensitive G x z w)

/--
Latent coordinates used by the common side of the rule-3 factorization: the
ancestors of `Y` after fixing `X ∪ W`, together with the ancestors of the
intervention-invariant `W` block under `do(X ∪ Z)`.
-/
def rule3YInvariantLatentMask (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) : Fin model.latent.count -> Bool :=
  fun root =>
    model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (NodeSet.union x w)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) root ||
      model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
          (rule3WInterventionInvariant G x z w)) root

theorem rule3WInterventionSensitive_subset_w (G : ObservedGraph S)
    (x z w : NodeSet S) :
    NodeSet.Subset (rule3WInterventionSensitive G x z w) w := by
  intro child selected
  exact (Bool.and_eq_true_iff.mp selected).1

/-- The invariant and sensitive blocks are disjoint by construction. -/
theorem rule3WInterventionSplit_disjoint (G : ObservedGraph S)
    (x z w : NodeSet S) :
    NodeSet.Disjoint (rule3WInterventionInvariant G x z w)
      (rule3WInterventionSensitive G x z w) :=
  NodeSet.Disjoint.diff_right w (rule3WInterventionSensitive G x z w)

/-- The invariant and sensitive blocks cover all conditioned vertices. -/
theorem rule3WInterventionSplit_union (G : ObservedGraph S)
    (x z w : NodeSet S) :
    NodeSet.union (rule3WInterventionInvariant G x z w)
      (rule3WInterventionSensitive G x z w) = w := by
  funext child
  have subset := rule3WInterventionSensitive_subset_w G x z w child
  simp [rule3WInterventionInvariant, NodeSet.union, NodeSet.diff]
  cases hw : w child with
  | false =>
      cases hs : rule3WInterventionSensitive G x z w child with
      | false => simp
      | true => exact (Bool.false_ne_true (hw.symm.trans (subset hs))).elim
  | true =>
      cases hs : rule3WInterventionSensitive G x z w child <;> simp

/-- No `Z` vertex ancestors the invariant block: any such walk would make
its endpoint intervention-sensitive by definition. -/
theorem rule3_z_not_ancestral_invariant_w
    (G : ObservedGraph S) (x z w : NodeSet S)
    {source : Fin S.count} (sourceInZ : z source = true) :
    FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
      (rule3WInterventionInvariant G x z w) source = false := by
  cases hanc :
      FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
        (rule3WInterventionInvariant G x z w) source with
  | false => rfl
  | true =>
      rcases (G.observedAncestorOf_eq_true_iff
          (GraphMutilation.bar (NodeSet.union x z))
          (rule3WInterventionInvariant G x z w) source).mp hanc with
        ⟨target, targetInvariant, walk⟩
      have targetInW : w target = true :=
        NodeSet.diff_subset_left w
          (rule3WInterventionSensitive G x z w) target targetInvariant
      have targetNotSensitive :
          rule3WInterventionSensitive G x z w target = false := by
        have disjoint := rule3WInterventionSplit_disjoint G x z w
          target targetInvariant
        exact disjoint
      have sourceAncestorsTarget :
          FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
            (NodeSet.singleton target) source = true :=
        (G.observedAncestorOf_eq_true_iff
          (GraphMutilation.bar (NodeSet.union x z))
          (NodeSet.singleton target) source).mpr
          ⟨target, (NodeSet.singleton_eq_true_iff target target).mpr rfl,
            walk⟩
      have meetsZ :
          NodeSet.meetsBool
            (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
              (NodeSet.singleton target)) z = true :=
        (NodeSet.meetsBool_eq_true_iff _ _).mpr
          ⟨source, sourceAncestorsTarget, sourceInZ⟩
      have targetSensitive :
          rule3WInterventionSensitive G x z w target = true :=
        Bool.and_eq_true_iff.mpr ⟨targetInW, meetsZ⟩
      rw [targetSensitive] at targetNotSensitive
      contradiction

/-- The invariant `W` block has the same agreement cylinder under
`do(X ∪ Z)` and `do(X)`. -/
theorem agreesOn_rule3WInterventionInvariant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (roots : model.latent.Assignment) :
    Kernel.agreesOn (rule3WInterventionInvariant G x z w) assignment
        (model.evalUnder
          ((rule3Left x y z w).intervention assignment) roots) =
      Kernel.agreesOn (rule3WInterventionInvariant G x z w) assignment
        (model.evalUnder
          ((rule3Right x y z w).intervention assignment) roots) := by
  have invariant :=
    agreesOn_evalUnder_bar_union_eq_of_z_not_ancestral model G x z
      (rule3WInterventionInvariant G x z w) assignment
      (fun source sourceInZ =>
        rule3_z_not_ancestral_invariant_w G x z w sourceInZ)
      roots
  simpa [rule3Left, rule3Right, Kernel.intervention] using invariant

/-!
### The `Y`-connected component of the rule-3 conditioner

The intervention split above is useful but too coarse for the general rule:
an invariant `W` vertex need not share any dependency with `Y`, and two
conditioned vertices can couple latent coordinates that were otherwise on
different sides.  The finite component below therefore works at the level
of the actual latent product.  Two roots are adjacent when they can both
affect the same `W` cylinder under either rule-3 intervention.  Starting from
the roots needed by `Y`, finite reachability then closes the selected family
under every conditioning factor.

This is the constructive factor-graph analogue of taking the `Y` component
of the ancestral moral graph.  It uses only bounded Boolean reachability on
the explicitly enumerated latent roots.
-/

/-- A latent root can affect the agreement constraint for one conditioned
`W` vertex under at least one of the two rule-3 interventions. -/
def rule3WConditionRootRelevant (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x z w : NodeSet S)
    (assignment : S.Assignment) (child : Fin S.count)
    (root : Fin model.latent.count) : Bool :=
  w child &&
    (model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty
          (localConditionAction (NodeSet.union x z) w child)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G
          (localConditionAction (NodeSet.union x z) w child)
          (NodeSet.singleton child)) root ||
      model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (localConditionAction x w child)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (localConditionAction x w child)
          (NodeSet.singleton child)) root)

/-- A checked observed route witnessing that one concrete latent root can
affect a local conditioning factor.  The route has already been embedded in
the graph of rule 3's path side condition.  Its endpoint may be conditioned,
but every proper route vertex is open given `X ∪ W`.

Keeping the incident source as data is important: a relevance witness can
start at the factor vertex itself, in which case that source is conditioned
and `properOpen` is deliberately vacuous there. -/
def Rule3LocalConditionRootWalk (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x z w : NodeSet S)
    (child : Fin S.count) (root : Fin model.latent.count) : Prop :=
  Exists fun source : Fin S.count =>
    model.latent.incident root source = true /\
      (GraphMutilation.bar
        (NodeSet.union x
          (G.nonAncestorsOf (GraphMutilation.bar x) z w))).removeIncoming
          source = false /\
      Exists fun length : Nat =>
        Exists fun walk : FiniteReachability.ExactWalk
          (G.observedDirectedEdge
            (GraphMutilation.bar
              (NodeSet.union x
                (G.nonAncestorsOf (GraphMutilation.bar x) z w))))
          length source child =>
          forall node, node ∈ walk.nodes -> node ≠ child ->
            ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) =
              false

/-- Unpack a root-relevance Boolean into a route in the rule-3 graph.
Left-factor ancestry maps by incoming-cut inclusion.  Right-factor ancestry
uses `remapRule3RightLocalConditionWalk`, whose suffix argument excludes the
additional `Z(W)` cut constructively. -/
def rule3LocalConditionRootWalk_of_relevant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count) (root : Fin model.latent.count)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true) :
    Rule3LocalConditionRootWalk model G x z w child root := by
  have relevantParts := Bool.and_eq_true_iff.mp relevant
  have childInW : w child = true := relevantParts.1
  cases leftRelevant : model.latentRelevantUnder
      ((Kernel.mk NodeSet.empty
        (localConditionAction (NodeSet.union x z) w child)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G
        (localConditionAction (NodeSet.union x z) w child)
        (NodeSet.singleton child)) root with
  | true =>
    let action := localConditionAction (NodeSet.union x z) w child
    let intervention :=
      (Kernel.mk NodeSet.empty action NodeSet.empty).intervention assignment
    let ancestors := FiniteLatentSCM.ancestralInBar G action
      (NodeSet.singleton child)
    rcases (model.latentRelevantUnder_eq_true_iff intervention ancestors
        root).mp (by
          simpa [intervention, ancestors, action] using leftRelevant) with
      ⟨source, sourceAncestor, sourceFree, sourceIncident⟩
    rcases (G.observedAncestorOf_eq_true_iff (GraphMutilation.bar action)
        (NodeSet.singleton child) source).mp (by
          simpa [FiniteLatentSCM.ancestralInBar, ancestors, action] using
            sourceAncestor) with ⟨target, targetSelected, bounded⟩
    have targetEq : target = child :=
      (NodeSet.singleton_eq_true_iff child target).mp targetSelected
    subst target
    rcases bounded with ⟨length, _bound, exactWalk⟩
    rcases exactWalk with ⟨walk⟩
    have sourceOutsideAction : action source = false := by
      simpa [intervention, Kernel.intervention] using sourceFree
    have sourceOutsideX : x source = false := by
      cases selected : x source with
      | false => rfl
      | true =>
          have inAction : action source = true := by
            simp [action, localConditionAction, NodeSet.union, selected]
          rw [inAction] at sourceOutsideAction
          contradiction
    have sourceOutsideRemovable :
        G.nonAncestorsOf (GraphMutilation.bar x) z w source = false := by
      cases removable :
          G.nonAncestorsOf (GraphMutilation.bar x) z w source with
      | false => rfl
      | true =>
          have sourceInZ := ObservedGraph.nonAncestorsOf_subset_actions G
            (GraphMutilation.bar x) z w source removable
          have inAction : action source = true := by
            simp [action, localConditionAction, NodeSet.union, sourceInZ]
          rw [inAction] at sourceOutsideAction
          contradiction
    have sourceIncoming : (GraphMutilation.bar
        (NodeSet.union x
          (G.nonAncestorsOf (GraphMutilation.bar x) z w))).removeIncoming
        source = false := by
      change NodeSet.union x
        (G.nonAncestorsOf (GraphMutilation.bar x) z w) source = false
      simp [NodeSet.union, sourceOutsideX, sourceOutsideRemovable]
    let mapped := remapRule3LeftLocalConditionWalk G x z w child walk
    refine ⟨source, sourceIncident, sourceIncoming, length, mapped, ?_⟩
    intro node member notTarget
    have originalMember : node ∈ walk.nodes := by
      simpa [mapped] using member
    by_cases atSource : node = source
    · subst node
      exact localConditionWalk_source_open_of_free G
        (NodeSet.union x z) x w (NodeSet.subset_union_left x z)
        assignment child walk notTarget (by
          simpa [intervention, action] using sourceFree)
    · exact localConditionWalk_internal_open G
        (NodeSet.union x z) x w (NodeSet.subset_union_left x z)
        child walk originalMember atSource notTarget
  | false =>
    have rightRelevant : model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (localConditionAction x w child)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G
          (localConditionAction x w child) (NodeSet.singleton child)) root =
          true := by
      simpa [leftRelevant] using relevantParts.2
    let action := localConditionAction x w child
    let intervention :=
      (Kernel.mk NodeSet.empty action NodeSet.empty).intervention assignment
    let ancestors := FiniteLatentSCM.ancestralInBar G action
      (NodeSet.singleton child)
    rcases (model.latentRelevantUnder_eq_true_iff intervention ancestors
        root).mp (by
          simpa [intervention, ancestors, action] using rightRelevant) with
      ⟨source, sourceAncestor, sourceFree, sourceIncident⟩
    rcases (G.observedAncestorOf_eq_true_iff (GraphMutilation.bar action)
        (NodeSet.singleton child) source).mp (by
          simpa [FiniteLatentSCM.ancestralInBar, ancestors, action] using
            sourceAncestor) with ⟨target, targetSelected, bounded⟩
    have targetEq : target = child :=
      (NodeSet.singleton_eq_true_iff child target).mp targetSelected
    subst target
    rcases bounded with ⟨length, _bound, exactWalk⟩
    rcases exactWalk with ⟨walk⟩
    have sourceOutsideAction : action source = false := by
      simpa [intervention, Kernel.intervention] using sourceFree
    have sourceOutsideX : x source = false := by
      cases selected : x source with
      | false => rfl
      | true =>
          have inAction : action source = true := by
            simp [action, localConditionAction, NodeSet.union, selected]
          rw [inAction] at sourceOutsideAction
          contradiction
    have xSubset : NodeSet.Subset x action := by
      intro node selected
      simp [action, localConditionAction, NodeSet.union, selected]
    have walkInBarX :=
      FiniteLatentSCM.remapBarWalk_of_incoming_subset G xSubset walk
    have sourceAncestorsW :
        G.observedAncestorOf (GraphMutilation.bar x) w source = true :=
      G.observedAncestorOf_of_mem_walk (GraphMutilation.bar x) w
        walkInBarX childInW walkInBarX.mem_source
    have sourceOutsideRemovable :
        G.nonAncestorsOf (GraphMutilation.bar x) z w source = false := by
      cases removable :
          G.nonAncestorsOf (GraphMutilation.bar x) z w source with
      | false => rfl
      | true =>
          simp [ObservedGraph.nonAncestorsOf, sourceAncestorsW] at removable
    have sourceIncoming : (GraphMutilation.bar
        (NodeSet.union x
          (G.nonAncestorsOf (GraphMutilation.bar x) z w))).removeIncoming
        source = false := by
      change NodeSet.union x
        (G.nonAncestorsOf (GraphMutilation.bar x) z w) source = false
      simp [NodeSet.union, sourceOutsideX, sourceOutsideRemovable]
    let mapped := remapRule3RightLocalConditionWalk G x z w child childInW
      walk
    refine ⟨source, sourceIncident, sourceIncoming, length, mapped, ?_⟩
    intro node member notTarget
    have originalMember : node ∈ walk.nodes := by
      simpa [mapped] using member
    by_cases atSource : node = source
    · subst node
      exact localConditionWalk_source_open_of_free G x x w
        (fun _node selected => selected) assignment child walk notTarget
        (by simpa [intervention, action] using sourceFree)
    · exact localConditionWalk_internal_open G x x w
        (fun _node selected => selected) child walk originalMember atSource
        notTarget

/-- Two latent coordinates are joined when one conditioned `W` equation can
observe both of them under the left or right rule-3 intervention. -/
def rule3WConditionRootAdjacent (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x z w : NodeSet S)
    (assignment : S.Assignment)
    (left right : Fin model.latent.count) : Bool :=
  finAny S.count (fun child =>
    rule3WConditionRootRelevant model G x z w assignment child left &&
      rule3WConditionRootRelevant model G x z w assignment child right)

/-- The latent component generated by the `Y` cylinder and closed through
all rule-3 conditioning factors. -/
def rule3YConditionLatentComponent (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) (root : Fin model.latent.count) : Bool :=
  finAny model.latent.count (fun seed =>
    model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (NodeSet.union x w)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) seed &&
      FiniteReachability.within finBeq
        (List.ofFn (fun latent : Fin model.latent.count => latent))
        (rule3WConditionRootAdjacent model G x z w assignment)
        (List.ofFn (fun latent : Fin model.latent.count => latent)).length
        seed root)

/-- A conditioned vertex belongs to the common block exactly when one of
its relevant roots lies in the `Y`-connected component. -/
def rule3WConditionCommon (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) : NodeSet S :=
  fun child =>
    finAny model.latent.count (fun root =>
      rule3WConditionRootRelevant model G x z w assignment child root &&
        rule3YConditionLatentComponent model G x y z w assignment root)

/-- Every other conditioned vertex is assigned to the complementary
residual block. -/
def rule3WConditionResidual (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) : NodeSet S :=
  NodeSet.diff w (rule3WConditionCommon model G x y z w assignment)

/-- A conditioned vertex whose *local* equation can still be reached from
`Z` after earlier conditioned coordinates have been fixed. -/
def rule3WLocalInterventionSensitive (G : ObservedGraph S)
    (x z w : NodeSet S) : NodeSet S :=
  fun child =>
    w child &&
      NodeSet.meetsBool
        (FiniteLatentSCM.ancestralInBar G
          (localConditionAction (NodeSet.union x z) w child)
          (NodeSet.singleton child)) z

/-- The complementary local factors are pointwise invariant under adding
`do(Z)`.  This is finer than `rule3WInterventionInvariant`: fixing earlier
conditioned vertices can block a directed `Z` path before it reaches the
current local equation. -/
def rule3WLocalInterventionInvariant (G : ObservedGraph S)
    (x z w : NodeSet S) : NodeSet S :=
  NodeSet.diff w (rule3WLocalInterventionSensitive G x z w)

/-- An exact rule-3-graph route from a selected `Z` endpoint into one locally
sensitive conditioning factor.  All proper vertices are open given `X ∪ W`;
the terminal `W` vertex is retained as the activated collider at which this
route will meet the factor-component side. -/
def Rule3LocalSensitivityWalk (G : ObservedGraph S)
    (x z w : NodeSet S) (child : Fin S.count) : Prop :=
  Exists fun source : Fin S.count =>
    z source = true /\
      Exists fun length : Nat =>
        Exists fun walk : FiniteReachability.ExactWalk
          (G.observedDirectedEdge
            (GraphMutilation.bar
              (NodeSet.union x
                (G.nonAncestorsOf (GraphMutilation.bar x) z w))))
          length source child =>
          forall node, node ∈ walk.nodes -> node ≠ child ->
            ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) =
              false

/-- Unpack local intervention sensitivity into its open route from `Z`.
The caller supplies only the elementary endpoint fact that `Z` is open under
the conditioning family; `FourWayDisjoint` provides exactly this fact in the
published rule-3 application. -/
def rule3LocalSensitivityWalk_of_sensitive
    (G : ObservedGraph S) (x z w : NodeSet S)
    (child : Fin S.count)
    (sensitive : rule3WLocalInterventionSensitive G x z w child = true)
    (zOpen : forall source, z source = true ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed source) =
        false) :
    Rule3LocalSensitivityWalk G x z w child := by
  have parts := Bool.and_eq_true_iff.mp sensitive
  have childInW : w child = true := parts.1
  rcases (NodeSet.meetsBool_eq_true_iff _ _).mp parts.2 with
    ⟨source, sourceAncestor, sourceInZ⟩
  let action := localConditionAction (NodeSet.union x z) w child
  rcases (G.observedAncestorOf_eq_true_iff (GraphMutilation.bar action)
      (NodeSet.singleton child) source).mp (by
        simpa [FiniteLatentSCM.ancestralInBar, action] using
          sourceAncestor) with ⟨target, targetSelected, bounded⟩
  have targetEq : target = child :=
    (NodeSet.singleton_eq_true_iff child target).mp targetSelected
  subst target
  rcases bounded with ⟨length, _bound, exactWalk⟩
  rcases exactWalk with ⟨walk⟩
  let mapped := remapRule3LeftLocalConditionWalk G x z w child walk
  refine ⟨source, sourceInZ, length, mapped, ?_⟩
  intro node member notTarget
  have originalMember : node ∈ walk.nodes := by
    simpa [mapped] using member
  by_cases atSource : node = source
  · subst node
    exact zOpen source sourceInZ
  · exact localConditionWalk_internal_open G
      (NodeSet.union x z) x w (NodeSet.subset_union_left x z)
      child walk originalMember atSource notTarget

/-- A free ancestral observed representative showing that a concrete latent
root lies on the `Z` side of rule 3's canonical moral separator.

The incoming-cut and ancestry fields are retained alongside openness.  They
are precisely the hypotheses needed to compare two representatives of the
same concrete root through the projected bidirected graph; storing them here
keeps that later comparison independent of how either route was obtained. -/
def Rule3RootMoralRightWitness (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (root : Fin model.latent.count) : Prop :=
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  Exists fun source : Fin S.count =>
    model.latent.incident root source = true /\
      mutilation.removeIncoming source = false /\
        G.ancestorOf mutilation targets (.observed source) = true /\
          ObservedGraph.blockedBy (NodeSet.union x w) (.observed source) =
            false /\
            G.moralLeftSide mutilation y z (NodeSet.union x w)
              (.observed source) = false

/-- A free ancestral observed representative showing that a concrete latent
root lies in the `Y` component of rule 3's canonical moral separator.  Its
field order mirrors `Rule3RootMoralRightWitness`, so the two packages can be
compared without reconstructing route-specific invariants. -/
def Rule3RootMoralLeftWitness (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (root : Fin model.latent.count) : Prop :=
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  Exists fun source : Fin S.count =>
    model.latent.incident root source = true /\
      mutilation.removeIncoming source = false /\
        G.ancestorOf mutilation targets (.observed source) = true /\
          ObservedGraph.blockedBy (NodeSet.union x w) (.observed source) =
            false /\
            G.moralLeftSide mutilation y z (NodeSet.union x w)
              (.observed source) = true

/-- An open ancestral parent of one conditioned `W` factor that already lies
on the `Y` side of rule 3's canonical moral separator.

The parent may be observed or a canonical latent-pair vertex.  This is the
right induction invariant for the finite factor/root component: moralizing at
the conditioned child transfers the side label to every other open ancestral
parent without retaining the route that originally reached the factor. -/
def Rule3FactorMoralLeftParent (G : ObservedGraph S)
    (x y z w : NodeSet S) (child : Fin S.count) : Prop :=
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  Exists fun parent : SeparationNode S =>
    G.expandedMutilatedEdge mutilation parent (.observed child) = true /\
      G.ancestorOf mutilation targets parent = true /\
        ObservedGraph.blockedBy (NodeSet.union x w) parent = false /\
          G.moralLeftSide mutilation y z (NodeSet.union x w) parent = true

/-- At a conditioned collider, any second open ancestral parent inherits the
`Y` moral side from a stored factor parent.  Equality of the two parents is
handled directly; otherwise the two incoming edges generate the moral edge
that marries them. -/
theorem Rule3FactorMoralLeftParent.marries
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (child : Fin S.count)
    (witness : Rule3FactorMoralLeftParent G x y z w child)
    (childConditioned : NodeSet.union x w child = true)
    (other : SeparationNode S)
    (otherEdge : G.expandedMutilatedEdge
      (GraphMutilation.bar
        (NodeSet.union x
          (G.nonAncestorsOf (GraphMutilation.bar x) z w)))
      other (.observed child) = true)
    (otherAncestor : G.ancestorOf
      (GraphMutilation.bar
        (NodeSet.union x
          (G.nonAncestorsOf (GraphMutilation.bar x) z w)))
      (NodeSet.union y (NodeSet.union z (NodeSet.union x w))) other = true)
    (otherOpen : ObservedGraph.blockedBy (NodeSet.union x w) other = false) :
    G.moralLeftSide
      (GraphMutilation.bar
        (NodeSet.union x
          (G.nonAncestorsOf (GraphMutilation.bar x) z w)))
      y z (NodeSet.union x w) other = true := by
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  rcases witness with
    ⟨parent, parentEdge, parentAncestor, parentOpen, parentSide⟩
  have equalityCases : SeparationNode.beq parent other = true ∨
      SeparationNode.beq parent other = false := by
    cases value : SeparationNode.beq parent other with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl
  rcases equalityCases with sameValue | sameValue
  · have same := (SeparationNode.beq_eq_true_iff parent other).mp sameValue
    exact Eq.mp (congrArg (fun node =>
      G.moralLeftSide mutilation y z (NodeSet.union x w) node = true) same)
      parentSide
  · have different : parent ≠ other :=
      (SeparationNode.beq_eq_false_iff parent other).mp sameValue
    have childTarget : targets child = true := by
      have conditionedPart : x child = true ∨ w child = true :=
        Bool.or_eq_true_iff.mp (by
          simpa [NodeSet.union] using childConditioned)
      rcases conditionedPart with childInX | childInW
      · simp [targets, NodeSet.union, childInX]
      · simp [targets, NodeSet.union, childInW]
    have childAncestor : G.ancestorOf mutilation targets
        (.observed child) = true :=
      G.ancestorOf_target mutilation targets childTarget
    have collider : PathSpecification.IsCollider G mutilation parent
        (.observed child) other := ⟨parentEdge, otherEdge⟩
    have ancestralMoral := G.ancestralMoralEdge_of_collider mutilation
      targets parentAncestor childAncestor otherAncestor different collider
    have moral := G.moralOpenEdge_of_ancestral mutilation targets
      (NodeSet.union x w) parentOpen otherOpen ancestralMoral
    have sameSide := moralLeftSide_eq_of_moralOpenEdge G mutilation y z
      (NodeSet.union x w) moral
    rw [parentSide] at sameSide
    exact sameSide.symm

/-- A root already represented on the `Y` moral side supplies a left-side
parent for every local conditioning factor it can affect.

If the relevance route is nontrivial, its open source shares the concrete
root with the stored representative; the route is then followed to its final
observed parent.  If the root is incident to the factor vertex itself, the
projected latent-pair vertex between that child and the stored representative
is the required parent.  Thus both the ordinary and zero-length relevance
routes inhabit the same factor-level induction invariant. -/
theorem rule3FactorMoralLeftParent_of_root_witness
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count) (root : Fin model.latent.count)
    (rootWitness : Rule3RootMoralLeftWitness model G x y z w root)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true) :
    Rule3FactorMoralLeftParent G x y z w child := by
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  rcases rootWitness with
    ⟨leftSource, leftIncident, leftIncoming, leftAncestor, leftOpen,
      leftSide⟩
  rcases rule3LocalConditionRootWalk_of_relevant model G x z w assignment
      child root relevant with
    ⟨routeSource, routeIncident, routeIncoming, routeLength, route,
      routeProperOpen⟩
  have childInW : w child = true :=
    (Bool.and_eq_true_iff.mp relevant).1
  have childConditioned : NodeSet.union x w child = true := by
    simp [NodeSet.union, childInW]
  have childTarget : targets child = true := by
    simp [targets, NodeSet.union, childInW]
  by_cases routeReflexive : routeSource = child
  · subst routeSource
    have leftDifferent : leftSource ≠ child := by
      intro same
      subst leftSource
      have childOpen : NodeSet.union x w child = false := by
        simpa [ObservedGraph.blockedBy] using leftOpen
      rw [childConditioned] at childOpen
      contradiction
    have bidirected := model.bidirected_of_shared_latent G projected root
      leftDifferent leftIncident routeIncident
    let latent : SeparationNode S := .latentPair leftSource child
    have leftIncoming' : mutilation.removeIncoming leftSource = false := by
      simpa [mutilation] using leftIncoming
    have childIncoming' : mutilation.removeIncoming child = false := by
      simpa [mutilation] using routeIncoming
    have edgeLeft : G.expandedMutilatedEdge mutilation latent
        (.observed leftSource) = true := by
      have self : finBeq leftSource leftSource = true :=
        (finBeq_eq_true_iff leftSource leftSource).mpr rfl
      simp [latent, ObservedGraph.expandedMutilatedEdge, bidirected,
        leftIncoming', self]
    have edgeChild : G.expandedMutilatedEdge mutilation latent
        (.observed child) = true := by
      have self : finBeq child child = true :=
        (finBeq_eq_true_iff child child).mpr rfl
      simp [latent, ObservedGraph.expandedMutilatedEdge, bidirected,
        childIncoming', self]
    have latentAncestor : G.ancestorOf mutilation targets latent = true :=
      G.ancestorOf_prepend mutilation targets edgeLeft leftAncestor
    have leftLatentMoral : G.MoralOpenEdge mutilation targets
        (NodeSet.union x w) (.observed leftSource) latent = true :=
      G.moralOpenEdge_of_ancestral mutilation targets (NodeSet.union x w)
        leftOpen (by dsimp [latent]; rfl)
        (G.ancestralMoralEdge_of_adjacent mutilation targets leftAncestor
          latentAncestor (Or.inr edgeLeft))
    have sameSide := moralLeftSide_eq_of_moralOpenEdge G mutilation y z
      (NodeSet.union x w) leftLatentMoral
    have latentSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
        latent = true := by
      rw [leftSide] at sameSide
      exact sameSide.symm
    exact ⟨latent, edgeChild, latentAncestor, by dsimp [latent]; rfl,
      latentSide⟩
  · have routeOpen := routeProperOpen routeSource route.mem_source
      routeReflexive
    have routeObservedAncestor := G.observedAncestorOf_of_mem_walk
      mutilation targets route childTarget route.mem_source
    have routeAncestor := FiniteLatentSCM.ancestorOf_of_observedAncestorOf
      G mutilation targets routeSource routeObservedAncestor
    have routeSameSide :=
      FiniteLatentSCM.moralLeftSide_eq_of_shared_latent model G projected
        mutilation y z (NodeSet.union x w) root leftSource routeSource
        leftIncident routeIncident leftIncoming routeIncoming leftAncestor
        routeAncestor (by
          simpa [ObservedGraph.blockedBy] using leftOpen) (by
          simpa [ObservedGraph.blockedBy] using routeOpen)
    have routeSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
        (.observed routeSource) = true := by
      rw [leftSide] at routeSameSide
      exact routeSameSide.symm
    rcases exists_observedDirectedWalk_prefix_last G mutilation route
        routeReflexive with
      ⟨prefixLength, parent, prefixWalk, last, prefixSubset⟩
    have prefixNotChild : forall node, node ∈ prefixWalk.nodes ->
        node ≠ child := by
      intro node member equal
      have parentDirected : S.directed parent child = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp last).1).1
      have parentEarlier := S.directed_earlier parentDirected
      have nodeLe := observedDirectedWalk_node_le_target_of_mem G mutilation
        prefixWalk member
      subst node
      exact (Nat.not_lt_of_ge nodeLe parentEarlier).elim
    have prefixOpen : forall node, node ∈ prefixWalk.nodes ->
        ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) =
          false := by
      intro node member
      exact routeProperOpen node (prefixSubset node member)
        (prefixNotChild node member)
    have prefixAncestor : forall node, node ∈ prefixWalk.nodes ->
        G.ancestorOf mutilation targets (.observed node) = true := by
      intro node member
      have observed := G.observedAncestorOf_of_mem_walk mutilation targets
        route childTarget (prefixSubset node member)
      exact FiniteLatentSCM.ancestorOf_of_observedAncestorOf G mutilation
        targets node observed
    have routeToParent := moralLeftSide_eq_of_open_observed_walk G
      mutilation y z (NodeSet.union x w) prefixWalk prefixOpen (by
        simpa [targets] using prefixAncestor)
    have parentSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
        (.observed parent) = true := by
      rw [routeSide] at routeToParent
      exact routeToParent.symm
    exact ⟨.observed parent, last,
      prefixAncestor parent prefixWalk.mem_target,
      prefixOpen parent prefixWalk.mem_target, parentSide⟩

/-- A locally sensitive factor cannot have a parent on the `Y` moral side.
The open route from `Z` supplies a second parent of the conditioned factor;
moralization marries its final parent to the stored left parent, and the open
prefix transports that label back to `Z`, contradicting path separation. -/
theorem Rule3FactorMoralLeftParent.excludes_sensitive
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (child : Fin S.count)
    (witness : Rule3FactorMoralLeftParent G x y z w child)
    (sensitive : rule3WLocalInterventionSensitive G x z w child = true) :
    False := by
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  have childInW : w child = true :=
    (Bool.and_eq_true_iff.mp sensitive).1
  have childConditioned : NodeSet.union x w child = true := by
    simp [NodeSet.union, childInW]
  have childTarget : targets child = true := by
    simp [targets, NodeSet.union, childInW]
  have zOpen : forall source, z source = true ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed source) =
        false := by
    intro source sourceInZ
    exact FiniteLatentSCM.blockedBy_false_of_mem_z x y z w disjoint
      sourceInZ
  rcases rule3LocalSensitivityWalk_of_sensitive G x z w child sensitive
      zOpen with
    ⟨zSource, zSourceInZ, zLength, zWalk, zProperOpen⟩
  have zSourceDifferent : zSource ≠ child := by
    intro equal
    subst zSource
    have impossible := disjoint.zw child zSourceInZ
    rw [childInW] at impossible
    contradiction
  rcases exists_observedDirectedWalk_prefix_last G mutilation zWalk
      zSourceDifferent with
    ⟨prefixLength, parent, prefixWalk, last, prefixSubset⟩
  have prefixNotChild : forall node, node ∈ prefixWalk.nodes ->
      node ≠ child := by
    intro node member equal
    have parentDirected : S.directed parent child = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp last).1).1
    have parentEarlier := S.directed_earlier parentDirected
    have nodeLe := observedDirectedWalk_node_le_target_of_mem G mutilation
      prefixWalk member
    subst node
    exact (Nat.not_lt_of_ge nodeLe parentEarlier).elim
  have prefixOpen : forall node, node ∈ prefixWalk.nodes ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) = false := by
    intro node member
    exact zProperOpen node (prefixSubset node member)
      (prefixNotChild node member)
  have prefixAncestor : forall node, node ∈ prefixWalk.nodes ->
      G.ancestorOf mutilation targets (.observed node) = true := by
    intro node member
    have observed := G.observedAncestorOf_of_mem_walk mutilation targets
      zWalk childTarget (prefixSubset node member)
    exact FiniteLatentSCM.ancestorOf_of_observedAncestorOf G mutilation
      targets node observed
  have parentSide := Rule3FactorMoralLeftParent.marries G x y z w child
    witness childConditioned (.observed parent) last
    (prefixAncestor parent prefixWalk.mem_target)
    (prefixOpen parent prefixWalk.mem_target)
  have sourceToParent := moralLeftSide_eq_of_open_observed_walk G
    mutilation y z (NodeSet.union x w) prefixWalk prefixOpen (by
      simpa [targets] using prefixAncestor)
  have sourceSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
      (.observed zSource) = true := by
    rw [parentSide] at sourceToParent
    exact sourceToParent
  have separated' : PathSpecification.PathDSeparated G mutilation y z
      (NodeSet.union x w) := by
    simpa [mutilation, GraphMutilation.bar] using separated
  have zSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
      (.observed zSource) = false :=
    G.moralLeftSide_not_of_right mutilation y z (NodeSet.union x w)
      separated' zSource zSourceInZ (zOpen zSource zSourceInZ)
  rw [zSide] at sourceSide
  contradiction

/-- A nonincident root relevant to a factor with a stored left parent obtains
an ordinary observed left-side representative.  Its relevance route has a
genuine final edge into the conditioned child; moralizing that collider puts
the final route parent on the left, and the open prefix transports the label
back to the route source incident to the root. -/
theorem rule3RootMoralLeftWitness_of_factor_parent_relevant_not_incident
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count) (root : Fin model.latent.count)
    (factorParent : Rule3FactorMoralLeftParent G x y z w child)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true)
    (notIncident : model.latent.incident root child = false) :
    Rule3RootMoralLeftWitness model G x y z w root := by
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  rcases rule3LocalConditionRootWalk_of_relevant model G x z w assignment
      child root relevant with
    ⟨source, sourceIncident, sourceIncoming, length, route,
      routeProperOpen⟩
  have childInW : w child = true :=
    (Bool.and_eq_true_iff.mp relevant).1
  have childConditioned : NodeSet.union x w child = true := by
    simp [NodeSet.union, childInW]
  have childTarget : targets child = true := by
    simp [targets, NodeSet.union, childInW]
  have sourceDifferent : source ≠ child := by
    intro equal
    subst source
    rw [sourceIncident] at notIncident
    contradiction
  have sourceOpen := routeProperOpen source route.mem_source sourceDifferent
  have sourceObservedAncestor := G.observedAncestorOf_of_mem_walk
    mutilation targets route childTarget route.mem_source
  have sourceAncestor := FiniteLatentSCM.ancestorOf_of_observedAncestorOf
    G mutilation targets source sourceObservedAncestor
  rcases exists_observedDirectedWalk_prefix_last G mutilation route
      sourceDifferent with
    ⟨prefixLength, parent, prefixWalk, last, prefixSubset⟩
  have prefixNotChild : forall node, node ∈ prefixWalk.nodes ->
      node ≠ child := by
    intro node member equal
    have parentDirected : S.directed parent child = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp last).1).1
    have parentEarlier := S.directed_earlier parentDirected
    have nodeLe := observedDirectedWalk_node_le_target_of_mem G mutilation
      prefixWalk member
    subst node
    exact (Nat.not_lt_of_ge nodeLe parentEarlier).elim
  have prefixOpen : forall node, node ∈ prefixWalk.nodes ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) = false := by
    intro node member
    exact routeProperOpen node (prefixSubset node member)
      (prefixNotChild node member)
  have prefixAncestor : forall node, node ∈ prefixWalk.nodes ->
      G.ancestorOf mutilation targets (.observed node) = true := by
    intro node member
    have observed := G.observedAncestorOf_of_mem_walk mutilation targets
      route childTarget (prefixSubset node member)
    exact FiniteLatentSCM.ancestorOf_of_observedAncestorOf G mutilation
      targets node observed
  have parentSide := Rule3FactorMoralLeftParent.marries G x y z w child
    factorParent childConditioned (.observed parent) last
    (prefixAncestor parent prefixWalk.mem_target)
    (prefixOpen parent prefixWalk.mem_target)
  have sourceToParent := moralLeftSide_eq_of_open_observed_walk G
    mutilation y z (NodeSet.union x w) prefixWalk prefixOpen (by
      simpa [targets] using prefixAncestor)
  have sourceSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
      (.observed source) = true := by
    rw [parentSide] at sourceToParent
    exact sourceToParent
  exact ⟨source, sourceIncident, sourceIncoming, sourceAncestor,
    sourceOpen, sourceSide⟩

/-- A conditioned `W` vertex survives rule 3's incoming cut.  It is outside
`X` by four-way disjointness and outside `Z(W)` because that removable family
is a subset of `Z`, which is disjoint from `W`. -/
theorem rule3_w_not_removeIncoming
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (disjoint : FourWayDisjoint x y z w)
    (child : Fin S.count) (childInW : w child = true) :
    (GraphMutilation.bar
      (NodeSet.union x
        (G.nonAncestorsOf (GraphMutilation.bar x) z w))).removeIncoming
      child = false := by
  have outsideX : x child = false := disjoint.xw.symm child childInW
  have outsideZ : z child = false := disjoint.zw.symm child childInW
  have outsideRemovable :
      G.nonAncestorsOf (GraphMutilation.bar x) z w child = false := by
    cases removable :
        G.nonAncestorsOf (GraphMutilation.bar x) z w child with
    | false => rfl
    | true =>
        have childInZ := ObservedGraph.nonAncestorsOf_subset_actions G
          (GraphMutilation.bar x) z w child removable
        rw [outsideZ] at childInZ
        contradiction
  change NodeSet.union x
    (G.nonAncestorsOf (GraphMutilation.bar x) z w) child = false
  simp [NodeSet.union, outsideX, outsideRemovable]

/-- Transport a left-side factor parent across one concrete latent root.

The root affects both the current and next local factors.  If it is not
directly incident to the current child, the current collider produces an
ordinary observed root witness, which the generic constructor routes into
the next factor.  If it is directly incident to the current child, projection
materializes the root as a canonical latent-pair parent using either the open
source of the next relevance route or the next child itself.  The latter is
the direct/direct case: the same latent-pair vertex is married to the stored
parent at the current child and is already a parent of the next child.

This single transfer lemma is the inductive step needed for arbitrary finite
root-component walks; it does not enumerate walk depths. -/
theorem rule3FactorMoralLeftParent_transfer
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (fromChild toChild : Fin S.count) (root : Fin model.latent.count)
    (fromParent : Rule3FactorMoralLeftParent G x y z w fromChild)
    (fromRelevant : rule3WConditionRootRelevant model G x z w assignment
      fromChild root = true)
    (toRelevant : rule3WConditionRootRelevant model G x z w assignment
      toChild root = true) :
    Rule3FactorMoralLeftParent G x y z w toChild := by
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  have fromChildInW : w fromChild = true :=
    (Bool.and_eq_true_iff.mp fromRelevant).1
  have toChildInW : w toChild = true :=
    (Bool.and_eq_true_iff.mp toRelevant).1
  have fromChildConditioned : NodeSet.union x w fromChild = true := by
    simp [NodeSet.union, fromChildInW]
  have fromChildTarget : targets fromChild = true := by
    simp [targets, NodeSet.union, fromChildInW]
  cases fromIncident : model.latent.incident root fromChild with
  | false =>
      have rootWitness :=
        rule3RootMoralLeftWitness_of_factor_parent_relevant_not_incident
          model G x y z w assignment fromChild root fromParent fromRelevant
          fromIncident
      exact rule3FactorMoralLeftParent_of_root_witness model G projected
        x y z w assignment toChild root rootWitness toRelevant
  | true =>
      cases toIncident : model.latent.incident root toChild with
      | false =>
          rcases rule3LocalConditionRootWalk_of_relevant model G x z w
              assignment toChild root toRelevant with
            ⟨source, sourceIncident, sourceIncoming, length, route,
              routeProperOpen⟩
          have sourceDifferent : source ≠ toChild := by
            intro equal
            subst source
            rw [sourceIncident] at toIncident
            contradiction
          have sourceOpen := routeProperOpen source route.mem_source
            sourceDifferent
          have toChildTarget : targets toChild = true := by
            simp [targets, NodeSet.union, toChildInW]
          have sourceObservedAncestor := G.observedAncestorOf_of_mem_walk
            mutilation targets route toChildTarget route.mem_source
          have sourceAncestor :=
            FiniteLatentSCM.ancestorOf_of_observedAncestorOf G mutilation
              targets source sourceObservedAncestor
          have sourceDifferentFromCurrent : source ≠ fromChild := by
            intro equal
            subst source
            have sourceOutside : NodeSet.union x w fromChild = false := by
              simpa [ObservedGraph.blockedBy] using sourceOpen
            rw [fromChildConditioned] at sourceOutside
            contradiction
          have bidirected := model.bidirected_of_shared_latent G projected
            root sourceDifferentFromCurrent.symm fromIncident sourceIncident
          let latent : SeparationNode S := .latentPair fromChild source
          have fromIncoming : mutilation.removeIncoming fromChild = false := by
            simpa [mutilation] using
              rule3_w_not_removeIncoming G x y z w disjoint fromChild
                fromChildInW
          have sourceIncoming' : mutilation.removeIncoming source = false := by
            simpa [mutilation] using sourceIncoming
          have edgeFrom : G.expandedMutilatedEdge mutilation latent
              (.observed fromChild) = true := by
            have self : finBeq fromChild fromChild = true :=
              (finBeq_eq_true_iff fromChild fromChild).mpr rfl
            simp [latent, ObservedGraph.expandedMutilatedEdge, bidirected,
              fromIncoming, self]
          have edgeSource : G.expandedMutilatedEdge mutilation latent
              (.observed source) = true := by
            have self : finBeq source source = true :=
              (finBeq_eq_true_iff source source).mpr rfl
            simp [latent, ObservedGraph.expandedMutilatedEdge, bidirected,
              sourceIncoming', self]
          have latentAncestor : G.ancestorOf mutilation targets latent =
              true :=
            G.ancestorOf_prepend mutilation targets edgeSource sourceAncestor
          have latentSide := Rule3FactorMoralLeftParent.marries G x y z w
            fromChild fromParent fromChildConditioned latent edgeFrom
            latentAncestor (by dsimp [latent]; rfl)
          have latentSourceMoral : G.MoralOpenEdge mutilation targets
              (NodeSet.union x w) latent (.observed source) = true :=
            G.moralOpenEdge_of_ancestral mutilation targets
              (NodeSet.union x w) (by dsimp [latent]; rfl) sourceOpen
              (G.ancestralMoralEdge_of_adjacent mutilation targets
                latentAncestor sourceAncestor (Or.inl edgeSource))
          have sameSide := moralLeftSide_eq_of_moralOpenEdge G mutilation
            y z (NodeSet.union x w) latentSourceMoral
          have sourceSide : G.moralLeftSide mutilation y z
              (NodeSet.union x w) (.observed source) = true := by
            rw [latentSide] at sameSide
            exact sameSide.symm
          have rootWitness : Rule3RootMoralLeftWitness model G x y z w
              root :=
            ⟨source, sourceIncident, sourceIncoming, sourceAncestor,
              sourceOpen, sourceSide⟩
          exact rule3FactorMoralLeftParent_of_root_witness model G projected
            x y z w assignment toChild root rootWitness toRelevant
      | true =>
          by_cases sameChild : fromChild = toChild
          · subst toChild
            exact fromParent
          · have bidirected := model.bidirected_of_shared_latent G
              projected root sameChild fromIncident toIncident
            let latent : SeparationNode S := .latentPair fromChild toChild
            have fromIncoming : mutilation.removeIncoming fromChild = false := by
              simpa [mutilation] using
                rule3_w_not_removeIncoming G x y z w disjoint fromChild
                  fromChildInW
            have toIncoming : mutilation.removeIncoming toChild = false := by
              simpa [mutilation] using
                rule3_w_not_removeIncoming G x y z w disjoint toChild
                  toChildInW
            have edgeFrom : G.expandedMutilatedEdge mutilation latent
                (.observed fromChild) = true := by
              have self : finBeq fromChild fromChild = true :=
                (finBeq_eq_true_iff fromChild fromChild).mpr rfl
              simp [latent, ObservedGraph.expandedMutilatedEdge, bidirected,
                fromIncoming, self]
            have edgeTo : G.expandedMutilatedEdge mutilation latent
                (.observed toChild) = true := by
              have self : finBeq toChild toChild = true :=
                (finBeq_eq_true_iff toChild toChild).mpr rfl
              simp [latent, ObservedGraph.expandedMutilatedEdge, bidirected,
                toIncoming, self]
            have fromAncestor : G.ancestorOf mutilation targets
                (.observed fromChild) = true :=
              G.ancestorOf_target mutilation targets fromChildTarget
            have latentAncestor : G.ancestorOf mutilation targets latent =
                true :=
              G.ancestorOf_prepend mutilation targets edgeFrom fromAncestor
            have latentSide := Rule3FactorMoralLeftParent.marries G x y z w
              fromChild fromParent fromChildConditioned latent edgeFrom
              latentAncestor (by dsimp [latent]; rfl)
            exact ⟨latent, edgeTo, latentAncestor,
              by dsimp [latent]; rfl, latentSide⟩

/-- Induction state at one latent root: the root is relevant to a conditioned
factor that already has a parent on the `Y` moral side. -/
def Rule3RootMoralLeftContact (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) (root : Fin model.latent.count) : Prop :=
  Exists fun child : Fin S.count =>
    Rule3FactorMoralLeftParent G x y z w child /\
      rule3WConditionRootRelevant model G x z w assignment child root = true

/-- Carry a factor-parent contact along an arbitrary exact walk in the
root-adjacency graph, then route the terminal root into a requested factor.

Each adjacency edge names one local factor relevant to both consecutive
roots.  `rule3FactorMoralLeftParent_transfer` moves the stored factor parent
through the current root to that edge factor; the second relevance witness
then becomes the contact for the next root.  Recursion is on the exact walk
itself, so this covers every finite engine-computed component path without a
depth bound or a family of nested special cases. -/
theorem rule3FactorMoralLeftParent_of_contact_walk
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    {length : Nat} {source terminal : Fin model.latent.count}
    (walk : FiniteReachability.ExactWalk
      (rule3WConditionRootAdjacent model G x z w assignment)
      length source terminal) :
    Rule3RootMoralLeftContact model G x y z w assignment source ->
      forall targetChild,
        rule3WConditionRootRelevant model G x z w assignment
          targetChild terminal = true ->
        Rule3FactorMoralLeftParent G x y z w targetChild := by
  induction walk with
  | refl node =>
      intro contact targetChild targetRelevant
      rcases contact with
        ⟨fromChild, fromParent, fromRelevant⟩
      exact rule3FactorMoralLeftParent_transfer model G projected x y z w
        assignment disjoint fromChild targetChild node fromParent
        fromRelevant targetRelevant
  | @step restLength current next terminal first rest ih =>
      intro contact targetChild targetRelevant
      rcases contact with
        ⟨fromChild, fromParent, fromRelevant⟩
      rcases (finAny_eq_true_iff _).mp (by
          simpa [rule3WConditionRootAdjacent] using first) with
        ⟨bridgeChild, bridgeData⟩
      rcases Bool.and_eq_true_iff.mp bridgeData with
        ⟨currentRelevant, nextRelevant⟩
      have bridgeParent := rule3FactorMoralLeftParent_transfer model G
        projected x y z w assignment disjoint fromChild bridgeChild current
        fromParent fromRelevant currentRelevant
      have nextContact : Rule3RootMoralLeftContact model G x y z w
          assignment next := ⟨bridgeChild, bridgeParent, nextRelevant⟩
      exact ih nextContact targetChild targetRelevant

/-- Route a `Y`-side seed root through an arbitrary exact component walk and
obtain a left-side parent of any factor relevant to the terminal root.  The
reflexive walk is the direct seed case; a nontrivial walk initializes the
contact invariant from its first adjacency edge and delegates the remaining
suffix to `rule3FactorMoralLeftParent_of_contact_walk`. -/
theorem rule3FactorMoralLeftParent_of_root_walk
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    {length : Nat} {seed terminal : Fin model.latent.count}
    (walk : FiniteReachability.ExactWalk
      (rule3WConditionRootAdjacent model G x z w assignment)
      length seed terminal)
    (seedWitness : Rule3RootMoralLeftWitness model G x y z w seed)
    (targetChild : Fin S.count)
    (targetRelevant : rule3WConditionRootRelevant model G x z w assignment
      targetChild terminal = true) :
    Rule3FactorMoralLeftParent G x y z w targetChild := by
  cases walk with
  | refl =>
      exact rule3FactorMoralLeftParent_of_root_witness model G projected
        x y z w assignment targetChild seed seedWitness targetRelevant
  | @step restLength seed next terminal first rest =>
      rcases (finAny_eq_true_iff _).mp (by
          simpa [rule3WConditionRootAdjacent] using first) with
        ⟨bridgeChild, bridgeData⟩
      rcases Bool.and_eq_true_iff.mp bridgeData with
        ⟨seedRelevant, nextRelevant⟩
      have bridgeParent := rule3FactorMoralLeftParent_of_root_witness
        model G projected x y z w assignment bridgeChild seed seedWitness
        seedRelevant
      have nextContact : Rule3RootMoralLeftContact model G x y z w
          assignment next := ⟨bridgeChild, bridgeParent, nextRelevant⟩
      exact rule3FactorMoralLeftParent_of_contact_walk model G projected
        x y z w assignment disjoint rest nextContact targetChild
        targetRelevant

/-- Every seed root of the local conditioning component has an open
representative on the `Y` moral side.

The seed relevance walk initially lives in `G_{̅(X ∪ W)}`.  If it met
`Z`, choose its last `Z` vertex constructively; the remaining suffix contains
no `Z`, embeds in the rule-3 graph, and would be an active path from `Z` to
`Y`.  Separation therefore excludes every such meeting, after which the
complete seed walk embeds and transports the `Y`-side label back to its
incident source. -/
theorem rule3RootMoralLeftWitness_of_y_relevant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (root : Fin model.latent.count)
    (relevant : model.latentRelevantUnder
      ((Kernel.mk NodeSet.empty (NodeSet.union x w)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) root = true) :
    Rule3RootMoralLeftWitness model G x y z w root := by
  let intervention :=
    (Kernel.mk NodeSet.empty (NodeSet.union x w)
      NodeSet.empty).intervention assignment
  let ancestors := FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y
  rcases (model.latentRelevantUnder_eq_true_iff intervention ancestors
      root).mp (by simpa [intervention, ancestors] using relevant) with
    ⟨source, sourceAncestor, sourceFree, sourceIncident⟩
  rcases G.exists_minimal_walk_of_observedAncestorOf
      (GraphMutilation.bar (NodeSet.union x w)) y source (by
        simpa [FiniteLatentSCM.ancestralInBar, ancestors] using
          sourceAncestor) with
    ⟨yEnd, yEndInY, length, walk, walkSimple, _minimal⟩
  have walkOpen : forall node, node ∈ walk.nodes ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) =
        false := by
    intro node member
    by_cases atSource : node = source
    · subst node
      exact (FiniteLatentSCM.intervention_none_iff_unblocked
        (NodeSet.union x w) assignment source).mp (by
          simpa [intervention] using sourceFree)
    · have incoming :=
        PathSpecification.directed_walk_mem_not_removeIncoming G
          (GraphMutilation.bar (NodeSet.union x w)) walk member atSource
      simpa [GraphMutilation.bar, ObservedGraph.blockedBy] using incoming
  have noZ : forall node, node ∈ walk.nodes -> z node = false := by
    have noneSelected : walk.nodes.any z = false := by
      cases some : walk.nodes.any z with
      | false => rfl
      | true =>
          rcases exists_last_selected_observedDirectedWalk_suffix G
              (GraphMutilation.bar (NodeSet.union x w)) z walk walkSimple
              some with
            ⟨pivot, suffixLength, suffixWalk, pivotInZ, suffixSimple,
              suffixLast, suffixSubset⟩
          cases suffixWalk with
          | refl =>
              have impossible := disjoint.yz yEnd yEndInY
              rw [pivotInZ] at impossible
              contradiction
          | @step restLength pivot middle endNode first rest =>
              have simpleParts : pivot ∉ rest.nodes ∧ rest.nodes.Nodup := by
                simpa [FiniteReachability.ExactWalk.nodes] using
                  (List.nodup_cons.mp (by
                    simpa [FiniteReachability.ExactWalk.nodes] using
                      suffixSimple))
              have restNoZ : forall node, node ∈ rest.nodes ->
                  z node = false := by
                intro node member
                have notPivot : node ≠ pivot := by
                  intro equal
                  subst node
                  exact simpleParts.1 member
                exact suffixLast node (by
                  simp [FiniteReachability.ExactWalk.nodes]
                  exact Or.inr member) notPivot
              let mappedRest := remapRule3ConditionedWalk_of_no_z G x z w
                rest restNoZ
              have middleNotZ : z middle = false :=
                restNoZ middle rest.mem_source
              let mappedSuffix : FiniteReachability.ExactWalk
                  (G.observedDirectedEdge
                    (GraphMutilation.bar
                      (NodeSet.union x
                        (G.nonAncestorsOf (GraphMutilation.bar x) z w))))
                  (restLength + 1) pivot yEnd :=
                FiniteReachability.ExactWalk.step
                  (observedDirectedEdge_rule3_of_bar_union_of_child_not_z
                    G x z w first middleNotZ)
                  mappedRest
              have mappedNodes : mappedSuffix.nodes =
                  (FiniteReachability.ExactWalk.step first rest).nodes := by
                simp only [mappedSuffix,
                  FiniteReachability.ExactWalk.nodes]
                change pivot ::
                    (remapRule3ConditionedWalk_of_no_z G x z w rest
                      restNoZ).nodes =
                  pivot :: rest.nodes
                rw [remapRule3ConditionedWalk_of_no_z_nodes G x z w rest
                  restNoZ]
              have mappedSimple : mappedSuffix.nodes.Nodup := by
                rw [mappedNodes]
                exact suffixSimple
              have mappedOpen : forall node, node ∈ mappedSuffix.nodes ->
                  ObservedGraph.blockedBy (NodeSet.union x w)
                    (.observed node) = false := by
                intro node member
                rw [mappedNodes] at member
                exact walkOpen node (suffixSubset node member)
              let mutilation := GraphMutilation.bar
                (NodeSet.union x
                  (G.nonAncestorsOf (GraphMutilation.bar x) z w))
              have separated' : PathSpecification.PathDSeparated G
                  mutilation y z (NodeSet.union x w) := by
                simpa [mutilation, GraphMutilation.bar] using separated
              have active := PathSpecification.ActivePath.ofOpenDirectedWalk
                G mutilation (NodeSet.union x w) mappedSuffix mappedSimple
                mappedOpen
              exact (separated'
                ⟨yEnd, pivot, yEndInY, pivotInZ, ⟨active.reverse⟩⟩).elim
    intro node member
    have notTrue := (List.any_eq_false.mp noneSelected) node member
    exact (by
      cases value : z node with
      | false => rfl
      | true => exact (notTrue value).elim)
  let mapped := remapRule3ConditionedWalk_of_no_z G x z w walk noZ
  have mappedNodes : mapped.nodes = walk.nodes := by
    simp [mapped]
  have mappedSimple : mapped.nodes.Nodup := by
    rw [mappedNodes]
    exact walkSimple
  have mappedOpen : forall node, node ∈ mapped.nodes ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed node) =
        false := by
    intro node member
    rw [mappedNodes] at member
    exact walkOpen node member
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  have yEndTarget : targets yEnd = true := by
    simp [targets, NodeSet.union, yEndInY]
  have mappedAncestor : forall node, node ∈ mapped.nodes ->
      G.ancestorOf mutilation targets (.observed node) = true := by
    intro node member
    have observed := G.observedAncestorOf_of_mem_walk mutilation targets
      mapped yEndTarget member
    exact FiniteLatentSCM.ancestorOf_of_observedAncestorOf G mutilation
      targets node observed
  have sourceToY := moralLeftSide_eq_of_open_observed_walk G mutilation
    y z (NodeSet.union x w) mapped mappedOpen (by
      simpa [targets] using mappedAncestor)
  have yOpen := FiniteLatentSCM.blockedBy_false_of_mem_y x y z w disjoint
    yEndInY
  have ySide := G.moralLeftSide_of_left mutilation y z
    (NodeSet.union x w) yEnd yEndInY (by
      simpa [ObservedGraph.blockedBy] using yOpen)
  have sourceOpen := mappedOpen source mapped.mem_source
  have sourceOutsideX : x source = false := by
    have outside : NodeSet.union x w source = false := by
      simpa [ObservedGraph.blockedBy] using sourceOpen
    exact (Bool.or_eq_false_iff.mp (by
      simpa [NodeSet.union] using outside)).1
  have sourceOutsideRemovable :
      G.nonAncestorsOf (GraphMutilation.bar x) z w source = false := by
    cases removable :
        G.nonAncestorsOf (GraphMutilation.bar x) z w source with
    | false => rfl
    | true =>
        have sourceInZ := ObservedGraph.nonAncestorsOf_subset_actions G
          (GraphMutilation.bar x) z w source removable
        rw [noZ source walk.mem_source] at sourceInZ
        contradiction
  have sourceIncoming : mutilation.removeIncoming source = false := by
    change NodeSet.union x
      (G.nonAncestorsOf (GraphMutilation.bar x) z w) source = false
    simp [NodeSet.union, sourceOutsideX, sourceOutsideRemovable]
  have sourceAncestor := mappedAncestor source mapped.mem_source
  refine ⟨source, sourceIncident, sourceIncoming, sourceAncestor,
    sourceOpen, ?_⟩
  exact sourceToY.trans ySide

/-- If a root affects a locally sensitive factor without being directly
incident to that factor vertex, its open relevance route meets the open `Z`
route at the conditioned collider.  Path d-separation therefore places the
root's incident source outside the `Y` moral component.

The excluded direct-incidence case is intentional and exact.  It is the case
where the root itself supplies a latent parent of the conditioned collider;
the subsequent component proof handles it using projected bidirected
incidence rather than pretending that the blocked factor vertex is open. -/
theorem rule3RootMoralRightWitness_of_sensitive_relevant_not_incident
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (child : Fin S.count) (root : Fin model.latent.count)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true)
    (sensitive : rule3WLocalInterventionSensitive G x z w child = true)
    (notIncident : model.latent.incident root child = false) :
    Rule3RootMoralRightWitness model G x y z w root := by
  have childInW : w child = true :=
    (Bool.and_eq_true_iff.mp sensitive).1
  have zOpen : forall source, z source = true ->
      ObservedGraph.blockedBy (NodeSet.union x w) (.observed source) =
        false := by
    intro source sourceInZ
    exact FiniteLatentSCM.blockedBy_false_of_mem_z x y z w disjoint
      sourceInZ
  have rootRoute := rule3LocalConditionRootWalk_of_relevant model G
    x z w assignment child root relevant
  have zRoute := rule3LocalSensitivityWalk_of_sensitive G x z w child
    sensitive zOpen
  rcases rootRoute with
    ⟨rootSource, rootIncident, rootIncoming, rootLength, rootWalk,
      rootProperOpen⟩
  rcases zRoute with
    ⟨zSource, zSourceInZ, zLength, zWalk, zProperOpen⟩
  have rootSourceDifferent : rootSource ≠ child := by
    intro equal
    subst rootSource
    rw [rootIncident] at notIncident
    contradiction
  have zSourceDifferent : zSource ≠ child := by
    intro equal
    subst zSource
    have impossible := disjoint.zw child zSourceInZ
    rw [childInW] at impossible
    contradiction
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  have separated' : PathSpecification.PathDSeparated G mutilation y z
      (NodeSet.union x w) := by
    simpa [mutilation, GraphMutilation.bar] using separated
  have childConditioned : NodeSet.union x w child = true := by
    simp [NodeSet.union, childInW]
  have sameSide := moralLeftSide_eq_of_open_observed_walks_to_conditioned
    G mutilation y z (NodeSet.union x w) rootWalk zWalk
    rootSourceDifferent zSourceDifferent childConditioned rootProperOpen
    zProperOpen
  have zSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
      (.observed zSource) = false :=
    G.moralLeftSide_not_of_right mutilation y z (NodeSet.union x w)
      separated' zSource zSourceInZ (zOpen zSource zSourceInZ)
  have rootOpen := rootProperOpen rootSource rootWalk.mem_source
    rootSourceDifferent
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  have childTarget : targets child = true := by
    simp [targets, NodeSet.union, childInW]
  have rootObservedAncestor := G.observedAncestorOf_of_mem_walk
    mutilation targets rootWalk childTarget rootWalk.mem_source
  have rootAncestor := FiniteLatentSCM.ancestorOf_of_observedAncestorOf
    G mutilation targets rootSource rootObservedAncestor
  refine ⟨rootSource, rootIncident, rootIncoming, rootAncestor,
    rootOpen, ?_⟩
  exact sameSide.trans zSide

/-- One concrete latent root cannot have free ancestral representatives on
opposite sides of rule 3's canonical moral separator.

The representatives need not be the same observed vertex.  If they differ,
compatibility projects their shared concrete root to a bidirected edge of
`G`; if they coincide, the same lemma closes the reflexive case directly.
Because both representatives survive the incoming cut, are ancestral to the
rule-3 cylinders, and are open under `X ∪ W`, the intervening canonical
latent-pair vertex lies in the open ancestral moral graph.  Moral-side
membership must therefore agree, contradicting the stored `true` and
`false` labels. -/
theorem rule3RootMoralWitnesses_disjoint
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (root : Fin model.latent.count)
    (leftWitness : Rule3RootMoralLeftWitness model G x y z w root)
    (rightWitness : Rule3RootMoralRightWitness model G x y z w root) :
    False := by
  let mutilation := GraphMutilation.bar
    (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
  let targets := NodeSet.union y (NodeSet.union z (NodeSet.union x w))
  rcases leftWitness with
    ⟨leftSource, leftIncident, leftIncoming, leftAncestor, leftOpen,
      leftSide⟩
  rcases rightWitness with
    ⟨rightSource, rightIncident, rightIncoming, rightAncestor, rightOpen,
      rightSide⟩
  have sameSide := FiniteLatentSCM.moralLeftSide_eq_of_shared_latent
    model G projected
    mutilation y z (NodeSet.union x w) root leftSource rightSource
    leftIncident rightIncident leftIncoming rightIncoming leftAncestor
    rightAncestor (by
      simpa [ObservedGraph.blockedBy] using leftOpen) (by
      simpa [ObservedGraph.blockedBy] using rightOpen)
  rw [leftSide, rightSide] at sameSide
  contradiction

/-- A root already represented on the `Y` moral side cannot be relevant to a
locally `Z`-sensitive conditioning factor.

There are two exhaustive Boolean incidence cases.  A nonincident root has an
ordinary open relevance route and therefore obtains a right-side witness.
For direct incidence, projection turns the concrete root into the canonical
latent parent of the conditioned factor; moralizing that collider joins the
left representative to the open `Z` route.  Both cases contradict path
separation without deciding a proposition or selecting an existential
witness into data. -/
theorem rule3RootMoralLeftWitness_excludes_sensitive_relevance
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (child : Fin S.count) (root : Fin model.latent.count)
    (leftWitness : Rule3RootMoralLeftWitness model G x y z w root)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true)
    (sensitive : rule3WLocalInterventionSensitive G x z w child = true) :
    False := by
  cases incident : model.latent.incident root child with
  | false =>
      have rightWitness :=
        rule3RootMoralRightWitness_of_sensitive_relevant_not_incident
          model G x y z w assignment disjoint separated child root relevant
          sensitive incident
      exact rule3RootMoralWitnesses_disjoint model G projected x y z w root
        leftWitness rightWitness
  | true =>
      let mutilation := GraphMutilation.bar
        (NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w))
      rcases leftWitness with
        ⟨leftSource, leftIncident, leftIncoming, leftAncestor, leftOpen,
          leftSide⟩
      have childInW : w child = true :=
        (Bool.and_eq_true_iff.mp sensitive).1
      have childConditioned : NodeSet.union x w child = true := by
        simp [NodeSet.union, childInW]
      have zOpen : forall source, z source = true ->
          ObservedGraph.blockedBy (NodeSet.union x w) (.observed source) =
            false := by
        intro source sourceInZ
        exact FiniteLatentSCM.blockedBy_false_of_mem_z x y z w disjoint
          sourceInZ
      rcases rule3LocalSensitivityWalk_of_sensitive G x z w child sensitive
          zOpen with
        ⟨zSource, zSourceInZ, zLength, zWalk, zProperOpen⟩
      have zSourceDifferent : zSource ≠ child := by
        intro equal
        subst zSource
        have impossible := disjoint.zw child zSourceInZ
        rw [childInW] at impossible
        contradiction
      have sameSide :=
        moralLeftSide_eq_of_shared_latent_and_open_walk_to_conditioned
          model G projected mutilation y z (NodeSet.union x w) root
          leftSource child zSource leftIncident incident leftIncoming
          leftAncestor leftOpen zWalk zSourceDifferent childConditioned
          zProperOpen
      have separated' : PathSpecification.PathDSeparated G mutilation y z
          (NodeSet.union x w) := by
        simpa [mutilation, GraphMutilation.bar] using separated
      have zSide : G.moralLeftSide mutilation y z (NodeSet.union x w)
          (.observed zSource) = false :=
        G.moralLeftSide_not_of_right mutilation y z (NodeSet.union x w)
          separated' zSource zSourceInZ (zOpen zSource zSourceInZ)
      rw [leftSide, zSide] at sameSide
      contradiction

/-- A latent root needed by the `Y` cylinder cannot also affect a locally
`Z`-sensitive conditioning factor.  The seed route supplies the canonical
left-side representative; the preceding theorem handles both ordinary and
direct incidence at the factor. -/
theorem rule3_y_relevant_root_excludes_sensitive_relevance
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (child : Fin S.count) (root : Fin model.latent.count)
    (yRelevant : model.latentRelevantUnder
      ((Kernel.mk NodeSet.empty (NodeSet.union x w)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) root = true)
    (factorRelevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true)
    (sensitive : rule3WLocalInterventionSensitive G x z w child = true) :
    False :=
  rule3RootMoralLeftWitness_excludes_sensitive_relevance model G projected
    x y z w assignment disjoint separated child root
    (rule3RootMoralLeftWitness_of_y_relevant model G x y z w assignment
      disjoint separated root yRelevant)
    factorRelevant sensitive

/-- A local conditioning factor touched directly by a `Y`-relevant root is
invariant under adding `do(Z)`.  This is the zero-edge case of the finite
root-component argument: if the factor were sensitive, the preceding
separator theorem would produce the forbidden `Y`--`Z` connection. -/
theorem rule3WLocalInterventionInvariant_of_y_relevant_root
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (child : Fin S.count) (root : Fin model.latent.count)
    (yRelevant : model.latentRelevantUnder
      ((Kernel.mk NodeSet.empty (NodeSet.union x w)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) root = true)
    (factorRelevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true) :
    rule3WLocalInterventionInvariant G x z w child = true := by
  have childInW : w child = true :=
    (Bool.and_eq_true_iff.mp factorRelevant).1
  cases sensitive : rule3WLocalInterventionSensitive G x z w child with
  | false =>
      simp [rule3WLocalInterventionInvariant, NodeSet.diff, childInW,
        sensitive]
  | true =>
      exact (rule3_y_relevant_root_excludes_sensitive_relevance model G
        projected x y z w assignment disjoint separated child root yRelevant
        factorRelevant sensitive).elim

/-- No selected `Z` vertex reaches a locally invariant conditioning factor. -/
theorem rule3_z_not_ancestral_local_invariant_w
    (G : ObservedGraph S) (x z w : NodeSet S)
    {child source : Fin S.count}
    (childInvariant : rule3WLocalInterventionInvariant G x z w child = true)
    (sourceInZ : z source = true) :
    FiniteLatentSCM.ancestralInBar G
      (localConditionAction (NodeSet.union x z) w child)
      (NodeSet.singleton child) source = false := by
  have childNotSensitive :
      rule3WLocalInterventionSensitive G x z w child = false :=
    NodeSet.Disjoint.diff_right w
      (rule3WLocalInterventionSensitive G x z w) child childInvariant
  cases ancestor : FiniteLatentSCM.ancestralInBar G
      (localConditionAction (NodeSet.union x z) w child)
      (NodeSet.singleton child) source with
  | false => rfl
  | true =>
      have meetsZ : NodeSet.meetsBool
          (FiniteLatentSCM.ancestralInBar G
            (localConditionAction (NodeSet.union x z) w child)
            (NodeSet.singleton child)) z = true :=
        (NodeSet.meetsBool_eq_true_iff _ _).mpr
          ⟨source, ancestor, sourceInZ⟩
      have childInW : w child = true :=
        NodeSet.diff_subset_left w
          (rule3WLocalInterventionSensitive G x z w) child childInvariant
      have childSensitive :
          rule3WLocalInterventionSensitive G x z w child = true := by
        simp [rule3WLocalInterventionSensitive, childInW, meetsZ]
      rw [childSensitive] at childNotSensitive
      contradiction

theorem rule3WConditionRootAdjacent_of_relevant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count) (left right : Fin model.latent.count)
    (leftRelevant : rule3WConditionRootRelevant model G x z w assignment
      child left = true)
    (rightRelevant : rule3WConditionRootRelevant model G x z w assignment
      child right = true) :
    rule3WConditionRootAdjacent model G x z w assignment left right = true :=
  finAny_eq_true_of _ child
    (Bool.and_eq_true_iff.mpr ⟨leftRelevant, rightRelevant⟩)

/-- Every seed root is in the component, via the reflexive bounded walk. -/
theorem rule3YConditionLatentComponent_of_y_relevant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (root : Fin model.latent.count)
    (relevant : model.latentRelevantUnder
      ((Kernel.mk NodeSet.empty (NodeSet.union x w)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) root = true) :
    rule3YConditionLatentComponent model G x y z w assignment root = true := by
  apply finAny_eq_true_of _ root
  apply Bool.and_eq_true_iff.mpr
  refine ⟨relevant, ?_⟩
  have complete : forall latent : Fin model.latent.count,
      latent ∈ List.ofFn (fun i : Fin model.latent.count => i) :=
    fun latent => List.mem_ofFn.mpr ⟨latent, rfl⟩
  exact (FiniteReachability.within_eq_true_iff_boundedWalk finBeq
    (List.ofFn (fun latent : Fin model.latent.count => latent))
    (rule3WConditionRootAdjacent model G x z w assignment)
    finBeq_eq_true_iff complete
    (List.ofFn (fun latent : Fin model.latent.count => latent)).length
    root root).mpr
      (FiniteReachability.BoundedWalk.refl _ _ root)

/-- The generated root family is closed across every conditioning-factor
edge. -/
theorem rule3YConditionLatentComponent_closed
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (left right : Fin model.latent.count)
    (leftIn : rule3YConditionLatentComponent model G x y z w assignment
      left = true)
    (edge : rule3WConditionRootAdjacent model G x z w assignment
      left right = true) :
    rule3YConditionLatentComponent model G x y z w assignment right = true := by
  rcases (finAny_eq_true_iff _).mp (by
      simpa [rule3YConditionLatentComponent] using leftIn) with
    ⟨seed, seedData⟩
  rcases Bool.and_eq_true_iff.mp seedData with
    ⟨seedRelevant, seedReachesLeft⟩
  let roots := List.ofFn (fun latent : Fin model.latent.count => latent)
  let adjacent := rule3WConditionRootAdjacent model G x z w assignment
  have complete : forall latent : Fin model.latent.count, latent ∈ roots :=
    fun latent => List.mem_ofFn.mpr ⟨latent, rfl⟩
  have seedToLeft : FiniteReachability.BoundedWalk adjacent roots.length
      seed left :=
    (FiniteReachability.within_eq_true_iff_boundedWalk finBeq roots adjacent
      finBeq_eq_true_iff complete roots.length seed left).mp
      (by simpa [roots, adjacent] using seedReachesLeft)
  have leftToRight : FiniteReachability.BoundedWalk adjacent 1 left right :=
    ⟨1, Nat.le_refl _,
      ⟨FiniteReachability.ExactWalk.step (by simpa [adjacent] using edge)
        (FiniteReachability.ExactWalk.refl right)⟩⟩
  have seedToRightReachable : FiniteReachability.Reachable adjacent seed right :=
    FiniteReachability.Reachable.of_bounded
      (FiniteReachability.BoundedWalk.trans seedToLeft leftToRight)
  have seedToRight : FiniteReachability.BoundedWalk adjacent roots.length
      seed right :=
    FiniteReachability.boundedWalk_of_reachable finBeq roots adjacent
      finBeq_eq_true_iff complete seedToRightReachable
  have found : FiniteReachability.within finBeq roots adjacent roots.length
      seed right = true :=
    (FiniteReachability.within_eq_true_iff_boundedWalk finBeq roots adjacent
      finBeq_eq_true_iff complete roots.length seed right).mpr seedToRight
  apply (finAny_eq_true_iff _).mpr
  exact ⟨seed, Bool.and_eq_true_iff.mpr ⟨seedRelevant,
    by simpa [roots, adjacent] using found⟩⟩

/-- Structural route carried by a common rule-3 conditioning factor.

The start root affects the `Y` cylinder, the end root affects the displayed
local factor, and the bounded walk alternates through factors on which two
roots are simultaneously relevant.  Keeping this package Prop-valued permits
constructive elimination of the finite witnesses while avoiding any choice
of roots in executable data. -/
def Rule3WConditionCommonRoute (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) (child : Fin S.count) : Prop :=
  Exists fun seed : Fin model.latent.count =>
    Exists fun terminal : Fin model.latent.count =>
      model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) seed =
            true /\
        rule3WConditionRootRelevant model G x z w assignment child terminal =
          true /\
        FiniteReachability.BoundedWalk
          (rule3WConditionRootAdjacent model G x z w assignment)
          (List.ofFn
            (fun latent : Fin model.latent.count => latent)).length
          seed terminal

/-- Unpack membership in the common block into its generic bounded root
route.  This replaces branch-depth enumeration with the exact reachability
witness already computed by `rule3YConditionLatentComponent`. -/
def rule3WConditionCommonRoute_of_common
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count)
    (common : rule3WConditionCommon model G x y z w assignment child = true) :
    Rule3WConditionCommonRoute model G x y z w assignment child := by
  rcases (finAny_eq_true_iff _).mp (by
      simpa [rule3WConditionCommon] using common) with
    ⟨terminal, terminalData⟩
  rcases Bool.and_eq_true_iff.mp terminalData with
    ⟨terminalRelevant, terminalSelected⟩
  rcases (finAny_eq_true_iff _).mp (by
      simpa [rule3YConditionLatentComponent] using terminalSelected) with
    ⟨seed, seedData⟩
  rcases Bool.and_eq_true_iff.mp seedData with
    ⟨seedRelevant, seedReaches⟩
  let roots := List.ofFn
    (fun latent : Fin model.latent.count => latent)
  let adjacent := rule3WConditionRootAdjacent model G x z w assignment
  have complete : forall latent : Fin model.latent.count, latent ∈ roots :=
    fun latent => List.mem_ofFn.mpr ⟨latent, rfl⟩
  have route : FiniteReachability.BoundedWalk adjacent roots.length seed
      terminal :=
    (FiniteReachability.within_eq_true_iff_boundedWalk finBeq roots adjacent
      finBeq_eq_true_iff complete roots.length seed terminal).mp (by
        simpa [roots, adjacent] using seedReaches)
  exact ⟨seed, terminal, seedRelevant, terminalRelevant, by
    simpa [roots, adjacent] using route⟩

/-- Path separation places every factor in the `Y`-connected conditioning
component inside the locally intervention-invariant block.

Membership in the common block yields a bounded root path from a root needed
by `Y` to a root needed by the factor.  The path's exact witness is consumed
by `rule3FactorMoralLeftParent_of_root_walk`, producing a `Y`-side parent of
the factor for every possible path length.  Local sensitivity would provide
an open `Z`-side parent of the same conditioned collider, contradicting the
canonical moral separator.  Therefore the sensitivity Boolean is false and
the factor belongs to the complementary invariant block.

All witness extraction remains in `Prop`: no root, path, or factor is chosen
into executable data, and the proof uses neither choice nor excluded middle. -/
theorem rule3WConditionCommon_subset_local_invariant_of_path
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x
            (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w)) :
    NodeSet.Subset
      (rule3WConditionCommon model G x y z w assignment)
      (rule3WLocalInterventionInvariant G x z w) := by
  intro child common
  rcases rule3WConditionCommonRoute_of_common model G x y z w assignment
      child common with
    ⟨seed, terminal, seedRelevant, terminalRelevant, bounded⟩
  rcases bounded with ⟨length, _bound, exactWalk⟩
  rcases exactWalk with ⟨walk⟩
  have seedWitness := rule3RootMoralLeftWitness_of_y_relevant model G
    x y z w assignment disjoint separated seed seedRelevant
  have factorParent := rule3FactorMoralLeftParent_of_root_walk model G
    projected x y z w assignment disjoint walk seedWitness child
    terminalRelevant
  have childInW : w child = true :=
    (Bool.and_eq_true_iff.mp terminalRelevant).1
  cases sensitive : rule3WLocalInterventionSensitive G x z w child with
  | false =>
      simp [rule3WLocalInterventionInvariant, NodeSet.diff, childInW,
        sensitive]
  | true =>
      exact (Rule3FactorMoralLeftParent.excludes_sensitive G x y z w
        disjoint separated child factorParent sensitive).elim

/-- Every root relevant to a common conditioning factor belongs to the
generated component. -/
theorem rule3WConditionCommon_root_selected
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count) (root : Fin model.latent.count)
    (common : rule3WConditionCommon model G x y z w assignment child = true)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true) :
    rule3YConditionLatentComponent model G x y z w assignment root = true := by
  rcases (finAny_eq_true_iff _).mp (by
      simpa [rule3WConditionCommon] using common) with ⟨pivot, pivotData⟩
  rcases Bool.and_eq_true_iff.mp pivotData with
    ⟨pivotRelevant, pivotSelected⟩
  exact rule3YConditionLatentComponent_closed model G x y z w assignment
    pivot root pivotSelected
    (rule3WConditionRootAdjacent_of_relevant model G x z w assignment
      child pivot root pivotRelevant relevant)

/-- A residual factor contains no root from the generated component. -/
theorem rule3WConditionResidual_root_unselected
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count) (root : Fin model.latent.count)
    (residual : rule3WConditionResidual model G x y z w assignment child =
      true)
    (relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true) :
    rule3YConditionLatentComponent model G x y z w assignment root = false := by
  have notCommon :
      rule3WConditionCommon model G x y z w assignment child = false :=
    NodeSet.Disjoint.diff_right w
      (rule3WConditionCommon model G x y z w assignment) child residual
  cases selected :
      rule3YConditionLatentComponent model G x y z w assignment root with
  | false => rfl
  | true =>
      have common :
          rule3WConditionCommon model G x y z w assignment child = true :=
        finAny_eq_true_of _ root
          (Bool.and_eq_true_iff.mpr ⟨relevant, selected⟩)
      rw [common] at notCommon
      contradiction

theorem rule3WConditionCommon_subset_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment) :
    NodeSet.Subset (rule3WConditionCommon model G x y z w assignment) w := by
  intro child common
  rcases (finAny_eq_true_iff _).mp (by
      simpa [rule3WConditionCommon] using common) with ⟨root, rootData⟩
  have relevant : rule3WConditionRootRelevant model G x z w assignment
      child root = true := (Bool.and_eq_true_iff.mp rootData).1
  exact (Bool.and_eq_true_iff.mp relevant).1

/-- The connected common block and its complement cover all of `W`. -/
theorem rule3WConditionSplit_union
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment) :
    NodeSet.union (rule3WConditionCommon model G x y z w assignment)
      (rule3WConditionResidual model G x y z w assignment) = w := by
  funext child
  have subset := rule3WConditionCommon_subset_w model G x y z w assignment
    child
  simp [rule3WConditionResidual, NodeSet.union, NodeSet.diff]
  cases hw : w child with
  | false =>
      cases hc : rule3WConditionCommon model G x y z w assignment child with
      | false => simp
      | true => exact (Bool.false_ne_true (hw.symm.trans (subset hc))).elim
  | true =>
      cases hc : rule3WConditionCommon model G x y z w assignment child <;>
        simp

/-- A local `W` factor is unchanged by adding `do(Z)` when its vertex lies
in the local intervention-invariant block. -/
theorem rule3LocalConditionFactor_eq_of_local_invariant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x z w : NodeSet S) (assignment : S.Assignment)
    (child : Fin S.count)
    (invariant : rule3WLocalInterventionInvariant G x z w child = true)
    (roots : model.latent.Assignment) :
    localConditionFactor model (NodeSet.union x z) w assignment child roots =
      localConditionFactor model x w assignment child roots := by
  let base := localConditionAction x w child
  have actionEq : NodeSet.union base z =
      localConditionAction (NodeSet.union x z) w child := by
    funext node
    simp only [base, localConditionAction, NodeSet.union]
    cases hx : x node <;> cases hz : z node <;>
      cases hp : conditioningPrefix w child node <;> rfl
  have zAvoids : forall source, z source = true ->
      FiniteLatentSCM.ancestralInBar G (NodeSet.union base z)
        (NodeSet.singleton child) source = false := by
    intro source sourceInZ
    have localAvoids := rule3_z_not_ancestral_local_invariant_w G x z w
      invariant sourceInZ
    simpa [actionEq] using localAvoids
  have evaluated :=
    evalUnder_bar_union_eq_on_of_z_not_ancestral model G base z
      (NodeSet.singleton child) assignment zAvoids roots child
      ((NodeSet.singleton_eq_true_iff child child).mpr rfl)
  unfold localConditionFactor
  have evaluated' :
      model.evalUnder
          ((Kernel.mk NodeSet.empty
            (localConditionAction (NodeSet.union x z) w child)
            NodeSet.empty).intervention assignment) roots child =
        model.evalUnder
          ((Kernel.mk NodeSet.empty (localConditionAction x w child)
            NodeSet.empty).intervention assignment) roots child := by
    simpa [base, actionEq] using evaluated
  exact congrArg (fun value => decide (value = assignment child)) evaluated'

/-- The conjunction of all connected common factors is therefore identical
under the left and right rule-3 interventions. -/
theorem rule3LocalConditionCommon_eq_of_subset_local_invariant
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (subsetInvariant : NodeSet.Subset
      (rule3WConditionCommon model G x y z w assignment)
      (rule3WLocalInterventionInvariant G x z w))
    (roots : model.latent.Assignment) :
    localConditionEvent model (NodeSet.union x z) w
        (rule3WConditionCommon model G x y z w assignment) assignment roots =
      localConditionEvent model x w
        (rule3WConditionCommon model G x y z w assignment) assignment
        roots := by
  unfold localConditionEvent
  apply finAll_congr
  intro child
  cases common : rule3WConditionCommon model G x y z w assignment child with
  | false => rfl
  | true =>
      simp only [↓reduceIte]
      exact rule3LocalConditionFactor_eq_of_local_invariant model G
        x z w assignment child (subsetInvariant child common) roots

/-- When no `Z` vertex ancestors `W` in `G_{\overline{X}}`, the `W`
cylinders under `do(X ∪ Z)` and `do(X)` coincide: intervening on `Z`
cannot reach `W`. -/
theorem agreesOn_rule3W_eq_of_z_avoids_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hrem : G.nonAncestorsOf (GraphMutilation.bar x) z w = z)
    (roots : model.latent.Assignment) :
    Kernel.agreesOn w assignment
        (model.evalUnder
          ((rule3Left x y z w).intervention assignment) roots) =
      Kernel.agreesOn w assignment
        (model.evalUnder
          ((rule3Right x y z w).intervention assignment) roots) := by
  have invariant :=
    agreesOn_evalUnder_bar_union_eq_of_z_not_ancestral model G x z w
      assignment
      (fun i hzi =>
        FiniteLatentSCM.rule3_z_not_ancestral_w_of_z_avoids_w G x z w
          hrem hzi)
      roots
  simpa [rule3Left, rule3Right, Kernel.intervention] using invariant

/-- `Y` under `do(X ∪ W ∪ Z)` equals `Y` under `do(X ∪ W)`: d-separation
in the rule-3 side graph forbids `Z` from ancestoring `Y` after incoming
arrows to `W` are cut. -/
theorem agreesOn_rule3Y_eq_of_union_xw
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (roots : model.latent.Assignment) :
    Kernel.agreesOn y assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty
            (NodeSet.union (NodeSet.union x w) z)
            NodeSet.empty).intervention assignment) roots) =
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment) roots) := by
  unfold Kernel.agreesOn
  apply finAll_congr
  intro child
  cases hy : y child with
  | false =>
      rfl
  | true =>
      have hanc :
          FiniteLatentSCM.ancestralInBar G
            (NodeSet.union (NodeSet.union x w) z) y child = true :=
        FiniteLatentSCM.observedAncestorOf_self G
          (GraphMutilation.bar (NodeSet.union (NodeSet.union x w) z)) y hy
      have hclosed :=
        FiniteLatentSCM.observedAncestorOf_backwardClosedUnder model G
          (NodeSet.union (NodeSet.union x w) z) y assignment
      have hagree :
          forall i,
            FiniteLatentSCM.ancestralInBar G
                (NodeSet.union (NodeSet.union x w) z) y i = true ->
              ((Kernel.mk NodeSet.empty
                  (NodeSet.union (NodeSet.union x w) z)
                  NodeSet.empty).intervention assignment i) =
                ((Kernel.mk NodeSet.empty (NodeSet.union x w)
                  NodeSet.empty).intervention assignment i) := by
        intro i hi
        have hz : z i = false := by
          cases hzi : z i with
          | false =>
              rfl
          | true =>
              have hfalse :=
                FiniteLatentSCM.rule3_z_not_ancestral_of_union_xw G x y z w
                  disjoint separated hzi
              simpa [FiniteLatentSCM.ancestralInBar] using
                (hfalse.symm.trans hi)
        have hinterL :
            (Kernel.mk NodeSet.empty
                (NodeSet.union (NodeSet.union x w) z)
                NodeSet.empty).intervention assignment i =
              (if NodeSet.union (NodeSet.union x w) z i
                then some (assignment i) else none) := by
          simp [Kernel.intervention]
        have hinterR :
            (Kernel.mk NodeSet.empty (NodeSet.union x w)
                NodeSet.empty).intervention assignment i =
              (if NodeSet.union x w i then some (assignment i)
                else none) := by
          simp [Kernel.intervention]
        have hxZ : NodeSet.union (NodeSet.union x w) z i =
            NodeSet.union x w i := by
          simp [NodeSet.union, hz]
        simp [hinterL, hinterR, hxZ]
      have heval :=
        FiniteLatentSCM.evalUnder_eq_on_of_intervention_agree_on_closed
          model
          ((Kernel.mk NodeSet.empty
            (NodeSet.union (NodeSet.union x w) z)
            NodeSet.empty).intervention assignment)
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G
            (NodeSet.union (NodeSet.union x w) z) y)
          roots hclosed hagree child hanc
      simp [heval]

/-- Rule-3 left numerator `Y ∧ W` under `do(X ∪ Z)` rewrites as the `W`
cylinder times `Y` under `do(X ∪ Z ∪ W)`. -/
theorem agreesOn_rule3Left_evalUnder_union_eq
    (model : FiniteLatentSCM S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (roots : model.latent.Assignment) :
    (Kernel.agreesOn y assignment
        (model.evalUnder ((rule3Left x y z w).intervention assignment)
          roots) &&
      Kernel.agreesOn w assignment
        (model.evalUnder ((rule3Left x y z w).intervention assignment)
          roots)) =
      (Kernel.agreesOn w assignment
        (model.evalUnder ((rule3Left x y z w).intervention assignment)
          roots) &&
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty
            (NodeSet.union (NodeSet.union x z) w)
            NodeSet.empty).intervention assignment) roots)) := by
  have hinter :
      (rule3Left x y z w).intervention assignment =
        (Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment := by
    funext i
    simp [rule3Left, Kernel.intervention]
  rw [hinter]
  conv =>
    lhs
    rw [Bool.and_comm]
  exact agreesOn_and_evalUnder_union_eq model (NodeSet.union x z) w y
    assignment roots

/-- Rule-3 right numerator `Y ∧ W` under `do(X)` rewrites as the `W`
cylinder times `Y` under `do(X ∪ W)`. -/
theorem agreesOn_rule3Right_evalUnder_union_eq
    (model : FiniteLatentSCM S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (roots : model.latent.Assignment) :
    (Kernel.agreesOn y assignment
        (model.evalUnder ((rule3Right x y z w).intervention assignment)
          roots) &&
      Kernel.agreesOn w assignment
        (model.evalUnder ((rule3Right x y z w).intervention assignment)
          roots)) =
      (Kernel.agreesOn w assignment
        (model.evalUnder ((rule3Right x y z w).intervention assignment)
          roots) &&
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment) roots)) := by
  have hinter :
      (rule3Right x y z w).intervention assignment =
        (Kernel.mk NodeSet.empty x NodeSet.empty).intervention
          assignment := by
    funext i
    simp [rule3Right, Kernel.intervention]
  rw [hinter]
  conv =>
    lhs
    rw [Bool.and_comm]
  exact agreesOn_and_evalUnder_union_eq model x w y assignment roots

/-- Combined given-`W` rewrite of the rule-3 left numerator onto
`Y` under `do(X ∪ W)`. -/
theorem agreesOn_rule3Left_numerator_eq_given_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (roots : model.latent.Assignment) :
    (Kernel.agreesOn y assignment
        (model.evalUnder ((rule3Left x y z w).intervention assignment)
          roots) &&
      Kernel.agreesOn w assignment
        (model.evalUnder ((rule3Left x y z w).intervention assignment)
          roots)) =
      (Kernel.agreesOn w assignment
        (model.evalUnder ((rule3Left x y z w).intervention assignment)
          roots) &&
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment) roots)) := by
  have hunion :
      NodeSet.union (NodeSet.union x z) w =
        NodeSet.union (NodeSet.union x w) z := by
    rw [NodeSet.union_assoc, NodeSet.union_comm z w, ← NodeSet.union_assoc]
  rw [agreesOn_rule3Left_evalUnder_union_eq]
  rw [hunion]
  have hy :=
    agreesOn_rule3Y_eq_of_union_xw model G x y z w assignment disjoint
      separated roots
  rw [hy]

/-- A `do(X ∪ W)`-relevant ancestor of `Y` that is also relevant to `W`
under `do(X ∪ Z)` or `do(X)`.  When this is false, the given-`W` cylinders
factor across the `Y` mask. -/
def rule3YWLatentOverlap (model : FiniteLatentSCM S)
    (G : ObservedGraph S) (x y z w : NodeSet S)
    (assignment : S.Assignment) : Bool :=
  finAny model.latent.count (fun root =>
    model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (NodeSet.union x w)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) root &&
      (model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x z)
            NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) w) root ||
        model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention
            assignment)
          (FiniteLatentSCM.ancestralInBar G x w) root))

/-- Empty `W` has no ancestral latents, so it cannot overlap the `Y` mask. -/
theorem rule3YWLatentOverlap_eq_false_of_empty_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hw : NodeSet.isEmpty w = true) :
    rule3YWLatentOverlap model G x y z w assignment = false := by
  have hw' : w = NodeSet.empty := NodeSet.eq_empty_of_isEmpty hw
  subst hw'
  refine (finAny_eq_false_iff _).mpr fun root => ?_
  have hL :
      model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x z)
            NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
            NodeSet.empty) root = false := by
    simpa [FiniteLatentSCM.ancestralInBar_eq_empty] using
      FiniteLatentSCM.latentRelevantUnder_empty model
        ((Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment) root
  have hR :
      model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention
            assignment)
          (FiniteLatentSCM.ancestralInBar G x NodeSet.empty) root =
            false := by
    simpa [FiniteLatentSCM.ancestralInBar_eq_empty] using
      FiniteLatentSCM.latentRelevantUnder_empty model
        ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention
          assignment) root
  simp [hL, hR]

/-- Empty `Y` has no ancestral latents, so the given-`W` overlap is false. -/
theorem rule3YWLatentOverlap_eq_false_of_empty_y
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hy : NodeSet.isEmpty y = true) :
    rule3YWLatentOverlap model G x y z w assignment = false := by
  have hy' : y = NodeSet.empty := NodeSet.eq_empty_of_isEmpty hy
  subst hy'
  refine (finAny_eq_false_iff _).mpr fun root => ?_
  have hY :
      model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w)
            NodeSet.empty) root = false := by
    simpa [FiniteLatentSCM.ancestralInBar_eq_empty] using
      FiniteLatentSCM.latentRelevantUnder_empty model
        ((Kernel.mk NodeSet.empty (NodeSet.union x w)
          NodeSet.empty).intervention assignment) root
  simp [hY]

theorem rule3YWLatentSeparatedAcross_left_of_overlap
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hoverlap : rule3YWLatentOverlap model G x y z w assignment = false) :
    model.LatentSeparatedAcross
      ((Kernel.mk NodeSet.empty (NodeSet.union x w)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y)
      ((Kernel.mk NodeSet.empty (NodeSet.union x z)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) w) := by
  intro root hyRel
  have hall := (finAny_eq_false_iff _).mp hoverlap root
  cases hL :
      model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) w) root with
  | false =>
      rfl
  | true =>
      simp [hyRel, hL] at hall

theorem rule3YWLatentSeparatedAcross_right_of_overlap
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hoverlap : rule3YWLatentOverlap model G x y z w assignment = false) :
    model.LatentSeparatedAcross
      ((Kernel.mk NodeSet.empty (NodeSet.union x w)
        NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y)
      ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
      (FiniteLatentSCM.ancestralInBar G x w) := by
  intro root hyRel
  have hall := (finAny_eq_false_iff _).mp hoverlap root
  cases hR :
      model.latentRelevantUnder
        ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G x w) root with
  | false =>
      rfl
  | true =>
      simp [hyRel, hR] at hall

/--
The factorization actually needed by the nontrivial given-`W` case of rule 3.

After conditioning is rewritten as intervention on `W`, the `Y` cylinder is
the same on both sides by the rule-3 path condition.  The two original `W`
cylinders may nevertheless share latent roots with that common `Y` cylinder.
Such shared dependence is represented by `commonCondition`, while the parts
of `W` that differ between `do(X ∪ Z)` and `do(X)` are kept in the two
residual events on unselected roots.

Unlike `rule3YWLatentOverlap = false`, this interface does not demand that
`Y` and `W` be independent.  It records only the common/residual decomposition
needed for cancellation in the conditional cross product.
-/
structure Rule3GivenWFactorization
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment) where
  selected : Fin model.latent.count -> Bool
  commonCondition : model.latent.Assignment -> Bool
  leftResidual : model.latent.Assignment -> Bool
  rightResidual : model.latent.Assignment -> Bool
  yDepends : CanonicalFactorization.DependsOnSelected
    model.latent.count model.latent.Value selected
    (fun roots =>
      Kernel.agreesOn y assignment
        (model.evalUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x w)
            NodeSet.empty).intervention assignment) roots))
  commonConditionDepends : CanonicalFactorization.DependsOnSelected
    model.latent.count model.latent.Value selected commonCondition
  leftResidualDepends : CanonicalFactorization.DependsOnUnselected
    model.latent.count model.latent.Value selected leftResidual
  rightResidualDepends : CanonicalFactorization.DependsOnUnselected
    model.latent.count model.latent.Value selected rightResidual
  leftCondition :
    productPreimage model (rule3Left x y z w) assignment
        ((rule3Left x y z w).conditionEvent assignment) =
      Probability.inter commonCondition leftResidual
  rightCondition :
    productPreimage model (rule3Right x y z w) assignment
        ((rule3Right x y z w).conditionEvent assignment) =
      Probability.inter commonCondition rightResidual

/--
Build the rule-3 common/residual event factorization from an actual split of
the conditioned vertices.

The `common` block may depend on the same selected latent roots as `Y`, but
its agreement cylinder must be unchanged by adding the `Z` intervention.
The complementary `residual` block may have different cylinders on the two
sides, provided both depend only on unselected roots.  This is the graph-level
shape expected from a moral separator: dependence shared by `Y` and `W` is
retained and cancelled, rather than incorrectly ruled out.
-/
def Rule3GivenWFactorization.of_node_split
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (selected : Fin model.latent.count -> Bool)
    (common residual : NodeSet S)
    (covers : NodeSet.union common residual = w)
    (commonInvariant : forall roots,
      Kernel.agreesOn common assignment
          (model.evalUnder
            ((rule3Left x y z w).intervention assignment) roots) =
        Kernel.agreesOn common assignment
          (model.evalUnder
            ((rule3Right x y z w).intervention assignment) roots))
    (yDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected
      (fun roots =>
        Kernel.agreesOn y assignment
          (model.evalUnder
            ((Kernel.mk NodeSet.empty (NodeSet.union x w)
              NodeSet.empty).intervention assignment) roots)))
    (commonDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected
      (fun roots =>
        Kernel.agreesOn common assignment
          (model.evalUnder
            ((rule3Left x y z w).intervention assignment) roots)))
    (leftResidualDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected
      (fun roots =>
        Kernel.agreesOn residual assignment
          (model.evalUnder
            ((rule3Left x y z w).intervention assignment) roots)))
    (rightResidualDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected
      (fun roots =>
        Kernel.agreesOn residual assignment
          (model.evalUnder
            ((rule3Right x y z w).intervention assignment) roots))) :
    Rule3GivenWFactorization model G x y z w assignment where
  selected := selected
  commonCondition := fun roots =>
    Kernel.agreesOn common assignment
      (model.evalUnder
        ((rule3Left x y z w).intervention assignment) roots)
  leftResidual := fun roots =>
    Kernel.agreesOn residual assignment
      (model.evalUnder
        ((rule3Left x y z w).intervention assignment) roots)
  rightResidual := fun roots =>
    Kernel.agreesOn residual assignment
      (model.evalUnder
        ((rule3Right x y z w).intervention assignment) roots)
  yDepends := yDepends
  commonConditionDepends := commonDepends
  leftResidualDepends := leftResidualDepends
  rightResidualDepends := rightResidualDepends
  leftCondition := by
    funext roots
    simp only [productPreimage, Kernel.conditionEvent, Probability.inter]
    rw [show (rule3Left x y z w).condition = w from rfl]
    have split := congrArg
      (fun nodes => Kernel.agreesOn nodes assignment
        (model.evalUnder
          ((rule3Left x y z w).intervention assignment) roots)) covers
    have split' :
        Kernel.agreesOn (NodeSet.union common residual) assignment
            (model.evalUnder
              ((rule3Left x y z w).intervention assignment) roots) =
          Kernel.agreesOn w assignment
            (model.evalUnder
              ((rule3Left x y z w).intervention assignment) roots) := by
      simpa using split
    rw [← split', Kernel.agreesOn_union]
  rightCondition := by
    funext roots
    simp only [productPreimage, Kernel.conditionEvent, Probability.inter]
    rw [show (rule3Right x y z w).condition = w from rfl]
    have split := congrArg
      (fun nodes => Kernel.agreesOn nodes assignment
        (model.evalUnder
          ((rule3Right x y z w).intervention assignment) roots)) covers
    have split' :
        Kernel.agreesOn (NodeSet.union common residual) assignment
            (model.evalUnder
              ((rule3Right x y z w).intervention assignment) roots) =
          Kernel.agreesOn w assignment
            (model.evalUnder
              ((rule3Right x y z w).intervention assignment) roots) := by
      simpa using split
    rw [← split', Kernel.agreesOn_union, ← commonInvariant roots]

/--
Build the rule-3 common/residual factorization from topological local
conditioning factors.

The selected mask is the finite component generated by the `Y` roots and by
roots co-occurring in one local `W` factor.  Component closure therefore puts
every common factor wholly on selected roots and every residual factor wholly
on unselected roots.  The one graph-shaped premise says that the connected
common nodes lie in the locally intervention-invariant block; the preceding
local invariance theorem then identifies their left and right factors
pointwise.
-/
def Rule3GivenWFactorization.of_local_condition_component
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (commonSubsetLocalInvariant : NodeSet.Subset
      (rule3WConditionCommon model G x y z w assignment)
      (rule3WLocalInterventionInvariant G x z w)) :
    Rule3GivenWFactorization model G x y z w assignment := by
  let yInt :=
    (Kernel.mk NodeSet.empty (NodeSet.union x w)
      NodeSet.empty).intervention assignment
  let yRelevant :=
    FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y
  let selected :=
    rule3YConditionLatentComponent model G x y z w assignment
  let common := rule3WConditionCommon model G x y z w assignment
  let residual := rule3WConditionResidual model G x y z w assignment
  let commonEvent := localConditionEvent model (NodeSet.union x z) w
    common assignment
  let leftResidualEvent := localConditionEvent model (NodeSet.union x z) w
    residual assignment
  let rightResidualEvent := localConditionEvent model x w residual assignment
  have commonSubsetW : NodeSet.Subset common w := by
    simpa [common] using
      rule3WConditionCommon_subset_w model G x y z w assignment
  have residualSubsetW : NodeSet.Subset residual w := by
    dsimp [residual]
    exact NodeSet.diff_subset_left w
      (rule3WConditionCommon model G x y z w assignment)
  have covers : NodeSet.union common residual = w := by
    simpa [common, residual] using
      rule3WConditionSplit_union model G x y z w assignment
  have yDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected
      (fun roots => Kernel.agreesOn y assignment
        (model.evalUnder yInt roots)) := by
    refine CanonicalFactorization.DependsOnSelected.subset
      model.latent.count model.latent.Value
      (selected := model.latentRelevantUnder yInt yRelevant)
      (selected' := selected)
      (fun roots => Kernel.agreesOn y assignment
        (model.evalUnder yInt roots)) ?_ ?_
    · intro root relevantRoot
      exact rule3YConditionLatentComponent_of_y_relevant model G x y z w
        assignment root (by simpa [yInt, yRelevant] using relevantRoot)
    · exact agreesOn_evalUnder_dependsOnSelected model yInt yRelevant y
        assignment
        (by
          dsimp [yInt, yRelevant]
          exact FiniteLatentSCM.observedAncestorOf_backwardClosedUnder
            model G (NodeSet.union x w) y assignment)
        (by
          dsimp [yRelevant]
          exact FiniteLatentSCM.ancestralInBar_contains_targets G
            (NodeSet.union x w) y)
  have commonDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected commonEvent := by
    dsimp [commonEvent]
    apply localConditionEvent_dependsOnSelected model G
    intro child childCommon root relevantRoot
    have childInW := commonSubsetW child childCommon
    have combined : rule3WConditionRootRelevant model G x z w assignment
        child root = true := by
      simp [rule3WConditionRootRelevant, childInW, relevantRoot]
    exact rule3WConditionCommon_root_selected model G x y z w assignment
      child root (by simpa [common] using childCommon) combined
  have leftResidualDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected leftResidualEvent := by
    dsimp [leftResidualEvent]
    apply localConditionEvent_dependsOnUnselected model G
    intro child childResidual root relevantRoot
    have childInW := residualSubsetW child childResidual
    have combined : rule3WConditionRootRelevant model G x z w assignment
        child root = true := by
      simp [rule3WConditionRootRelevant, childInW, relevantRoot]
    exact rule3WConditionResidual_root_unselected model G x y z w assignment
      child root (by simpa [residual] using childResidual) combined
  have rightResidualDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value selected rightResidualEvent := by
    dsimp [rightResidualEvent]
    apply localConditionEvent_dependsOnUnselected model G
    intro child childResidual root relevantRoot
    have childInW := residualSubsetW child childResidual
    have combined : rule3WConditionRootRelevant model G x z w assignment
        child root = true := by
      simp [rule3WConditionRootRelevant, childInW, relevantRoot]
    exact rule3WConditionResidual_root_unselected model G x y z w assignment
      child root (by simpa [residual] using childResidual) combined
  have commonInvariant : forall roots,
      commonEvent roots =
        localConditionEvent model x w common assignment roots := by
    intro roots
    dsimp [commonEvent, common]
    exact rule3LocalConditionCommon_eq_of_subset_local_invariant model G
      x y z w assignment commonSubsetLocalInvariant roots
  refine
    { selected := selected
      commonCondition := commonEvent
      leftResidual := leftResidualEvent
      rightResidual := rightResidualEvent
      yDepends := by simpa [yInt] using yDepends
      commonConditionDepends := commonDepends
      leftResidualDepends := leftResidualDepends
      rightResidualDepends := rightResidualDepends
      leftCondition := ?_
      rightCondition := ?_ }
  · funext roots
    simp only [productPreimage, Kernel.conditionEvent, Probability.inter]
    rw [show (rule3Left x y z w).condition = w from rfl]
    have full := agreesOn_evalUnder_eq_localConditionEvent model
      (NodeSet.union x z) w assignment roots
    have split := localConditionEvent_union model (NodeSet.union x z) w
      common residual assignment roots
    have selectedCover := congrArg
      (fun nodes => localConditionEvent model (NodeSet.union x z) w nodes
        assignment roots) covers
    have splitFullRaw : localConditionEvent model (NodeSet.union x z) w w
        assignment roots =
          (localConditionEvent model (NodeSet.union x z) w common assignment
              roots &&
            localConditionEvent model (NodeSet.union x z) w residual
              assignment roots) :=
      selectedCover.symm.trans split
    have splitFull : localConditionEvent model (NodeSet.union x z) w w
        assignment roots = (commonEvent roots && leftResidualEvent roots) := by
      simpa [commonEvent, leftResidualEvent] using splitFullRaw
    have interventionEq :
        (rule3Left x y z w).intervention assignment =
          (Kernel.mk NodeSet.empty (NodeSet.union x z)
            NodeSet.empty).intervention assignment := by
      funext child
      simp [rule3Left, Kernel.intervention]
    rw [interventionEq, full, splitFull]
  · funext roots
    simp only [productPreimage, Kernel.conditionEvent, Probability.inter]
    rw [show (rule3Right x y z w).condition = w from rfl]
    have full := agreesOn_evalUnder_eq_localConditionEvent model x w
      assignment roots
    have split := localConditionEvent_union model x w common residual
      assignment roots
    have selectedCover := congrArg
      (fun nodes => localConditionEvent model x w nodes assignment roots)
      covers
    have splitFullRaw : localConditionEvent model x w w assignment roots =
        (localConditionEvent model x w common assignment roots &&
          localConditionEvent model x w residual assignment roots) :=
      selectedCover.symm.trans split
    have splitFull : localConditionEvent model x w w assignment roots =
        (localConditionEvent model x w common assignment roots &&
          rightResidualEvent roots) := by
      simpa [rightResidualEvent] using splitFullRaw
    have interventionEq :
        (rule3Right x y z w).intervention assignment =
          (Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment := by
      funext child
      simp [rule3Right, Kernel.intervention]
    rw [interventionEq, full, splitFull, ← commonInvariant roots]

/--
Instantiate the rule-3 node split with the part of `W` that is pointwise
invariant under adding `do(Z)` and its intervention-sensitive complement.

The selected latent mask contains every coordinate needed by `Y` under
`do(X ∪ W)` and by the invariant `W` cylinder under `do(X ∪ Z)`.
Consequently all dependency and intervention-invariance fields of
`Rule3GivenWFactorization` are automatic.  The only remaining hypotheses say
that the sensitive `W` cylinder, under each of its two interventions, avoids
that selected mask.

These two avoidance statements are deliberately explicit.  They are valid
in an important rule-3 subcase, but path d-separation alone need not put *all*
intervention-invariant `W` vertices on the `Y` side of the moral separator.
The fully general construction must refine the invariant block by moral side
rather than silently treating these hypotheses as universal consequences.
-/
def Rule3GivenWFactorization.of_intervention_split
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (leftResidualAvoids : forall root,
      model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty (NodeSet.union x z)
            NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z)
            (rule3WInterventionSensitive G x z w)) root = true ->
        rule3YInvariantLatentMask model G x y z w assignment root = false)
    (rightResidualAvoids : forall root,
      model.latentRelevantUnder
          ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
          (FiniteLatentSCM.ancestralInBar G x
            (rule3WInterventionSensitive G x z w)) root = true ->
        rule3YInvariantLatentMask model G x y z w assignment root = false) :
    Rule3GivenWFactorization model G x y z w assignment := by
  let yInt :=
    (Kernel.mk NodeSet.empty (NodeSet.union x w)
      NodeSet.empty).intervention assignment
  let leftInt :=
    (Kernel.mk NodeSet.empty (NodeSet.union x z)
      NodeSet.empty).intervention assignment
  let rightInt :=
    (Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment
  let yRelevant :=
    FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y
  let common := rule3WInterventionInvariant G x z w
  let residual := rule3WInterventionSensitive G x z w
  let commonRelevant :=
    FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) common
  let leftResidualRelevant :=
    FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) residual
  let rightResidualRelevant :=
    FiniteLatentSCM.ancestralInBar G x residual
  let selected := rule3YInvariantLatentMask model G x y z w assignment
  have yDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected
      (fun roots => Kernel.agreesOn y assignment
        (model.evalUnder yInt roots)) := by
    refine CanonicalFactorization.DependsOnSelected.subset
      model.latent.count model.latent.Value
      (selected := model.latentRelevantUnder yInt yRelevant)
      (selected' := selected)
      (fun roots => Kernel.agreesOn y assignment
        (model.evalUnder yInt roots)) ?_ ?_
    · intro root relevantRoot
      simp [selected, rule3YInvariantLatentMask, yInt, yRelevant,
        relevantRoot]
    · exact agreesOn_evalUnder_dependsOnSelected model yInt yRelevant y
        assignment
        (by
          dsimp [yInt, yRelevant]
          exact FiniteLatentSCM.observedAncestorOf_backwardClosedUnder
            model G (NodeSet.union x w) y assignment)
        (by
          dsimp [yRelevant]
          exact FiniteLatentSCM.ancestralInBar_contains_targets G
            (NodeSet.union x w) y)
  have commonDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value selected
      (fun roots => Kernel.agreesOn common assignment
        (model.evalUnder leftInt roots)) := by
    refine CanonicalFactorization.DependsOnSelected.subset
      model.latent.count model.latent.Value
      (selected := model.latentRelevantUnder leftInt commonRelevant)
      (selected' := selected)
      (fun roots => Kernel.agreesOn common assignment
        (model.evalUnder leftInt roots)) ?_ ?_
    · intro root relevantRoot
      simp [selected, rule3YInvariantLatentMask, leftInt, common,
        commonRelevant, relevantRoot]
    · exact agreesOn_evalUnder_dependsOnSelected model leftInt
        commonRelevant common assignment
        (by
          dsimp [leftInt, commonRelevant, common]
          exact FiniteLatentSCM.observedAncestorOf_backwardClosedUnder
            model G (NodeSet.union x z)
              (rule3WInterventionInvariant G x z w) assignment)
        (by
          dsimp [commonRelevant, common]
          exact FiniteLatentSCM.ancestralInBar_contains_targets G
            (NodeSet.union x z)
              (rule3WInterventionInvariant G x z w))
  have leftResidualDepends :
      CanonicalFactorization.DependsOnUnselected
        model.latent.count model.latent.Value selected
        (fun roots => Kernel.agreesOn residual assignment
          (model.evalUnder leftInt roots)) :=
    agreesOn_evalUnder_dependsOnUnselected_of_relevance_avoids model
      selected leftInt leftResidualRelevant residual assignment
      (by
        dsimp [leftInt, leftResidualRelevant, residual]
        exact FiniteLatentSCM.observedAncestorOf_backwardClosedUnder
          model G (NodeSet.union x z)
            (rule3WInterventionSensitive G x z w) assignment)
      (by
        dsimp [leftResidualRelevant, residual]
        exact FiniteLatentSCM.ancestralInBar_contains_targets G
          (NodeSet.union x z)
            (rule3WInterventionSensitive G x z w))
      (by
        intro root relevantRoot
        exact leftResidualAvoids root (by
          simpa [leftInt, leftResidualRelevant, residual] using relevantRoot))
  have rightResidualDepends :
      CanonicalFactorization.DependsOnUnselected
        model.latent.count model.latent.Value selected
        (fun roots => Kernel.agreesOn residual assignment
          (model.evalUnder rightInt roots)) :=
    agreesOn_evalUnder_dependsOnUnselected_of_relevance_avoids model
      selected rightInt rightResidualRelevant residual assignment
      (by
        dsimp [rightInt, rightResidualRelevant, residual]
        exact FiniteLatentSCM.observedAncestorOf_backwardClosedUnder
          model G x (rule3WInterventionSensitive G x z w) assignment)
      (by
        dsimp [rightResidualRelevant, residual]
        exact FiniteLatentSCM.ancestralInBar_contains_targets G x
          (rule3WInterventionSensitive G x z w))
      (by
        intro root relevantRoot
        exact rightResidualAvoids root (by
          simpa [rightInt, rightResidualRelevant, residual]
            using relevantRoot))
  apply Rule3GivenWFactorization.of_node_split model G x y z w assignment
    selected common residual
    (by
      dsimp [common, residual]
      exact rule3WInterventionSplit_union G x z w)
    (by
      intro roots
      dsimp [common]
      exact agreesOn_rule3WInterventionInvariant model G x y z w assignment
        roots)
  · simpa [yInt] using yDepends
  · simpa [leftInt, rule3Left, Kernel.intervention] using commonDepends
  · simpa [leftInt, rule3Left, Kernel.intervention]
      using leftResidualDepends
  · simpa [rightInt, rule3Right, Kernel.intervention]
      using rightResidualDepends

/--
Compile the common/residual `W` decomposition into the rectangular rule-3
cross product.  The proof uses the path condition only to rewrite both
numerators onto the same `Y`-under-`do(X ∪ W)` cylinder; factor independence
then follows from the supplied coordinate dependencies.
-/
def rule3RectangularWitness_of_given_w_factorization
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (factorization : Rule3GivenWFactorization model G x y z w assignment) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment := by
  let yCyl : model.latent.Assignment -> Bool := fun roots =>
    Kernel.agreesOn y assignment
      (model.evalUnder
        ((Kernel.mk NodeSet.empty (NodeSet.union x w)
          NodeSet.empty).intervention assignment) roots)
  let leftCondition :=
    productPreimage model (rule3Left x y z w) assignment
      ((rule3Left x y z w).conditionEvent assignment)
  let rightCondition :=
    productPreimage model (rule3Right x y z w) assignment
      ((rule3Right x y z w).conditionEvent assignment)
  have leftConditionFactor :
      leftCondition = Probability.inter factorization.commonCondition
        factorization.leftResidual := by
    simpa [leftCondition] using factorization.leftCondition
  have rightConditionFactor :
      rightCondition = Probability.inter factorization.commonCondition
        factorization.rightResidual := by
    simpa [rightCondition] using factorization.rightCondition
  have leftNumeratorGivenW :
      productPreimage model (rule3Left x y z w) assignment
          ((rule3Left x y z w).numeratorEvent assignment) =
        Probability.inter leftCondition yCyl := by
    funext roots
    simp only [productPreimage, Kernel.numeratorEvent,
      Kernel.conditionEvent, Probability.inter, leftCondition, yCyl]
    exact agreesOn_rule3Left_numerator_eq_given_w model G x y z w
      assignment disjoint separated roots
  have rightNumeratorGivenW :
      productPreimage model (rule3Right x y z w) assignment
          ((rule3Right x y z w).numeratorEvent assignment) =
        Probability.inter rightCondition yCyl := by
    funext roots
    simp only [productPreimage, Kernel.numeratorEvent,
      Kernel.conditionEvent, Probability.inter, rightCondition, yCyl]
    exact agreesOn_rule3Right_evalUnder_union_eq model x y z w assignment
      roots
  apply ProductRectangularCrossProductWitnessAt.of_shared_factors model
    (rule3Left x y z w) (rule3Right x y z w) assignment
    factorization.selected
    (Probability.inter yCyl factorization.commonCondition)
    factorization.commonCondition factorization.leftResidual
    factorization.rightResidual
  · exact CanonicalFactorization.DependsOnSelected.inter
      model.latent.count model.latent.Value factorization.selected
      yCyl factorization.commonCondition (by
        simpa [yCyl] using factorization.yDepends)
      factorization.commonConditionDepends
  · exact factorization.commonConditionDepends
  · exact factorization.leftResidualDepends
  · exact factorization.rightResidualDepends
  · rw [leftNumeratorGivenW, leftConditionFactor]
    funext roots
    exact SoundnessProduct.bool_and_rot_left (factorization.commonCondition roots)
      (factorization.leftResidual roots) (yCyl roots)
  · exact rightConditionFactor
  · rw [rightNumeratorGivenW, rightConditionFactor]
    funext roots
    exact SoundnessProduct.bool_and_rot_left (factorization.commonCondition roots)
      (factorization.rightResidual roots) (yCyl roots)
  · exact leftConditionFactor

/--
The earlier no-overlap argument is the degenerate common/residual
factorization whose common `W` factor is `true`.  Keeping it as an explicit
constructor both preserves the useful special case and documents precisely
what the stronger hypothesis buys: every left and right `W` cylinder can be
placed wholly on the coordinates complementary to the `Y` mask.
-/
def Rule3GivenWFactorization.of_no_overlap
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (hoverlap : rule3YWLatentOverlap model G x y z w assignment = false) :
    Rule3GivenWFactorization model G x y z w assignment := by
  let yInt :=
    (Kernel.mk NodeSet.empty (NodeSet.union x w)
      NodeSet.empty).intervention assignment
  let yMask :=
    model.latentRelevantUnder yInt
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y)
  let wLeft : model.latent.Assignment -> Bool := fun roots =>
    Kernel.agreesOn w assignment
      (model.evalUnder ((rule3Left x y z w).intervention assignment) roots)
  let wRight : model.latent.Assignment -> Bool := fun roots =>
    Kernel.agreesOn w assignment
      (model.evalUnder ((rule3Right x y z w).intervention assignment) roots)
  have hinterL :
      (rule3Left x y z w).intervention assignment =
        (Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment := by
    funext i
    simp [rule3Left, Kernel.intervention]
  have hinterR :
      (rule3Right x y z w).intervention assignment =
        (Kernel.mk NodeSet.empty x NodeSet.empty).intervention
          assignment := by
    funext i
    simp [rule3Right, Kernel.intervention]
  have yClosed :=
    FiniteLatentSCM.observedAncestorOf_backwardClosedUnder model G
      (NodeSet.union x w) y assignment
  have yContained :=
    FiniteLatentSCM.ancestralInBar_contains_targets G (NodeSet.union x w) y
  have wContainedL :=
    FiniteLatentSCM.ancestralInBar_contains_targets G (NodeSet.union x z) w
  have wContainedR :=
    FiniteLatentSCM.ancestralInBar_contains_targets G x w
  have wClosedL :=
    FiniteLatentSCM.observedAncestorOf_backwardClosedUnder model G
      (NodeSet.union x z) w assignment
  have wClosedR :=
    FiniteLatentSCM.observedAncestorOf_backwardClosedUnder model G x w
      assignment
  have yDepends : CanonicalFactorization.DependsOnSelected
      model.latent.count model.latent.Value yMask
      (fun roots => Kernel.agreesOn y assignment
        (model.evalUnder yInt roots)) :=
    agreesOn_evalUnder_dependsOnSelected model yInt
      (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y) y
      assignment yClosed yContained
  have wLeftDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value yMask wLeft := by
    simpa [wLeft, hinterL] using
      agreesOn_evalUnder_dependsOnUnselected_across model yInt
        ((Kernel.mk NodeSet.empty (NodeSet.union x z)
          NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x z) w) w
        assignment wClosedL wContainedL
        (rule3YWLatentSeparatedAcross_left_of_overlap model G x y z w
          assignment hoverlap)
  have wRightDepends : CanonicalFactorization.DependsOnUnselected
      model.latent.count model.latent.Value yMask wRight := by
    simpa [wRight, hinterR] using
      agreesOn_evalUnder_dependsOnUnselected_across model yInt
        ((Kernel.mk NodeSet.empty x NodeSet.empty).intervention assignment)
        (FiniteLatentSCM.ancestralInBar G (NodeSet.union x w) y)
        (FiniteLatentSCM.ancestralInBar G x w) w assignment wClosedR
        wContainedR
        (rule3YWLatentSeparatedAcross_right_of_overlap model G x y z w
          assignment hoverlap)
  exact
    { selected := yMask
      commonCondition := fun _ => true
      leftResidual := wLeft
      rightResidual := wRight
      yDepends := by simpa [yInt] using yDepends
      commonConditionDepends :=
        CanonicalFactorization.DependsOnSelected.const _ _ _ true
      leftResidualDepends := wLeftDepends
      rightResidualDepends := wRightDepends
      leftCondition := by
        funext roots
        simp [productPreimage, Kernel.conditionEvent, rule3Left, wLeft,
          Probability.inter]
      rightCondition := by
        funext roots
        simp [productPreimage, Kernel.conditionEvent, rule3Right, wRight,
          Probability.inter] }

/-- Given-`W` rule 3: if the `Y` mask under `do(X ∪ W)` shares no latent
with `W` under either kernel intervention, the four events are rectangles
on that mask.  The extra overlap Bool is not a theorem of path
d-separation (`U → Y` and `U → W` remain). -/
def rule3RectangularWitness_of_given_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (hoverlap : rule3YWLatentOverlap model G x y z w assignment = false) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  rule3RectangularWitness_of_given_w_factorization model G x y z w assignment
    disjoint separated
    (Rule3GivenWFactorization.of_no_overlap model G x y z w assignment
      hoverlap)

/-- Empty-outcome rule 3: the `Y` mask is vacant, so given-`W` overlap
is false and the rectangle inhabits. -/
def rule3RectangularWitness_of_empty_y
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (hy : NodeSet.isEmpty y = true) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  rule3RectangularWitness_of_given_w model G x y z w assignment disjoint
    separated
    (rule3YWLatentOverlap_eq_false_of_empty_y model G x y z w assignment
      hy)

/-- When no `Z` vertex ancestors `W` in `G_{\overline{X}}`, and path
d-separation forbids `Z` from ancestoring `Y` in `G_{\overline{X ∪ Z}}`,
the two rule-3 kernels share `Y` and `W` cylinders.  The selected mask is
vacuous: intervening on `Z` is invisible to both families. -/
def rule3RectangularWitness_of_z_avoids_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (hrem : G.nonAncestorsOf (GraphMutilation.bar x) z w = z)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w)) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment := by
  let yLeft : model.latent.Assignment -> Bool := fun roots =>
    Kernel.agreesOn y assignment
      (model.evalUnder ((rule3Left x y z w).intervention assignment) roots)
  let wLeft : model.latent.Assignment -> Bool := fun roots =>
    Kernel.agreesOn w assignment
      (model.evalUnder ((rule3Left x y z w).intervention assignment) roots)
  have yEq : forall roots,
      yLeft roots =
        Kernel.agreesOn y assignment
          (model.evalUnder
            ((rule3Right x y z w).intervention assignment) roots) :=
    fun roots =>
      agreesOn_rule3Y_eq_of_z_avoids_w model G x y z w assignment
        disjoint hrem separated roots
  have wEq : forall roots,
      wLeft roots =
        Kernel.agreesOn w assignment
          (model.evalUnder
            ((rule3Right x y z w).intervention assignment) roots) :=
    fun roots =>
      agreesOn_rule3W_eq_of_z_avoids_w model G x y z w assignment hrem roots
  have hnumL :
      productPreimage model (rule3Left x y z w) assignment
          ((rule3Left x y z w).numeratorEvent assignment) =
        fun roots => yLeft roots && wLeft roots := by
    funext roots
    simp only [productPreimage, Kernel.numeratorEvent, rule3Left]
    simp [yLeft, wLeft, rule3Left]
  have hnumR :
      productPreimage model (rule3Right x y z w) assignment
          ((rule3Right x y z w).numeratorEvent assignment) =
        fun roots => yLeft roots && wLeft roots := by
    funext roots
    simp only [productPreimage, Kernel.numeratorEvent]
    have hout : (rule3Right x y z w).outcome = y := rfl
    have hcondn : (rule3Right x y z w).condition = w := rfl
    rw [hout, hcondn]
    rw [← yEq roots, ← wEq roots]
  have hcondL :
      productPreimage model (rule3Left x y z w) assignment
          ((rule3Left x y z w).conditionEvent assignment) =
        wLeft := by
    funext roots
    simp only [productPreimage, Kernel.conditionEvent, rule3Left]
    simp [wLeft, rule3Left]
  have hcondR :
      productPreimage model (rule3Right x y z w) assignment
          ((rule3Right x y z w).conditionEvent assignment) =
        wLeft := by
    funext roots
    simp only [productPreimage, Kernel.conditionEvent]
    have hcondn : (rule3Right x y z w).condition = w := rfl
    rw [hcondn]
    rw [← wEq roots]
  exact
    { selected := fun _ => false
      leftNumerator :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model (rule3Left x y z w) assignment
            ((rule3Left x y z w).numeratorEvent assignment))
      rightCondition :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model (rule3Right x y z w) assignment
            ((rule3Right x y z w).conditionEvent assignment))
      rightNumerator :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model (rule3Right x y z w) assignment
            ((rule3Right x y z w).numeratorEvent assignment))
      leftCondition :=
        ProductEventRectangle.of_all_unselected model
          (productPreimage model (rule3Left x y z w) assignment
            ((rule3Left x y z w).conditionEvent assignment))
      selectedCross := QProb.equiv_refl _
      unselectedCross := by
        change QProb.Equiv
          (QProb.mul
            ((productRecord model).probVal
              (productPreimage model (rule3Left x y z w)
                assignment
                ((rule3Left x y z w).numeratorEvent assignment)))
            ((productRecord model).probVal
              (productPreimage model (rule3Right x y z w)
                assignment
                ((rule3Right x y z w).conditionEvent assignment))))
          (QProb.mul
            ((productRecord model).probVal
              (productPreimage model (rule3Right x y z w)
                assignment
                ((rule3Right x y z w).numeratorEvent assignment)))
            ((productRecord model).probVal
              (productPreimage model (rule3Left x y z w)
                assignment
                ((rule3Left x y z w).conditionEvent assignment))))
        rw [hnumL, hnumR, hcondL, hcondR]
        exact QProb.equiv_refl _ }

/-- Empty `W` is given-`W` rule 3 with a vacuous overlap: `W` has no
ancestral latents. -/
def rule3RectangularWitness_of_empty_w
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (hw : NodeSet.isEmpty w = true)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w)) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  rule3RectangularWitness_of_given_w model G x y z w assignment disjoint
    separated
    (rule3YWLatentOverlap_eq_false_of_empty_w model G x y z w assignment hw)

/--
Rule 3 from path d-separation and the common/residual factorization of its
genuinely cross-interventional case.  Empty `Z`, empty `Y`, empty `W`, and
`Z(W) = Z` retain their direct constructions; only the remaining branch uses
the supplied factorization.
-/
def rule3RectangularWitness_of_path_factorization
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (factorization : Rule3GivenWFactorization model G x y z w assignment) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment := by
  cases hz : NodeSet.isEmpty z with
  | true =>
      exact rule3RectangularWitness_of_empty_z model x y z w assignment hz
  | false =>
      cases hy : NodeSet.isEmpty y with
      | true =>
          exact rule3RectangularWitness_of_empty_y model G x y z w
            assignment disjoint separated hy
      | false =>
          cases hw : NodeSet.isEmpty w with
          | true =>
              exact rule3RectangularWitness_of_empty_w model G x y z w
                assignment disjoint hw separated
          | false =>
              cases hrem :
                  NodeSet.equal
                    (G.nonAncestorsOf (GraphMutilation.bar x) z w) z with
              | true =>
                  exact rule3RectangularWitness_of_z_avoids_w model G
                    x y z w assignment disjoint
                    ((NodeSet.equal_eq_true_iff _ _).mp hrem)
                    separated
              | false =>
                  exact rule3RectangularWitness_of_given_w_factorization
                    model G x y z w assignment disjoint separated
                    factorization

/--
Rule 3 reduced to the graph statement exposed by the topological local
conditioning component: every `Y`-connected `W` factor is unchanged by
adding `do(Z)`.  Once that subset is known, the local factorization supplies
all selected/unselected coordinate judgements automatically.
-/
def rule3RectangularWitness_of_path_local_condition_component
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (commonSubsetLocalInvariant : NodeSet.Subset
      (rule3WConditionCommon model G x y z w assignment)
      (rule3WLocalInterventionInvariant G x z w)) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  rule3RectangularWitness_of_path_factorization model G x y z w assignment
    disjoint separated
    (Rule3GivenWFactorization.of_local_condition_component model G x y z w
      assignment commonSubsetLocalInvariant)

/-- Rule 3 from path d-separation and projected-graph compatibility, with no
remaining graph premise.

The finite common-component theorem proves that every selected conditioning
factor is locally invariant; the established common/residual factorization
then supplies the rectangular latent-product witness for the two kernels. -/
def rule3RectangularWitness_of_path_projected
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (projected : HasProjectedGraph model G)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w)) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  rule3RectangularWitness_of_path_local_condition_component model G
    x y z w assignment disjoint separated
    (rule3WConditionCommon_subset_local_invariant_of_path model G projected
      x y z w assignment disjoint separated)

/--
Backward-compatible rule-3 assembler for the stronger no-overlap premise.
The premise is first embedded into the general common/residual
factorization; downstream cross-product algebra no longer relies on the
misleading idea that all valid rule-3 queries must satisfy it.
-/
def rule3RectangularWitness_of_path
    (model : FiniteLatentSCM S) (G : ObservedGraph S)
    (x y z w : NodeSet S) (assignment : S.Assignment)
    (disjoint : FourWayDisjoint x y z w)
    (separated : PathSpecification.PathDSeparated G
      { removeIncoming :=
          NodeSet.union x (G.nonAncestorsOf (GraphMutilation.bar x) z w),
        removeOutgoing := NodeSet.empty }
      y z (NodeSet.union x w))
    (hoverlap :
      rule3YWLatentOverlap model G x y z w assignment = false) :
    ProductRectangularCrossProductWitnessAt model
      (rule3Left x y z w) (rule3Right x y z w) assignment :=
  rule3RectangularWitness_of_path_factorization model G x y z w assignment
    disjoint separated
    (Rule3GivenWFactorization.of_no_overlap model G x y z w assignment
      hoverlap)

end Kernel
end Causality
end Thesis
