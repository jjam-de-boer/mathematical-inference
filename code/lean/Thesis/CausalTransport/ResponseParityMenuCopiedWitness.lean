import Thesis.CausalTransport.ResponseParityMenuCopiedReadout

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative.CopiedReadout

open Probability FiniteProbRecord TerminalVariableSpec

variable {count menus : Nat} (defaultMenu : Fin menus)

/-!
# Construct the terminal copy on a fixed projected graph

The new output reuses every latent input of the measured response,
but reads its Boolean setting from the proxy input. Every old
mechanism and the entire independent root law are retained.

The copied graph is determined by the old projected graph and the
measured arm. Since that arm is confounded with the reporter, it
shares at least one source with its copy. All other new bidirected
edges are just the old arm's neighbors. In particular neither
output shares a source with the setting driver.
-/

def copyLatent (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count)) :
    LatentExtension (spec defaultMenu proxy).extendSignature where
  count := base.count
  Value := base.Value
  valueEnumeration := base.valueEnumeration
  value_complete := base.value_complete
  valueDecidableEq := base.valueDecidableEq
  incident := fun root =>
    terminalCases (base.incident root (output main)) (fun child => base.incident root child)

@[simp] theorem copyLatent_old (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (root : Fin base.count) (child : Node count) :
    (copyLatent defaultMenu main proxy base).incident root child.castSucc = base.incident root child := by
  simp only [copyLatent, terminalCases_castSucc]

@[simp] theorem copyLatent_new (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (root : Fin base.count) :
    (copyLatent defaultMenu main proxy base).incident root (Fin.last (signature defaultMenu count).count) =
      base.incident root (output main) := by
  simp only [copyLatent, terminalCases_last]

/-- The target graph keeps all old edges. The terminal copy connects
to the measured response and its bidirected neighbors. -/
def graph (main proxy : Fin count) : ObservedGraph (spec defaultMenu proxy).extendSignature :=
  (copyLatent defaultMenu main proxy (latent defaultMenu count)).observedGraph

private theorem graph_old_of (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (i j : Node count) :
    (copyLatent defaultMenu main proxy base).projectedBidirected i.castSucc j.castSucc =
      base.projectedBidirected i j := by
  simp only [LatentExtension.projectedBidirected, Fin.val_castSucc, copyLatent_old] <;> rfl

theorem graph_old (main proxy : Fin count) (i j : Node count) :
    (graph defaultMenu main proxy).bidirected i.castSucc j.castSucc =
      (MenuNative.graph defaultMenu count).bidirected i j :=
  graph_old_of defaultMenu main proxy _ i j

private theorem beq_false_of_ne {a b : Nat} (different : a ≠ b) : Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (different (Nat.eq_of_beq_eq_true h))

private theorem graph_mixed_of (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (i : Node count) (away : i ≠ output main) :
    (copyLatent defaultMenu main proxy base).projectedBidirected i.castSucc
      (Fin.last (signature defaultMenu count).count) = base.projectedBidirected i (output main) := by
  have beforeLast : Nat.beq i.val (signature defaultMenu count).count = false :=
    beq_false_of_ne (Nat.ne_of_lt i.isLt)
  have different : Nat.beq i.val (output main).val = false :=
    beq_false_of_ne (fun same => away (Fin.ext same))
  let extended := copyLatent defaultMenu main proxy base
  change (!(Nat.beq i.val (signature defaultMenu count).count) &&
      finAny base.count (fun root => extended.incident root i.castSucc &&
        extended.incident root (Fin.last (signature defaultMenu count).count))) = _
  unfold LatentExtension.projectedBidirected
  rw [beforeLast, different, Bool.not_false, Bool.true_and, Bool.true_and]
  apply finAny_congr
  intro root
  rw [copyLatent_old defaultMenu main proxy, copyLatent_new defaultMenu main proxy]

private theorem graph_copied_of (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (live : base.projectedBidirected (output main) (reporter count) = true) :
    (copyLatent defaultMenu main proxy base).projectedBidirected (output main).castSucc
      (Fin.last (signature defaultMenu count).count) = true := by
  have root := (Bool.and_eq_true_iff.mp live).2
  obtain ⟨root, shared⟩ := (finAny_eq_true_iff _).mp root
  have prior : Nat.beq (output main).val (signature defaultMenu count).count = false :=
    beq_false_of_ne (Nat.ne_of_lt (output main).isLt)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp only [Fin.val_castSucc, Fin.val_last, prior, Bool.not_false], ?_⟩
  apply (finAny_eq_true_iff _).mpr
  refine ⟨root, ?_⟩
  rw [copyLatent_old, copyLatent_new]
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp shared).1, (Bool.and_eq_true_iff.mp shared).1⟩

private theorem bidirected_comm {S : ObservedSignature} (L : LatentExtension S) (i j : Fin S.count) :
    L.projectedBidirected i j = L.projectedBidirected j i := by
  unfold LatentExtension.projectedBidirected
  rw [natBeq_comm i.val j.val]
  congr 1
  exact finAny_congr (fun root => Bool.and_comm _ _)

/-- The lifted native graph depends only on the original projection,
even when the original hidden topology and root alphabets vary. -/
theorem copied_projection (main proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (projected : ∀ i j, base.projectedBidirected i j = (MenuNative.graph defaultMenu count).bidirected i j)
    (i j : Fin (spec defaultMenu proxy).extendSignature.count) :
    (copyLatent defaultMenu main proxy base).rootProjection.observedGraph.bidirected i j =
      (graph defaultMenu main proxy).bidirected i j := by
  let old := latent defaultMenu count
  let first := copyLatent defaultMenu main proxy base
  let second := copyLatent defaultMenu main proxy old
  have mixed (k : Node count) : first.projectedBidirected k.castSucc (Fin.last _) =
      second.projectedBidirected k.castSucc (Fin.last _) := by
    by_cases same : k = output main
    · subst k
      have live := output_reporter_connected defaultMenu main
      rw [graph_copied_of defaultMenu main proxy base ((projected _ _).trans live),
        graph_copied_of defaultMenu main proxy old live]
    · rw [graph_mixed_of defaultMenu main proxy base k same, graph_mixed_of defaultMenu main proxy old k same]
      exact projected _ _
  change first.projectedBidirected i j = second.projectedBidirected i j
  refine terminalCases (motive := fun i =>
    first.projectedBidirected i j = second.projectedBidirected i j) ?_ (fun oldI => ?_) i
  · refine terminalCases (motive := fun j => first.projectedBidirected (Fin.last _) j =
      second.projectedBidirected (Fin.last _) j) ?_ ?_ j
    · exact (first.projectedBidirected_irreflexive _).trans (second.projectedBidirected_irreflexive _).symm
    · intro k
      change first.projectedBidirected (Fin.last _) k.castSucc = second.projectedBidirected (Fin.last _) k.castSucc
      rw [bidirected_comm first, bidirected_comm second]
      exact mixed k
  · refine terminalCases (motive := fun j => first.projectedBidirected oldI.castSucc j =
      second.projectedBidirected oldI.castSucc j) (mixed oldI) ?_ j
    · intro oldJ
      exact (graph_old_of defaultMenu main proxy base oldI oldJ).trans
        ((projected oldI oldJ).trans (graph_old defaultMenu main proxy oldI oldJ).symm)

theorem graph_left_separate (main proxy : Fin count) :
    (graph defaultMenu main proxy).bidirected (input main).castSucc (output main).castSucc = false :=
  (graph_old defaultMenu main proxy _ _).trans
    (context_separated defaultMenu (input_inContext main) (output_outsideContext main))

theorem graph_right_separate (main proxy : Fin count) :
    (graph defaultMenu main proxy).bidirected (input main).castSucc (Fin.last (signature defaultMenu count).count) = false := by
  have different : input main ≠ output main := by
    intro same
    have vals := congrArg Fin.val same
    change main.val = count + main.val at vals
    have bound := main.isLt
    omega
  exact (graph_mixed_of defaultMenu main proxy (latent defaultMenu count) _ different).trans
    (context_separated defaultMenu (input_inContext main) (output_outsideContext main))

private def originalReply (main : Fin count) (base : ExactModel (signature defaultMenu count))
    (unit : base.latent.Assignment) (bit : Bool) : Bool :=
  cast (valueOutput main)
    (base.mechanism (output main) (armParents defaultMenu main bit) (fun root _ => unit root))

private def copyMechanism (main proxy : Fin count) (base : ExactModel (signature defaultMenu count)) :
    (child : Fin (spec defaultMenu proxy).extendSignature.count) →
      (spec defaultMenu proxy).extendSignature.ParentValues child →
      (copyLatent defaultMenu main proxy base.latent).Inputs child →
      (spec defaultMenu proxy).extendSignature.Value child :=
  let extension := spec defaultMenu proxy
  terminalCases (motive := fun child =>
      extension.extendSignature.ParentValues child →
        (copyLatent defaultMenu main proxy base.latent).Inputs child →
        extension.extendSignature.Value child)
    (fun parents sources =>
      let setting := cast (valueInput proxy) (extension.learnedParentValues parents (input proxy)
        ((NodeSet.singleton_eq_true_iff (S := signature defaultMenu count) (input proxy) (input proxy)).mpr rfl))
      let reply := base.mechanism (output main) (armParents defaultMenu main setting)
        (fun source edge => sources source ((copyLatent_new defaultMenu main proxy base.latent source).trans edge))
      cast extension.value_newNode.symm (cast (valueOutput main) reply))
    (fun old parents sources =>
      cast (extension.value_oldNode old).symm
        (base.mechanism old (extension.oldParentValues parents)
          (fun source edge => sources source (by simpa only [copyLatent_old] using edge))))

/-- Keep the old independent source law and all old equations. The
new equation uses the measured arm's response table at the proxy
input, with precisely the same incident roots as that arm. -/
def extendRoot (main proxy : Fin count) (base : ExactModel (signature defaultMenu count)) :
    ExactModel (spec defaultMenu proxy).extendSignature where
  latent := copyLatent defaultMenu main proxy base.latent
  factor := base.factor
  prior := base.prior
  product_law := base.product_law
  mechanism := copyMechanism defaultMenu main proxy base

/-- All old equations, including interventions at old nodes, evaluate
as in the original root model. The extra output is terminal. -/
theorem extend_evalNode_old (main proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (action : HardIntervention (spec defaultMenu proxy).extendSignature) (unit : base.latent.Assignment)
    (child : Node count) :
    cast ((spec defaultMenu proxy).value_oldNode child)
      ((extendRoot defaultMenu main proxy base).evalNodeUnder action.value unit child.castSucc) =
    base.evalNodeUnder ((spec defaultMenu proxy).restrictIntervention action).value unit child := by
  rw [FiniteLatentSCM.evalNodeUnder, FiniteLatentSCM.evalNodeUnder]
  unfold FiniteLatentSCM.equationUnder
  cases selected : action.value child.castSucc with
  | some value => simp only [restrictIntervention, selected, Option.map_some]
  | none =>
    simp only [restrictIntervention, selected, Option.map_none, extendRoot, copyMechanism,
      terminalCases_castSucc, cast_symm_cast]
    apply congrArg (fun parents => base.mechanism child parents (fun root _ => unit root))
    funext parent edge
    exact extend_evalNode_old main proxy base action unit parent
termination_by child.val
decreasing_by exact (signature defaultMenu count).directed_earlier edge

private theorem original_reply (main : Fin count) (base : ExactModel (signature defaultMenu count))
    (action : HardIntervention (signature defaultMenu count)) (unit : base.latent.Assignment)
    (unforced : action.value (output main) = none) :
    cast (valueOutput main) (base.evalUnder action.value unit (output main)) =
      originalReply defaultMenu main base unit (cast (valueInput main) (base.evalUnder action.value unit (input main))) := by
  change cast (valueOutput main) (base.evalNodeUnder action.value unit (output main)) = _
  rw [base.evalNodeUnder_unforced _ _ _ unforced]
  unfold originalReply
  apply congrArg (fun parents =>
    cast (valueOutput main) (base.mechanism (output main) parents (fun root _ => unit root)))
  funext parent edge
  have identified := parent_of_output defaultMenu main edge
  subst parent
  exact (cast_symm_cast (valueInput main).symm _).symm

/-- The extra output evaluates the original response at the proxy
input, for any experiment leaving that output unset. -/
theorem copied_reply (main proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (action : HardIntervention (spec defaultMenu proxy).extendSignature) (unit : base.latent.Assignment)
    (unforced : action.value (Fin.last (signature defaultMenu count).count) = none) :
    cast ((spec defaultMenu proxy).value_newNode)
      ((extendRoot defaultMenu main proxy base).evalUnder action.value unit (Fin.last _)) =
      originalReply defaultMenu main base unit (cast (valueInput proxy)
        (cast ((spec defaultMenu proxy).value_oldNode (input proxy))
          ((extendRoot defaultMenu main proxy base).evalUnder action.value unit (input proxy).castSucc))) := by
  change cast ((spec defaultMenu proxy).value_newNode)
    ((extendRoot defaultMenu main proxy base).evalNodeUnder action.value unit (Fin.last _)) = _
  rw [FiniteLatentSCM.evalNodeUnder_unforced _ _ _ _ unforced]
  simp only [extendRoot, copyMechanism, terminalCases_last, cast_symm_cast, learnedParentValues]
  rfl

theorem extend_eval_old (main proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (unit : base.latent.Assignment) :
    (spec defaultMenu proxy).restrictAssignment ((extendRoot defaultMenu main proxy base).eval unit) =
      base.eval unit := by
  funext child
  have old := extend_evalNode_old defaultMenu main proxy base
    (HardIntervention.empty (spec defaultMenu proxy).extendSignature) unit child
  rw [restrict_empty_intervention] at old
  exact old

/-- On synchronized settings the new reply equals the old reply on
each unit, hence the whole observed assignment is the copied one. -/
theorem extend_eval_attach (main proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (unit : base.latent.Assignment)
    (synchronized : cast (valueInput proxy) (base.eval unit (input proxy)) =
      cast (valueInput main) (base.eval unit (input main))) :
    (extendRoot defaultMenu main proxy base).eval unit =
      attach defaultMenu main proxy (base.eval unit) := by
  let extension := spec defaultMenu proxy
  let factual := (extendRoot defaultMenu main proxy base).eval unit
  let old := base.eval unit
  have restriction : extension.restrictAssignment factual = old :=
    extend_eval_old defaultMenu main proxy base unit
  have terminal : cast extension.value_newNode (factual (Fin.last _)) =
      cast (valueOutput main) (old (output main)) := by
    have read := copied_reply defaultMenu main proxy base (HardIntervention.empty _) unit rfl
    change cast extension.value_newNode (factual (Fin.last _)) =
      originalReply defaultMenu main base unit (cast (valueInput proxy) (extension.restrictAssignment factual (input proxy))) at read
    rw [restriction, synchronized] at read
    exact read.trans (original_reply defaultMenu main base (HardIntervention.empty _) unit rfl).symm
  funext child
  refine terminalCases (motive := fun i => factual i = attach defaultMenu main proxy old i) ?_ ?_ child
  · have eq := congrArg (cast extension.value_newNode.symm) terminal
    simpa only [cast_symm_cast, attach, extendAssignment, FiniteProduct.extend_last] using eq
  · intro i
    have eq := congrArg (cast (extension.value_oldNode i).symm) (congrFun restriction i)
    change cast (extension.value_oldNode i).symm (cast (extension.value_oldNode i) (factual i.castSucc)) =
      cast (extension.value_oldNode i).symm (old i) at eq
    simpa only [cast_symm_cast, attach, extendAssignment, FiniteProduct.extend_castSucc] using eq

/-- Lift an arbitrary native fit, retaining its exact root law after
latent-root collapse. Independence is needed only for the existing
root realization, not for any subsequent coupling of responses. -/
def lift (main proxy : Fin count) {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection) :=
  LatentRootNative.model (extendRoot defaultMenu main proxy base.toLatentRootSCM)

theorem lift_projected (main proxy : Fin count)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph defaultMenu count).bidirected i j)
    (i j : Fin (spec defaultMenu proxy).extendSignature.count) :
    (copyLatent defaultMenu main proxy base.toLatentRootSCM.latent).rootProjection.observedGraph.bidirected i j =
      (graph defaultMenu main proxy).bidirected i j :=
  copied_projection defaultMenu main proxy base.toLatentRootSCM.latent
    (fun left right => (base.toLatentRootSCM_projectedGraph left right).trans (projected left right)) i j

/-- Any positive root atom of a fitted endpoint law has the same setting at both inputs. -/
theorem synchronize_at_atom (law : MenuLaw count menus) (main proxy : Fin count)
    (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (fits : ∀ event, (base.observationalValue event).Equiv ((MenuNative.reference defaultMenu law).probVal event))
    (unit : base.toLatentRootSCM.latent.Assignment) (weight : Nat)
    (listed : (unit, weight) ∈ base.toLatentRootSCM.prior.atoms) (positive : 0 < weight) :
    cast (valueInput proxy) (base.toLatentRootSCM.eval unit (input proxy)) =
      cast (valueInput main) (base.toLatentRootSCM.eval unit (input main)) := by
  let root := base.toLatentRootSCM
  let mismatch := fun word : Word count => !(word proxy == word main)
  let event := fun observed : (signature defaultMenu count).Assignment =>
    mismatch (decodeObservation defaultMenu observed).1.2
  have observed : (base.observationalValue event).Equiv (law.settings.probVal mismatch) :=
    QProb.equiv_trans (fits _) (reference_settings defaultMenu law mismatch)
  have compared : (root.prior.probVal (fun noise => event (root.eval noise))).Equiv (law.settings.probVal mismatch) := by
    refine QProb.equiv_trans (QProb.equiv_symm (root.observationalValue_eq event)) ?_
    rw [show root.observationalValue event = base.observationalValue event from base.toLatentRootSCM_observationalValue _]
    exact observed
  have noMismatch : (root.prior.probVal (fun noise => event (root.eval noise))).num = 0 := by
    apply (QProb.equiv_num_zero_iff compared).mpr
    rw [settings]
    rfl
  have agrees : event (root.eval unit) = false := by
    cases checked : event (root.eval unit)
    · rfl
    · have live := (eventMass_pos_iff_exists_atom root.prior.atoms (fun noise => event (root.eval noise))).mpr
        ⟨(unit, weight), listed, positive, checked⟩
      change eventMass root.prior.atoms _ = 0 at noMismatch
      rw [noMismatch] at live
      exact False.elim (Nat.lt_irrefl 0 live)
  apply beq_iff_eq.mp
  change (!(cast (valueInput proxy) (root.eval unit (input proxy)) ==
      cast (valueInput main) (root.eval unit (input main)))) = false at agrees
  cases same : (cast (valueInput proxy) (root.eval unit (input proxy)) ==
      cast (valueInput main) (root.eval unit (input main))) with
  | false => simp only [same, Bool.not_false, Bool.true_eq_false] at agrees
  | true => rfl

/-- Synchronized observational settings allow the added response to
copy the old reply on the support. Thus every base fit has an actual
native fit of the complete copied reference law. -/
theorem lift_fits (law : MenuLaw count menus) (main proxy : Fin count)
    (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (fits : ∀ event, (base.observationalValue event).Equiv ((MenuNative.reference defaultMenu law).probVal event))
    (event : Event (spec defaultMenu proxy).extendSignature.Assignment) :
    ((lift defaultMenu main proxy base).observationalValue event).Equiv
      ((reference defaultMenu law main proxy).probVal event) := by
  let root := base.toLatentRootSCM
  let lifted := extendRoot defaultMenu main proxy root
  let oldEvent := fun observed => event (attach defaultMenu main proxy observed)
  refine QProb.equiv_trans (LatentRootNative.observationalValue lifted event) ?_
  refine QProb.equiv_trans (lifted.observationalValue_eq event) ?_
  refine QProb.equiv_trans (probVal_congr_on_atoms root.prior _ (fun noise => oldEvent (root.eval noise)) ?_) ?_
  · intro unit weight listed positive
    exact congrArg event (extend_eval_attach defaultMenu main proxy root unit
      (synchronize_at_atom defaultMenu law main proxy settings base fits unit weight listed positive))
  · refine QProb.equiv_trans (QProb.equiv_symm (root.observationalValue_eq oldEvent)) ?_
    rw [show root.observationalValue oldEvent = base.observationalValue oldEvent
      from base.toLatentRootSCM_observationalValue _]
    exact QProb.equiv_trans (fits oldEvent)
      (QProb.equiv_symm ((MenuNative.reference defaultMenu law).map_probVal (attach defaultMenu main proxy) event))

private theorem splitAtUnit (main proxy : Fin count) (different : main ≠ proxy)
    (root : ExactModel (signature defaultMenu count)) (unit : root.latent.Assignment) :
    let p := pair defaultMenu main proxy different
    p.readParity true ((extendRoot defaultMenu main proxy root).evalUnder (p.setting false true).value unit) =
      singletonEvent true (Bool.xor (originalReply defaultMenu main root unit false)
        (originalReply defaultMenu main root unit true)) := by
  let extension := spec defaultMenu proxy
  let p := pair defaultMenu main proxy different
  let action := p.setting false true
  let lifted := extendRoot defaultMenu main proxy root
  let result := lifted.evalUnder action.value unit
  let oldAction := extension.restrictIntervention action
  have mainSet : action.value p.leftInput = some (p.leftValue false) :=
    (HardIntervention.set_away_from_target _ _ _ _ p.inputsDistinct).trans
      (HardIntervention.set_at_target _ _ _)
  have proxySet : action.value p.rightInput = some (p.rightValue true) :=
    HardIntervention.set_at_target _ _ _
  have mainFree : action.value p.leftOutput = none :=
    (HardIntervention.set_away_from_target _ _ _ _ p.leftOutputAway.2).trans
      (HardIntervention.set_away_from_target _ _ _ _ p.leftOutputAway.1)
  have proxyFree : action.value p.rightOutput = none :=
    (HardIntervention.set_away_from_target _ _ _ _ p.rightOutputAway.2).trans
      (HardIntervention.set_away_from_target _ _ _ _ p.rightOutputAway.1)
  have oldInput : oldAction.value (input main) = some (cast (valueInput main).symm false) := by
    change Option.map (cast (extension.value_oldNode (input main))) (action.value p.leftInput) = _
    rw [mainSet]
    simp only [Option.map_some, p, pair, TerminalVariableSpec.cast_symm_cast]
  have oldFree : oldAction.value (output main) = none := by
    change Option.map (cast (extension.value_oldNode (output main))) (action.value p.leftOutput) = none
    rw [mainFree]
    rfl
  have mainValue : p.leftRead (result p.leftOutput) = originalReply defaultMenu main root unit false := by
    have keep := extend_evalNode_old defaultMenu main proxy root action unit (output main)
    change cast (valueOutput main)
      (cast (extension.value_oldNode (output main)) (lifted.evalNodeUnder action.value unit (output main).castSucc)) = _
    rw [keep]
    have reply := original_reply defaultMenu main root oldAction unit oldFree
    change cast (valueOutput main) (root.evalNodeUnder oldAction.value unit (output main)) = _ at reply
    rw [reply, root.evalUnder_effectiveness _ _ _ _ oldInput, cast_symm_cast]
  have proxyValue : p.rightRead (result p.rightOutput) = originalReply defaultMenu main root unit true := by
    have reply := copied_reply defaultMenu main proxy root action unit proxyFree
    change cast extension.value_newNode
      ((extendRoot defaultMenu main proxy root).evalUnder action.value unit (Fin.last (signature defaultMenu count).count)) = _
    rw [reply]
    change originalReply defaultMenu main root unit
      (cast (valueInput proxy) (cast (extension.value_oldNode (input proxy)) (result p.rightInput))) = _
    rw [show result p.rightInput = p.rightValue true from lifted.evalUnder_effectiveness _ _ _ _ proxySet]
    simp only [p, pair, cast_symm_cast]
  change p.readParity true result = _
  unfold CopiedInputs.readParity
  rw [mainValue, proxyValue]
  cases Bool.xor (originalReply defaultMenu main root unit false) (originalReply defaultMenu main root unit true) <;> rfl

/-- The hard split intervention on the constructed model preserves the
original model's exact same-unit response contrast. -/
theorem lift_risk (main proxy : Fin count) (different : main ≠ proxy)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection) :
    ((lift defaultMenu main proxy base).interventionalValue
      ((pair defaultMenu main proxy different).setting false true)
      ((pair defaultMenu main proxy different).readParity true)).Equiv
      (base.prior.probVal (fun unit => singletonEvent true (armResponseParity defaultMenu base main unit))) := by
  let p := pair defaultMenu main proxy different
  let root := base.toLatentRootSCM
  let lifted := extendRoot defaultMenu main proxy root
  refine QProb.equiv_trans (LatentRootNative.interventionalValue lifted (p.setting false true) (p.readParity true)) ?_
  refine QProb.equiv_trans (lifted.interventionalValue_eq _ _) ?_
  apply probVal_congr
  intro unit
  change p.readParity true ((extendRoot defaultMenu main proxy root).evalUnder (p.setting false true).value unit) = _
  rw [splitAtUnit defaultMenu main proxy different root unit]
  have reply (bit : Bool) : originalReply defaultMenu main root unit bit =
      cast (valueOutput main) (base.evalObserved (armSetting defaultMenu main bit) unit (output main)) := by
    rw [← congrFun (base.toLatentRootSCM_evalUnder (armSetting defaultMenu main bit) unit) (output main),
      armReply_under]
    rfl
  change singletonEvent true (Bool.xor (originalReply defaultMenu main root unit false)
    (originalReply defaultMenu main root unit true)) = singletonEvent true (Bool.xor
      (cast (valueOutput main) (base.evalObserved (armSetting defaultMenu main false) unit (output main)))
      (cast (valueOutput main) (base.evalObserved (armSetting defaultMenu main true) unit (output main))))
  rw [reply false, reply true]

end Thesis.Causality.ResponseParityMeasurement.MenuNative.CopiedReadout
