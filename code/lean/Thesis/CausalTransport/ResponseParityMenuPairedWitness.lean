import Thesis.CausalTransport.ResponseParityMenuPairedReadout
import Thesis.CausalTransport.ResponseParityMenuCopiedWitness

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative.PairedReadout

open Probability FiniteProbRecord TerminalVariableSpec

variable {count menus : Nat} (defaultMenu : Fin menus)

/-!
# Realize both components of the terminal readout

The new terminal depends on the union of the incident roots of the two
old responses. Each component uses just the roots of its own response.
The projection is therefore fixed by the two original neighborhoods,
and its edges to setting inputs are absent.
-/

def copyLatent (first second proxy : Fin count) (base : LatentExtension (signature defaultMenu count)) :
    LatentExtension (spec defaultMenu proxy).extendSignature where
  count := base.count
  Value := base.Value
  valueEnumeration := base.valueEnumeration
  value_complete := base.value_complete
  valueDecidableEq := base.valueDecidableEq
  incident := fun root =>
    terminalCases (base.incident root (output first) || base.incident root (output second)) (fun child => base.incident root child)

@[simp] theorem copyLatent_old (first second proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (root : Fin base.count) (child : Node count) :
    (copyLatent defaultMenu first second proxy base).incident root child.castSucc = base.incident root child := by
  simp only [copyLatent, terminalCases_castSucc]

@[simp] theorem copyLatent_new (first second proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (root : Fin base.count) :
    (copyLatent defaultMenu first second proxy base).incident root (Fin.last (signature defaultMenu count).count) =
      (base.incident root (output first) || base.incident root (output second)) := by
  simp only [copyLatent, terminalCases_last]

/-- The target graph keeps all old edges. The terminal copy connects
to the measured response and its bidirected neighbors. -/
def graph (first second proxy : Fin count) : ObservedGraph (spec defaultMenu proxy).extendSignature :=
  (copyLatent defaultMenu first second proxy (latent defaultMenu count)).observedGraph

private theorem graph_old_of (first second proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (i j : Node count) :
    (copyLatent defaultMenu first second proxy base).projectedBidirected i.castSucc j.castSucc =
      base.projectedBidirected i j := by
  simp only [LatentExtension.projectedBidirected, Fin.val_castSucc, copyLatent_old] <;> rfl

theorem graph_old (first second proxy : Fin count) (i j : Node count) :
    (graph defaultMenu first second proxy).bidirected i.castSucc j.castSucc =
      (MenuNative.graph defaultMenu count).bidirected i j :=
  graph_old_of defaultMenu first second proxy _ i j

private theorem beq_false_of_ne {a b : Nat} (different : a ≠ b) : Nat.beq a b = false := by
  cases h : Nat.beq a b with
  | false => rfl
  | true => exact False.elim (different (Nat.eq_of_beq_eq_true h))

private def shares (base : LatentExtension (signature defaultMenu count)) (i j : Node count) : Bool :=
  finAny base.count (fun root => base.incident root i && base.incident root j)

private theorem mixed_edge (first second proxy : Fin count)
    (base : LatentExtension (signature defaultMenu count)) (i : Node count) :
    (copyLatent defaultMenu first second proxy base).projectedBidirected i.castSucc (Fin.last _) =
      (shares defaultMenu base i (output first) || shares defaultMenu base i (output second)) := by
  have beforeLast : Nat.beq i.val (signature defaultMenu count).count = false :=
    beq_false_of_ne (Nat.ne_of_lt i.isLt)
  unfold LatentExtension.projectedBidirected
  rw [Fin.val_castSucc, Fin.val_last, beforeLast, Bool.not_false, Bool.true_and]
  have raw : (finAny base.count fun root =>
      (copyLatent defaultMenu first second proxy base).incident root i.castSucc &&
        (copyLatent defaultMenu first second proxy base).incident root (Fin.last _)) =
      (finAny base.count fun root => base.incident root i &&
        (base.incident root (output first) || base.incident root (output second))) := by
    apply finAny_congr
    intro root
    rw [copyLatent_old defaultMenu first second proxy base, copyLatent_new defaultMenu first second proxy base]
  refine raw.trans ?_
  apply Bool.eq_iff_iff.mpr
  simp only [shares, finAny_eq_true_iff, Bool.and_eq_true_iff, Bool.or_eq_true_iff]
  constructor
  · intro ⟨root, incident, member⟩
    exact member.elim (fun left => Or.inl ⟨root, incident, left⟩)
      (fun right => Or.inr ⟨root, incident, right⟩)
  · intro member
    rcases member with ⟨root, incident, left⟩ | ⟨root, incident, right⟩
    · exact ⟨root, incident, Or.inl left⟩
    · exact ⟨root, incident, Or.inr right⟩

private theorem selfShared (roots : LatentExtension (signature defaultMenu count))
    (measured : Fin count)
    (live : roots.projectedBidirected (output measured) (reporter count) = true) :
    shares defaultMenu roots (output measured) (output measured) = true := by
  obtain ⟨root, shared⟩ := (finAny_eq_true_iff _).mp (Bool.and_eq_true_iff.mp live).2
  have incident := (Bool.and_eq_true_iff.mp shared).1
  exact (finAny_eq_true_iff _).mpr ⟨root, Bool.and_eq_true_iff.mpr ⟨incident, incident⟩⟩

private theorem shares_of_projection (base : LatentExtension (signature defaultMenu count))
    (projected : ∀ i j, base.projectedBidirected i j = (MenuNative.graph defaultMenu count).bidirected i j)
    (i : Node count) (measured : Fin count) :
    shares defaultMenu base i (output measured) = shares defaultMenu (latent defaultMenu count) i (output measured) := by
  by_cases same : i = output measured
  · subst i
    have live : base.projectedBidirected (output measured) (reporter count) = true :=
      (projected _ _).trans (output_reporter_connected defaultMenu measured)
    exact (selfShared defaultMenu base measured live).trans
      (selfShared defaultMenu (latent defaultMenu count) measured (output_reporter_connected defaultMenu measured)).symm
  · have apart := beq_false_of_ne (fun eq : i.val = (output measured).val => same (Fin.ext eq))
    have equality := projected i (output measured)
    change base.projectedBidirected i (output measured) =
      (latent defaultMenu count).projectedBidirected i (output measured) at equality
    simpa only [shares, LatentExtension.projectedBidirected, apart, Bool.not_false, Bool.true_and] using equality

private theorem bidirected_comm {S : ObservedSignature} (L : LatentExtension S) (i j : Fin S.count) :
    L.projectedBidirected i j = L.projectedBidirected j i := by
  unfold LatentExtension.projectedBidirected
  rw [natBeq_comm i.val j.val]
  congr 1
  exact finAny_congr (fun root => Bool.and_comm _ _)

/-- The extra bidirected edges are determined by the old projected graph. -/
theorem copied_projection (firstArm secondArm proxy : Fin count) (base : LatentExtension (signature defaultMenu count))
    (projected : ∀ i j, base.projectedBidirected i j = (MenuNative.graph defaultMenu count).bidirected i j)
    (i j : Fin (spec defaultMenu proxy).extendSignature.count) :
    (copyLatent defaultMenu firstArm secondArm proxy base).rootProjection.observedGraph.bidirected i j =
      (graph defaultMenu firstArm secondArm proxy).bidirected i j := by
  let old := latent defaultMenu count
  let first := copyLatent defaultMenu firstArm secondArm proxy base
  let second := copyLatent defaultMenu firstArm secondArm proxy old
  have mixed (k : Node count) : first.projectedBidirected k.castSucc (Fin.last _) =
      second.projectedBidirected k.castSucc (Fin.last _) := by
    dsimp only [first, second]
    rw [mixed_edge, mixed_edge, shares_of_projection defaultMenu base projected,
      shares_of_projection defaultMenu base projected]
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
      exact (graph_old_of defaultMenu firstArm secondArm proxy base oldI oldJ).trans
        ((projected oldI oldJ).trans (graph_old defaultMenu firstArm secondArm proxy oldI oldJ).symm)

theorem graph_left_separate (first second proxy : Fin count) (side : Bool) :
    (graph defaultMenu first second proxy).bidirected (input (arm first second side)).castSucc
      (output (arm first second side)).castSucc = false :=
  (graph_old defaultMenu first second proxy _ _).trans
    (context_separated defaultMenu (input_inContext _) (output_outsideContext _))

theorem graph_right_separate (first second proxy : Fin count) (side : Bool) :
    (graph defaultMenu first second proxy).bidirected (input (arm first second side)).castSucc (Fin.last _) = false := by
  let roots := latent defaultMenu count
  have separate (measured : Fin count) :
      shares defaultMenu roots (input (arm first second side)) (output measured) = false := by
    have noEdge := context_separated defaultMenu (input_inContext (arm first second side))
      (output_outsideContext measured)
    have apart : Nat.beq (input (arm first second side)).val (output measured).val = false := by
      apply beq_false_of_ne
      intro equality
      have bound := (arm first second side).isLt
      change (arm first second side).val = count + measured.val at equality
      omega
    change roots.projectedBidirected (input (arm first second side)) (output measured) = false at noEdge
    simpa only [LatentExtension.projectedBidirected, apart, Bool.not_false, Bool.true_and, shares] using noEdge
  unfold graph
  change (copyLatent defaultMenu first second proxy roots).projectedBidirected _ _ = false
  rw [mixed_edge, separate, separate]
  rfl

private def originalReply (main : Fin count) (base : ExactModel (signature defaultMenu count))
    (unit : base.latent.Assignment) (bit : Bool) : Bool :=
  cast (valueOutput main)
    (base.mechanism (output main) (armParents defaultMenu main bit) (fun root _ => unit root))

private def copyMechanism (first second proxy : Fin count) (base : ExactModel (signature defaultMenu count)) :
    (child : Fin (spec defaultMenu proxy).extendSignature.count) →
      (spec defaultMenu proxy).extendSignature.ParentValues child →
      (copyLatent defaultMenu first second proxy base.latent).Inputs child →
      (spec defaultMenu proxy).extendSignature.Value child :=
  let extension := spec defaultMenu proxy
  terminalCases (motive := fun child =>
      extension.extendSignature.ParentValues child →
        (copyLatent defaultMenu first second proxy base.latent).Inputs child →
        extension.extendSignature.Value child)
    (fun parents sources =>
      let setting := cast (valueInput proxy) (extension.learnedParentValues parents (input proxy)
        ((NodeSet.singleton_eq_true_iff (S := signature defaultMenu count) (input proxy) (input proxy)).mpr rfl))
      let left := base.mechanism (output first) (armParents defaultMenu first setting)
        (fun source edge => sources source (by rw [copyLatent_new, edge, Bool.true_or]))
      let right := base.mechanism (output second) (armParents defaultMenu second setting)
        (fun source edge => sources source (by rw [copyLatent_new, edge, Bool.or_true]))
      cast extension.value_newNode.symm (cast (valueOutput first) left, cast (valueOutput second) right))
    (fun old parents sources =>
      cast (extension.value_oldNode old).symm
        (base.mechanism old (extension.oldParentValues parents)
          (fun source edge => sources source (by simpa only [copyLatent_old] using edge))))

/-- Keep the old independent source law and all old equations. The
new equation reads both measured response tables at the proxy input. -/
def extendRoot (first second proxy : Fin count) (base : ExactModel (signature defaultMenu count)) :
    ExactModel (spec defaultMenu proxy).extendSignature where
  latent := copyLatent defaultMenu first second proxy base.latent
  factor := base.factor
  prior := base.prior
  product_law := base.product_law
  mechanism := copyMechanism defaultMenu first second proxy base

/-- All old equations, including interventions at old nodes, evaluate
as in the original root model. The extra output is terminal. -/
theorem extend_evalNode_old (first second proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (action : HardIntervention (spec defaultMenu proxy).extendSignature) (unit : base.latent.Assignment)
    (child : Node count) :
    cast ((spec defaultMenu proxy).value_oldNode child)
      ((extendRoot defaultMenu first second proxy base).evalNodeUnder action.value unit child.castSucc) =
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
    exact extend_evalNode_old first second proxy base action unit parent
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
theorem copied_reply (first second proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (action : HardIntervention (spec defaultMenu proxy).extendSignature) (unit : base.latent.Assignment)
    (unforced : action.value (Fin.last (signature defaultMenu count).count) = none) :
    cast ((spec defaultMenu proxy).value_newNode)
      ((extendRoot defaultMenu first second proxy base).evalUnder action.value unit (Fin.last _)) =
      let setting := cast (valueInput proxy) (cast ((spec defaultMenu proxy).value_oldNode (input proxy))
        ((extendRoot defaultMenu first second proxy base).evalUnder action.value unit (input proxy).castSucc))
      (originalReply defaultMenu first base unit setting, originalReply defaultMenu second base unit setting) := by
  change cast ((spec defaultMenu proxy).value_newNode)
    ((extendRoot defaultMenu first second proxy base).evalNodeUnder action.value unit (Fin.last _)) = _
  rw [FiniteLatentSCM.evalNodeUnder_unforced _ _ _ _ unforced]
  simp only [extendRoot, copyMechanism, terminalCases_last, cast_symm_cast, learnedParentValues]
  rfl

theorem extend_eval_old (first second proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (unit : base.latent.Assignment) :
    (spec defaultMenu proxy).restrictAssignment ((extendRoot defaultMenu first second proxy base).eval unit) =
      base.eval unit := by
  funext child
  have old := extend_evalNode_old defaultMenu first second proxy base
    (HardIntervention.empty (spec defaultMenu proxy).extendSignature) unit child
  rw [restrict_empty_intervention] at old
  exact old

/-- On synchronized settings the new reply equals the old reply on
each unit, hence the whole observed assignment is the copied one. -/
theorem extend_eval_attach (first second proxy : Fin count) (base : ExactModel (signature defaultMenu count))
    (unit : base.latent.Assignment)
    (syncFirst : cast (valueInput proxy) (base.eval unit (input proxy)) =
      cast (valueInput first) (base.eval unit (input first)))
    (syncSecond : cast (valueInput proxy) (base.eval unit (input proxy)) =
      cast (valueInput second) (base.eval unit (input second))) :
    (extendRoot defaultMenu first second proxy base).eval unit =
      attach defaultMenu first second proxy (base.eval unit) := by
  let extension := spec defaultMenu proxy
  let factual := (extendRoot defaultMenu first second proxy base).eval unit
  let old := base.eval unit
  have restriction : extension.restrictAssignment factual = old :=
    extend_eval_old defaultMenu first second proxy base unit
  have terminal : cast extension.value_newNode (factual (Fin.last _)) =
      (cast (valueOutput first) (old (output first)), cast (valueOutput second) (old (output second))) := by
    have read := copied_reply defaultMenu first second proxy base (HardIntervention.empty _) unit rfl
    change cast extension.value_newNode (factual (Fin.last _)) =
      (originalReply defaultMenu first base unit (cast (valueInput proxy) (extension.restrictAssignment factual (input proxy))),
        originalReply defaultMenu second base unit (cast (valueInput proxy) (extension.restrictAssignment factual (input proxy)))) at read
    rw [restriction] at read
    refine read.trans (Prod.ext ?_ ?_)
    · change originalReply defaultMenu first base unit (cast (valueInput proxy) (old (input proxy))) = _
      rw [syncFirst]
      exact (original_reply defaultMenu first base (HardIntervention.empty _) unit rfl).symm
    · change originalReply defaultMenu second base unit (cast (valueInput proxy) (old (input proxy))) = _
      rw [syncSecond]
      exact (original_reply defaultMenu second base (HardIntervention.empty _) unit rfl).symm
  funext child
  refine terminalCases (motive := fun i => factual i = attach defaultMenu first second proxy old i) ?_ ?_ child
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
def lift (first second proxy : Fin count) {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection) :=
  LatentRootNative.model (extendRoot defaultMenu first second proxy base.toLatentRootSCM)

theorem lift_projected (first second proxy : Fin count)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph defaultMenu count).bidirected i j)
    (i j : Fin (spec defaultMenu proxy).extendSignature.count) :
    (copyLatent defaultMenu first second proxy base.toLatentRootSCM.latent).rootProjection.observedGraph.bidirected i j =
      (graph defaultMenu first second proxy).bidirected i j :=
  copied_projection defaultMenu first second proxy base.toLatentRootSCM.latent
    (fun left right => (base.toLatentRootSCM_projectedGraph left right).trans (projected left right)) i j

/-- Synchronized observational settings allow the added response to
copy the old reply on the support. Thus every base fit has an actual
native fit of the complete copied reference law. -/
theorem lift_fits (law : MenuLaw count menus) (first second proxy : Fin count)
    (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (fits : ∀ event, (base.observationalValue event).Equiv ((MenuNative.reference defaultMenu law).probVal event))
    (event : Event (spec defaultMenu proxy).extendSignature.Assignment) :
    ((lift defaultMenu first second proxy base).observationalValue event).Equiv
      ((reference defaultMenu law first second proxy).probVal event) := by
  let root := base.toLatentRootSCM
  let lifted := extendRoot defaultMenu first second proxy root
  let oldEvent := fun observed => event (attach defaultMenu first second proxy observed)
  refine QProb.equiv_trans (LatentRootNative.observationalValue lifted event) ?_
  refine QProb.equiv_trans (lifted.observationalValue_eq event) ?_
  refine QProb.equiv_trans (probVal_congr_on_atoms root.prior _ (fun noise => oldEvent (root.eval noise)) ?_) ?_
  · intro unit weight listed positive
    exact congrArg event (extend_eval_attach defaultMenu first second proxy root unit
      (CopiedReadout.synchronize_at_atom defaultMenu law first proxy settings base fits unit weight listed positive)
      (CopiedReadout.synchronize_at_atom defaultMenu law second proxy settings base fits unit weight listed positive))
  · refine QProb.equiv_trans (QProb.equiv_symm (root.observationalValue_eq oldEvent)) ?_
    rw [show root.observationalValue oldEvent = base.observationalValue oldEvent
      from base.toLatentRootSCM_observationalValue _]
    exact QProb.equiv_trans (fits oldEvent)
      (QProb.equiv_symm ((MenuNative.reference defaultMenu law).map_probVal (attach defaultMenu first second proxy) event))

/-- Paired lifting and restriction preserve both responses at the
same noise draw. In particular every recovered old parity factor has
its original complete law. -/
theorem restrict_lift_parity (first second proxy : Fin count)
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (base : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (oldProjected : ∀ i j, (restricted defaultMenu proxy (lift defaultMenu first second proxy base)).latent.rootProjection.observedGraph.bidirected i j =
      (MenuNative.graph defaultMenu count).bidirected i j)
    (i : Fin count) (event : Event Bool) :
    let old := restricted defaultMenu proxy (lift defaultMenu first second proxy base)
    ((nativeResponseParities defaultMenu (LatentRootNative.model old) oldProjected i).probVal event).Equiv
      (base.prior.probVal (fun unit => event (armResponseParity defaultMenu base i unit))) := by
  let extension := spec defaultMenu proxy
  let full := extendRoot defaultMenu first second proxy base.toLatentRootSCM
  let model := LatentRootNative.model full
  let old := restricted defaultMenu proxy model
  let original := fun unit => event (MenuNative.armResponseParity defaultMenu base i unit)
  let reply (root : ExactModel (MenuNative.signature defaultMenu count)) (unit : root.latent.Assignment)
      (bit : Bool) := cast (MenuNative.valueOutput i)
      (root.evalUnder (MenuNative.armSetting defaultMenu i bit).value unit (MenuNative.output i))
  refine QProb.equiv_trans (MenuNative.nativeResponseParities_probVal defaultMenu
    (LatentRootNative.model old) oldProjected i event) ?_
  refine QProb.equiv_trans ((LatentRootNative.model old).prior.probVal_congr _
    (fun unit => event (Bool.xor (reply old (LatentRootNative.decodeNoise old unit) false)
      (reply old (LatentRootNative.decodeNoise old unit) true))) (fun unit => ?_)) ?_
  · dsimp only [MenuNative.armResponseParity, reply]
    rw [LatentRootNative.evalObserved old (armSetting defaultMenu i false) unit,
      LatentRootNative.evalObserved old (armSetting defaultMenu i true) unit]
  · refine QProb.equiv_trans (LatentRootNative.prior_probVal old
      (fun unit => event (Bool.xor (reply old unit false) (reply old unit true)))) ?_
    have response (unit : model.NoiseAssignment) (bit : Bool) :
        reply old unit bit = cast (MenuNative.valueOutput i)
          (base.evalObserved (MenuNative.armSetting defaultMenu i bit) (LatentRootNative.decodeNoise full unit)
            (MenuNative.output i)) := by
      let action := MenuNative.armSetting defaultMenu i bit
      let lifted := extension.liftIntervention action
      have restrictLift : extension.restrictIntervention lifted = action :=
        HardIntervention.extensional (extension.restrict_liftIntervention action)
      have restriction := extension.restrictModel_evalUnder_restrict model.toLatentRootSCM lifted unit
      rw [restrictLift, model.toLatentRootSCM_evalUnder] at restriction
      change extension.restrictAssignment ((LatentRootNative.model full).evalObserved lifted unit) = _ at restriction
      rw [LatentRootNative.evalObserved full lifted unit] at restriction
      change extension.restrictAssignment (full.evalUnder lifted.value (LatentRootNative.decodeNoise full unit)) =
        old.evalUnder action.value unit at restriction
      unfold reply
      change cast (MenuNative.valueOutput i) (old.evalUnder action.value unit (MenuNative.output i)) = _
      rw [← restriction]
      apply congrArg (cast (MenuNative.valueOutput i))
      have oldEval := MenuNative.PairedReadout.extend_evalNode_old defaultMenu first second proxy
        base.toLatentRootSCM lifted (LatentRootNative.decodeNoise full unit) (MenuNative.output i)
      change _ = base.toLatentRootSCM.evalNodeUnder (extension.restrictIntervention lifted).value
        (LatentRootNative.decodeNoise full unit) (output i) at oldEval
      rw [restrictLift] at oldEval
      exact oldEval.trans (congrFun (base.toLatentRootSCM_evalUnder action
        (LatentRootNative.decodeNoise full unit)) (MenuNative.output i))
    change (model.prior.probVal _).Equiv _
    refine QProb.equiv_trans (model.prior.probVal_congr _ (fun unit =>
      original (LatentRootNative.decodeNoise full unit)) (fun unit => ?_)) ?_
    · dsimp only [original, MenuNative.armResponseParity]
      rw [response unit false, response unit true]
    · exact LatentRootNative.prior_probVal full original

end Thesis.Causality.ResponseParityMeasurement.MenuNative.PairedReadout
