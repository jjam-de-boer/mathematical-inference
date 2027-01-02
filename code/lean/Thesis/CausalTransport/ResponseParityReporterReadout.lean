import Thesis.CausalTransport.ResponseParityMenuAssembly
import Thesis.Probability.FiniteLinearResponse
import Thesis.CausalTransport.ResponseParityMenuPairedWitness
import Thesis.CausalTransport.ResponseParityMenuConverse
import Thesis.CausalTransport.LatentRootNativeEvaluation

/-!
# Joint masses of selected copied reports

The copied-response theorem is applied on each root assignment while
retaining the reporter and selector event. This preserves their
dependence with the old parity and yields the selected row's full
joint mass. Factoring separate parity and report marginals would lose
the information used by the conditional query.
-/

namespace Thesis.Causality.ResponseParityMeasurement.SelectedReporter

open Probability FiniteProbRecord
open MenuNative

variable {count menus : Nat} (defaultMenu : Fin menus)

def selectorRead (root : ExactModel (signature defaultMenu count)) (unit : root.latent.Assignment) : Fin menus :=
  cast (valueSelector count) (root.eval unit (selector count))

def rowState (root : ExactModel (signature defaultMenu count)) (menu : Fin menus)
    (unit : root.latent.Assignment) : Word count × Route count :=
  let reply := fun i bit => cast (valueOutput i)
    (root.mechanism (output i) (armParents defaultMenu i bit) (fun source _ => unit source))
  (fun i => Bool.xor (reply i false) (reply i true),
   (cast (valueReporter count) (root.mechanism (reporter count)
      (fun _parent edge => (parent_of_reporter defaultMenu edge).symm ▸
        cast (valueSelector count).symm menu)
      (fun source _ => unit source))).route)

private theorem selectorReference (law : MenuLaw count menus) (event : Event (Fin menus)) :
    ((reference defaultMenu law).probVal
      (fun observed => event (cast (valueSelector count) (observed (selector count))))).Equiv
        (law.selector.probVal event) := by
  refine QProb.equiv_trans (law.reference.map_probVal (encodeObservation defaultMenu) _) ?_
  refine QProb.equiv_trans (law.reference.probVal_congr _ (fun view => event view.1.1) (fun view => ?_)) ?_
  · change event (decodeObservation defaultMenu (encodeObservation defaultMenu view)).1.1 = event view.1.1
    rw [decode_encode]
  · let extra := law.reportTable.product (fairSigns count)
    refine QProb.equiv_trans ((law.context.product extra).map_probVal law.referenceRead _) ?_
    change ((law.context.product extra).probVal (fun unit => event unit.1.1)).Equiv _
    have throughContext := law.context.product_probVal extra (fun ctx => event ctx.1) topEvent
    have throughSelector := law.selector.product_probVal law.settings event topEvent
    simp only [topEvent, Bool.and_true] at throughContext throughSelector
    refine QProb.equiv_trans throughContext ?_
    refine QProb.equiv_trans
      (QProb.mul_congr (QProb.equiv_refl _) extra.normalization) ?_
    refine QProb.equiv_trans (QProb.mul_one _) ?_
    exact QProb.equiv_trans throughSelector
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) law.settings.normalization) (QProb.mul_one _))

theorem selectedRowMass {law : MenuLaw count menus}
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (admissible : law.Admissible)
    (fit : ∀ event, (native.observationalValue event).Equiv ((reference defaultMenu law).probVal event))
    (menu : Fin menus) (event : Event (Word count × Route count)) :
    let root := native.toLatentRootSCM
    (root.prior.probVal (fun unit => singletonEvent menu (selectorRead defaultMenu root unit) &&
      event (rowState defaultMenu root menu unit))).Equiv
      ((law.selector.probVal (singletonEvent menu)).mul
        (((nativeAllocation defaultMenu native projected admissible fit).routing menu).probVal event)) := by
  let root := native.toLatentRootSCM
  let readMenu := selectorRead defaultMenu root
  let readRow := rowState defaultMenu root menu
  let uses := fun source => root.latent.incident source (selector count)
  have noShare (source : Fin root.latent.count) {child : Node count}
      (outside : ¬ InContext child) (present : root.latent.incident source child = true) :
      uses source = false := by
    cases hit : uses source
    · rfl
    · have agrees (a b : Node count) :
          root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b :=
        (native.toLatentRootSCM_projectedGraph a b).trans (projected a b)
      have shares := root.rootChildMask_isClique (graph defaultMenu count) agrees source
        (selector count) child hit present (fun same => outside (same ▸ selector_inContext))
      rw [context_separated defaultMenu selector_inContext outside] at shares
      cases shares
  have menuLocal (first second : root.latent.Assignment) :
      readMenu (FiniteProduct.splice uses first second) = readMenu first := by
    unfold readMenu selectorRead
    apply congrArg (cast (valueSelector count))
    apply root.evalNodeUnder_unforced_congr_incident _ _ _ _ rfl
    · intro parent edge
      rw [selector_root defaultMenu parent] at edge
      cases edge
    · intro source present
      simp only [FiniteProduct.splice, uses, present, if_true]
  have rowLocal (first second : root.latent.Assignment) :
      readRow (FiniteProduct.splice uses first second) = readRow second := by
    apply Prod.ext
    · funext i
      have sameReply (bit : Bool) :
          root.mechanism (output i) (armParents defaultMenu i bit)
            (fun source _ => FiniteProduct.splice uses first second source) =
          root.mechanism (output i) (armParents defaultMenu i bit) (fun source _ => second source) := by
        congr 1
        funext source present
        simp only [FiniteProduct.splice, noShare source (output_outsideContext i) present, if_false, Bool.false_eq_true]
      simp only [readRow, rowState, sameReply]
    · unfold readRow rowState
      dsimp only
      apply congrArg (fun raw => (cast (valueReporter count) raw).route)
      congr 1
      funext source present
      simp only [FiniteProduct.splice, noShare source reporter_outsideContext present, if_false, Bool.false_eq_true]
  have factor := FiniteProduct.readouts_product_probVal root.prior root.factor root.product_law
    root.latent.valueEnumeration root.latent.value_complete root.latent.valueDecidableEq
    uses readMenu readRow menuLocal rowLocal
      (fun pair => singletonEvent menu pair.1 && event pair.2)
  have menuMass : ((root.prior.map readMenu).probVal (singletonEvent menu)).Equiv
      (law.selector.probVal (singletonEvent menu)) := by
    let visible : Event (signature defaultMenu count).Assignment :=
      fun observed => singletonEvent menu (cast (valueSelector count) (observed (selector count)))
    refine QProb.equiv_trans (root.prior.map_probVal readMenu _) ?_
    refine QProb.equiv_trans (QProb.equiv_symm (root.observationalValue_eq visible)) ?_
    rw [show root.observationalValue visible = native.observationalValue visible
      from native.toLatentRootSCM_observationalValue visible]
    exact QProb.equiv_trans (fit visible) (selectorReference defaultMenu law (singletonEvent menu))
  have rowMass :
      ((root.prior.map readRow).probVal event).Equiv
        (((nativeAllocation defaultMenu native projected admissible fit).routing menu).probVal event) := by
    apply QProb.equiv_refl
  refine QProb.equiv_trans factor ?_
  refine QProb.equiv_trans ((root.prior.map readMenu).product_probVal
    (root.prior.map readRow) (singletonEvent menu) event) ?_
  exact QProb.mul_congr menuMass rowMass


end Thesis.Causality.ResponseParityMeasurement.SelectedReporter

namespace Thesis.Causality.ResponseParityMeasurement.SelectedReporter

open Probability FiniteProbRecord
open MenuNative

variable {count menus : Nat} (defaultMenu : Fin menus)

private def reportAction (menu : Fin menus) : HardIntervention (signature defaultMenu count) :=
  (HardIntervention.empty _).set (selector count) (cast (valueSelector count).symm menu)

private theorem rowReport (root : ExactModel (signature defaultMenu count)) (menu : Fin menus)
    (unit : root.latent.Assignment) :
    (cast (valueReporter count) (root.evalUnder (reportAction (count := count) defaultMenu menu).value
      unit (reporter count))).route = (rowState defaultMenu root menu unit).2 := by
  have apart : reporter count ≠ selector count := by
    intro same
    have vals := congrArg Fin.val same
    change count + count + 1 = count + count at vals
    omega
  have free : (reportAction (count := count) defaultMenu menu).value (reporter count) = none :=
    HardIntervention.set_away_from_target _ _ _ _ apart
  apply congrArg (fun raw => (cast (valueReporter count) raw).route)
  change root.evalNodeUnder (reportAction defaultMenu menu).value unit (reporter count) =
    root.mechanism (reporter count)
      (fun _parent edge => (parent_of_reporter defaultMenu edge).symm ▸
        cast (valueSelector count).symm menu)
      (fun source _ => unit source)
  rw [root.evalNodeUnder_unforced _ _ _ free]
  congr 1
  funext parent edge
  have identified := parent_of_reporter defaultMenu edge
  subst parent
  exact root.evalUnder_effectiveness _ _ _ _ (HardIntervention.set_at_target _ _ _)

private theorem realizedRow
    (base : ExactModel (signature defaultMenu count)) (menu : Fin menus)
    (noise : (LatentRootNative.model base).NoiseAssignment) :
    rowState defaultMenu (LatentRootNative.model base).toLatentRootSCM menu noise =
      rowState defaultMenu base menu (LatentRootNative.decodeNoise base noise) := by
  have eval (action : HardIntervention (signature defaultMenu count)) :=
    ((LatentRootNative.model base).toLatentRootSCM_evalUnder action noise).trans
      (LatentRootNative.evalObserved base action noise)
  apply Prod.ext
  · funext i
    unfold rowState
    dsimp only
    rw [← armReply_under defaultMenu, ← armReply_under defaultMenu,
      ← armReply_under defaultMenu, ← armReply_under defaultMenu]
    rw [eval, eval]
  · rw [← rowReport, ← rowReport, eval]

theorem realizedSelectedRowMass {law : MenuLaw count menus}
    (base : ExactModel (signature defaultMenu count))
    (projected : ∀ a b, base.latent.rootProjection.observedGraph.bidirected a b =
      (graph defaultMenu count).bidirected a b)
    (admissible : law.Admissible)
    (fit : ∀ event, ((LatentRootNative.model base).observationalValue event).Equiv
      ((reference defaultMenu law).probVal event))
    (menu : Fin menus) (event : Event (Word count × Route count)) :
    (base.prior.probVal (fun unit => singletonEvent menu (selectorRead defaultMenu base unit) &&
      event (rowState defaultMenu base menu unit))).Equiv
      ((law.selector.probVal (singletonEvent menu)).mul
        (((nativeAllocation defaultMenu (LatentRootNative.model base) projected admissible fit).routing menu).probVal event)) := by
  let native := LatentRootNative.model base
  let root := native.toLatentRootSCM
  let decode := LatentRootNative.decodeNoise base
  have menuRead (noise : native.NoiseAssignment) :
      selectorRead defaultMenu root noise = selectorRead defaultMenu base (decode noise) := by
    unfold selectorRead
    apply congrArg (cast (valueSelector count))
    exact congrFun ((native.toLatentRootSCM_evalUnder (HardIntervention.empty _) noise).trans
      (LatentRootNative.evalObserved base (HardIntervention.empty _) noise)) _
  refine QProb.equiv_trans
    (QProb.equiv_symm (LatentRootNative.prior_probVal base
      (fun unit => singletonEvent menu (selectorRead defaultMenu base unit) &&
        event (rowState defaultMenu base menu unit)))) ?_
  refine QProb.equiv_trans (native.prior.probVal_congr _
    (fun noise => singletonEvent menu (selectorRead defaultMenu root noise) &&
      event (rowState defaultMenu root menu noise)) (fun noise => ?_)) ?_
  · change (singletonEvent menu (selectorRead defaultMenu base (decode noise)) &&
        event (rowState defaultMenu base menu (decode noise))) =
      (singletonEvent menu (selectorRead defaultMenu root noise) && event (rowState defaultMenu root menu noise))
    rw [menuRead noise, realizedRow defaultMenu base menu noise]
  · exact selectedRowMass defaultMenu native projected admissible fit menu event


end Thesis.Causality.ResponseParityMeasurement.SelectedReporter

namespace Thesis.Causality.ResponseParityMeasurement.SplitReporterReadout

open Probability FiniteProbRecord

variable {S : ObservedSignature} (pair : CopiedInputs S)

private theorem copyRight (left right : Bool) :
    ((pair.setting left right).value pair.rightInput) = some (pair.rightValue right) :=
  HardIntervention.set_at_target _ _ _

private theorem copyLeft (left right : Bool) :
    ((pair.setting left right).value pair.leftInput) = some (pair.leftValue left) :=
  (HardIntervention.set_away_from_target _ _ _ _ pair.inputsDistinct).trans
    (HardIntervention.set_at_target _ _ _)

private theorem copyAway (left right : Bool) {output : Fin S.count}
    (away : output ≠ pair.leftInput ∧ output ≠ pair.rightInput) :
    (pair.setting left right).value output = none :=
  (HardIntervention.set_away_from_target _ _ _ _ away.2).trans
    (HardIntervention.set_away_from_target _ _ _ _ away.1)

theorem jointParity (model : FiniteLatentSCM S) (action : HardIntervention S)
    (leftForced : action.value pair.leftInput = some (pair.leftValue false))
    (rightForced : action.value pair.rightInput = some (pair.rightValue true))
    (leftFree : action.value pair.leftOutput = none)
    (rightFree : action.value pair.rightOutput = none)
    (equalRow : (model.interventionalValue (pair.setting true true).value (pair.readParity true)).num = 0)
    (read : Event S.Assignment) (demand : Bool) :
    (model.interventionalValue action.value (fun observed => read observed && pair.readParity demand observed)).Equiv
      (model.prior.probVal (fun unit =>
        read (model.evalUnder action.value unit) && passes demand (pair.leftResponse model unit))) := by
  let synced := pair.setting true true
  let bad : Event model.latent.Assignment :=
    fun unit => pair.readParity true (model.evalUnder synced.value unit)
  have noBad : (model.prior.probVal bad).num = 0 :=
    (QProb.equiv_num_zero_iff (model.interventionalValue_eq synced.value (pair.readParity true))).mp equalRow
  refine QProb.equiv_trans (model.interventionalValue_eq _ _) ?_
  apply probVal_congr_on_atoms
  intro unit weight listed positive
  have observedAgree : bad unit = false := by
    cases selected : bad unit
    · rfl
    · have live := (eventMass_pos_iff_exists_atom model.prior.atoms bad).mpr
        ⟨(unit, weight), listed, positive, selected⟩
      change eventMass model.prior.atoms bad = 0 at noBad
      rw [noBad] at live
      exact False.elim (Nat.lt_irrefl 0 live)
  have agree (a b : Bool) (seen : (Bool.xor a b == true) = false) : a = b := by
    cases a <;> cases b <;> simp_all
  have equalCopy :
      pair.leftResponse model unit true =
        pair.rightRead (model.evalUnder synced.value unit pair.rightOutput) :=
    agree _ _ observedAgree
  have readLeft : model.evalUnder action.value unit pair.leftOutput =
      model.evalUnder (pair.setting false false).value unit pair.leftOutput := by
    apply model.evalUnder_eq_of_same_forced_parents _ _ unit _ leftFree
      (copyAway pair false false pair.leftOutputAway)
    · intro parent edge
      rw [pair.leftParent _ edge, leftForced]
      rfl
    · intro parent edge
      rw [pair.leftParent _ edge, leftForced, copyLeft pair false false]
  have readRight : model.evalUnder action.value unit pair.rightOutput =
      model.evalUnder synced.value unit pair.rightOutput := by
    apply model.evalUnder_eq_of_same_forced_parents _ _ unit _ rightFree
      (copyAway pair true true pair.rightOutputAway)
    · intro parent edge
      rw [pair.rightParent _ edge, rightForced]
      rfl
    · intro parent edge
      rw [pair.rightParent _ edge, rightForced, copyRight pair true true]
  unfold CopiedInputs.readParity passes
  rw [readLeft, readRight, ← equalCopy]
  rfl


theorem stableOfParents {T : ObservedSignature} (model : FiniteLatentSCM T)
    (action : HardIntervention T) (unit : model.latent.Assignment) (node : Fin T.count)
    (unforced : action.value node = none)
    (same : ∀ parent, T.directed parent node = true →
      model.evalUnder action.value unit parent =
        model.evalUnder (FiniteLatentSCM.noIntervention T) unit parent) :
    model.evalUnder action.value unit node = model.evalUnder (FiniteLatentSCM.noIntervention T) unit node := by
  change model.evalNodeUnder action.value unit node =
    model.evalNodeUnder (FiniteLatentSCM.noIntervention T) unit node
  rw [model.evalNodeUnder_unforced _ _ _ unforced,
    model.evalNodeUnder_unforced _ _ _ rfl]
  apply congrArg (fun parents => model.mechanism node parents (fun source _ => unit source))
  funext parent edge
  exact same parent edge

theorem reporterStable {count menus : Nat} (defaultMenu : Fin menus)
    (model : FiniteLatentSCM (MenuNative.signature defaultMenu count))
    (action : HardIntervention (MenuNative.signature defaultMenu count))
    (unit : model.latent.Assignment)
    (selectorFree : action.value (MenuNative.selector count) = none)
    (reporterFree : action.value (MenuNative.reporter count) = none) :
    model.evalUnder action.value unit (MenuNative.reporter count) =
      model.evalUnder (FiniteLatentSCM.noIntervention _) unit (MenuNative.reporter count) := by
  apply stableOfParents model action unit _ reporterFree
  intro parent edge
  rw [MenuNative.parent_of_reporter defaultMenu edge]
  apply stableOfParents model action unit _ selectorFree
  intro ancestor forbidden
  rw [MenuNative.selector_root defaultMenu ancestor] at forbidden
  cases forbidden


end Thesis.Causality.ResponseParityMeasurement.SplitReporterReadout

namespace Thesis.Causality.ResponseParityMeasurement.PairedReporterReadout

open Probability FiniteProbRecord
open MenuNative
open MenuNative.PairedReadout (spec pair driver fitted_driver_tests restricted restricted_projected
  restricted_fits leftResponse_restricted graph_old graph_left_separate graph_right_separate arm)
open SelectedReporter (selectorRead rowState realizedSelectedRowMass)
open SplitReporterReadout (jointParity stableOfParents)

variable {count menus : Nat} (defaultMenu : Fin menus)

private theorem copyRowsZero {law : MenuLaw count menus} (first second proxy : Fin count)
    (side : Bool) (different : arm first second side ≠ proxy) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv
      ((PairedReadout.reference defaultMenu law first second proxy).probVal event))
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (PairedReadout.graph defaultMenu first second proxy).bidirected i j)
    (bit : Bool) :
    let readout := pair defaultMenu first second proxy side different
    (model.toLatentRootSCM.interventionalValue (readout.setting bit bit).value
      (readout.readParity true)).num = 0 := by
  let readout := pair defaultMenu first second proxy side different
  let graph := PairedReadout.graph defaultMenu first second proxy
  let monitor := driver defaultMenu first second proxy side different graph
    (graph_left_separate defaultMenu first second proxy side) (graph_right_separate defaultMenu first second proxy side)
  obtain ⟨zero, live⟩ := fitted_driver_tests defaultMenu law first second proxy side different settings model observed
    graph (graph_left_separate defaultMenu first second proxy side) (graph_right_separate defaultMenu first second proxy side)
  let level : Event (spec defaultMenu proxy).extendSignature.Assignment :=
    fun observed => monitor.read (observed monitor.node) == bit
  let bad : Event (spec defaultMenu proxy).extendSignature.Assignment :=
    fun observed => level observed && readout.readParity true observed
  have jointZero : (model.observationalValue bad).num = 0 := by
    change eventMass model.observationalDist.atoms bad = 0
    have bound := eventMass_mono model.observationalDist.atoms bad monitor.violation
      (fun result badAt => by
        have disagree := (Bool.and_eq_true_iff.mp badAt).2
        change ((_ || _) || readout.readParity true result) = true
        rw [disagree, Bool.or_true])
    change eventMass model.observationalDist.atoms monitor.violation = 0 at zero
    exact Nat.eq_zero_of_le_zero (zero ▸ bound)
  have scaled := (QProb.equiv_num_zero_iff (readout.synchronized_readout_factor model
    projected monitor zero bit (fun left right => Bool.xor left right == true))).mp jointZero
  change (model.toLatentRootSCM.interventionalValue (readout.setting bit bit).value
    (readout.readParity true)).num = 0
  rw [model.toLatentRootSCM_interventionalValue (readout.setting bit bit) (readout.readParity true)]
  exact (Nat.mul_eq_zero.mp scaled).resolve_left (Nat.ne_of_gt (live bit))

theorem copiedReporterMass {law : MenuLaw count menus} (first second proxy : Fin count)
    (side : Bool) (different : arm first second side ≠ proxy) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv
      ((PairedReadout.reference defaultMenu law first second proxy).probVal event))
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (PairedReadout.graph defaultMenu first second proxy).bidirected i j)
    (admissible : law.Admissible)
    (action : HardIntervention (spec defaultMenu proxy).extendSignature)
    (leftForced : action.value (pair defaultMenu first second proxy side different).leftInput =
      some ((pair defaultMenu first second proxy side different).leftValue false))
    (rightForced : action.value (pair defaultMenu first second proxy side different).rightInput =
      some ((pair defaultMenu first second proxy side different).rightValue true))
    (leftFree : action.value (pair defaultMenu first second proxy side different).leftOutput = none)
    (rightFree : action.value (pair defaultMenu first second proxy side different).rightOutput = none)
    (selectorFree : action.value (selector count).castSucc = none)
    (reporterFree : action.value (reporter count).castSucc = none)
    (menu : Fin menus) (reportCheck : Event (Route count)) (demand : Bool) :
    let ext := spec defaultMenu proxy
    let readout := pair defaultMenu first second proxy side different
    let old := restricted defaultMenu proxy model
    let oldProjected := fun i j =>
      (restricted_projected defaultMenu proxy model i j).trans
        ((projected i.castSucc j.castSucc).trans (graph_old defaultMenu first second proxy i j))
    let oldFits := restricted_fits defaultMenu law first second proxy model observed
    let keep := fun sample =>
      let oldSample := ext.restrictAssignment sample
      singletonEvent menu (cast (valueSelector count) (oldSample (selector count))) &&
        reportCheck (cast (valueReporter count) (oldSample (reporter count))).route
    (model.interventionalValue action (fun sample => keep sample && readout.readParity demand sample)).Equiv
      ((law.selector.probVal (singletonEvent menu)).mul
        (((nativeAllocation defaultMenu (LatentRootNative.model old) oldProjected admissible oldFits).routing menu).probVal
          (fun entry => reportCheck entry.2 && (entry.1 (arm first second side) == demand)))) := by
  let ext := spec defaultMenu proxy
  let readout := pair defaultMenu first second proxy side different
  let root := model.toLatentRootSCM
  let old := restricted defaultMenu proxy model
  let oldAction := ext.restrictIntervention action
  let keep := fun sample =>
    let oldSample := ext.restrictAssignment sample
    singletonEvent menu (cast (valueSelector count) (oldSample (selector count))) &&
      reportCheck (cast (valueReporter count) (oldSample (reporter count))).route
  have oldProjected (i j : Node count) :
      old.latent.rootProjection.observedGraph.bidirected i j = (MenuNative.graph defaultMenu count).bidirected i j :=
    (restricted_projected defaultMenu proxy model i j).trans
      ((projected i.castSucc j.castSucc).trans (graph_old defaultMenu first second proxy i j))
  change (model.interventionalValue action (fun sample => keep sample && readout.readParity demand sample)).Equiv _
  rw [← model.toLatentRootSCM_interventionalValue action]
  refine QProb.equiv_trans
    (jointParity readout root action leftForced rightForced leftFree rightFree
      (copyRowsZero defaultMenu first second proxy side different settings model observed projected true) keep demand) ?_
  refine QProb.equiv_trans (old.prior.probVal_congr _
    (fun unit => singletonEvent menu (selectorRead defaultMenu old unit) &&
      (reportCheck (rowState defaultMenu old menu unit).2 &&
        ((rowState defaultMenu old menu unit).1 (arm first second side) == demand))) (fun unit => ?_)) ?_
  · have oldSelectorFree : oldAction.value (selector count) = none := by
      change Option.map _ (action.value (selector count).castSucc) = none
      rw [selectorFree]
      rfl
    have oldReporterFree : oldAction.value (reporter count) = none := by
      change Option.map _ (action.value (reporter count).castSucc) = none
      rw [reporterFree]
      rfl
    have menuStable : old.evalUnder oldAction.value unit (selector count) = old.eval unit (selector count) := by
      apply stableOfParents old oldAction unit _ oldSelectorFree
      intro parent edge
      rw [selector_root defaultMenu parent] at edge
      cases edge
    have reportStable : old.evalUnder oldAction.value unit (reporter count) = old.eval unit (reporter count) :=
      SplitReporterReadout.reporterStable defaultMenu old oldAction unit oldSelectorFree oldReporterFree
    have parity :
        passes demand (readout.leftResponse root unit) = ((rowState defaultMenu old menu unit).1 (arm first second side) == demand) := by
      unfold passes
      rw [leftResponse_restricted defaultMenu first second proxy side different, leftResponse_restricted defaultMenu first second proxy side different]
      rw [armReply_under defaultMenu, armReply_under defaultMenu]
      rfl
    change ((singletonEvent menu (cast (valueSelector count)
        (ext.restrictAssignment (root.evalUnder action.value unit) (selector count))) &&
      reportCheck (cast (valueReporter count) (ext.restrictAssignment
        (root.evalUnder action.value unit) (reporter count))).route) && passes demand (readout.leftResponse root unit)) = _
    rw [ext.restrictModel_evalUnder_restrict]
    change ((singletonEvent menu
      (cast (valueSelector count) (old.evalUnder oldAction.value unit (selector count))) &&
      reportCheck (cast (valueReporter count) (old.evalUnder oldAction.value unit (reporter count))).route) &&
      passes demand (readout.leftResponse root unit)) = _
    rw [menuStable, reportStable, parity]
    change ((singletonEvent menu (selectorRead defaultMenu old unit) &&
      reportCheck (cast (valueReporter count) (old.eval unit (reporter count))).route) &&
      ((rowState defaultMenu old menu unit).1 (arm first second side) == demand)) = _
    by_cases head : selectorRead defaultMenu old unit = menu
    · have choice : old.eval unit (selector count) = cast (valueSelector count).symm menu := by
        have castBack := congrArg (cast (valueSelector count).symm) head
        simpa only [selectorRead, TerminalVariableSpec.cast_symm_cast] using castBack
      have route : (cast (valueReporter count) (old.eval unit (reporter count))).route =
          (rowState defaultMenu old menu unit).2 := by
        change (cast (valueReporter count) (old.evalNodeUnder _ unit _)).route = _
        rw [old.evalNodeUnder_unforced _ _ _ rfl]
        unfold rowState
        dsimp only
        apply congrArg (fun raw => (cast (valueReporter count) raw).route)
        congr 1
        funext parent edge
        have identified := parent_of_reporter defaultMenu edge
        subst parent
        exact choice
      rw [route, Bool.and_assoc]
    · simp [singletonEvent, head]
  · exact realizedSelectedRowMass defaultMenu old oldProjected admissible
      (restricted_fits defaultMenu law first second proxy model observed) menu
      (fun entry => reportCheck entry.2 && (entry.1 (arm first second side) == demand))


end Thesis.Causality.ResponseParityMeasurement.PairedReporterReadout
