import Thesis.CausalTransport.ResponseParityMenuNative
import Thesis.CausalTransport.SeparatedResponseSources
import Thesis.Causality.FixedMeasurementArithmetic
import Thesis.Probability.FiniteProductSplicing

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative

open Probability FiniteProbRecord

variable {count menus : Nat}

/-!
# Every fit satisfies the shared menu's product constraints

The selector and settings read sources disjoint from the response
and reporter sources. Fixing the selector changes the reporter's
parent value only. In particular, the response rates extracted from
the source blocks are common to every menu entry.
-/

private local instance : DecidableEq (MenuContext count menus) := contextDecidableEq count menus

variable (defaultMenu : Fin menus)

private def outputs : SeparatedOutputs (graph defaultMenu count) count where
  node := output
  distinct := fun _ _ => output_injective
  separated := outputs_separated defaultMenu

private abbrev responseParents (i : Fin count) (setting : Bool) :=
  armParents defaultMenu i setting

private def reporterParents (menu : Fin menus) :
    (signature defaultMenu count).ParentValues (reporter count) :=
  fun _parent edge =>
    (parent_of_reporter defaultMenu edge).symm ▸
      cast (valueSelector count).symm menu

variable (root : ExactModel (signature defaultMenu count))

private def panel (menu : Fin menus) : Panel root.latent.Assignment count where
  prior := root.prior
  response := fun unit i setting => cast (valueOutput i)
    (root.mechanism (output i) (responseParents defaultMenu i setting) (fun source _ => unit source))
  report := fun unit => cast (valueReporter count)
    (root.mechanism (reporter count) (reporterParents defaultMenu menu) (fun source _ => unit source))

private def contextRead (unit : root.latent.Assignment) : MenuContext count menus :=
  (decodeObservation defaultMenu (root.eval unit)).1

private def responseRows (unit : root.latent.Assignment) (context : MenuContext count menus) : Observation count :=
  (panel defaultMenu root context.1).observe context.2 unit

private theorem roundtrip {X Y : Type} (eq : X = Y) (value : X) : cast eq.symm (cast eq value) = value := by
  cases eq
  rfl

private theorem observation_from_rows (unit : root.latent.Assignment) :
    decodeObservation defaultMenu (root.eval unit) =
      (contextRead defaultMenu root unit, responseRows defaultMenu root unit (contextRead defaultMenu root unit)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext i
      change cast (valueOutput i) (root.eval unit (output i)) =
        cast (valueOutput i) (root.mechanism (output i)
          (responseParents defaultMenu i (cast (valueInput i) (root.eval unit (input i))))
          (fun source _ => unit source))
      apply congrArg (cast (valueOutput i))
      change root.evalNodeUnder _ unit _ = _
      rw [root.evalNodeUnder_unforced _ _ _ rfl]
      congr 1
      funext parent edge
      have identified := parent_of_output defaultMenu i edge
      subst parent
      exact (roundtrip _ _).symm
    · change cast (valueReporter count) (root.eval unit (reporter count)) =
        cast (valueReporter count) (root.mechanism (reporter count)
          (reporterParents defaultMenu (cast (valueSelector count) (root.eval unit (selector count))))
          (fun source _ => unit source))
      apply congrArg (cast (valueReporter count))
      change root.evalNodeUnder _ unit _ = _
      rw [root.evalNodeUnder_unforced _ _ _ rfl]
      congr 1
      funext parent edge
      have identified := parent_of_reporter defaultMenu edge
      subst parent
      exact (roundtrip _ _).symm

private def usesContext (source : Fin root.latent.count) : Bool :=
  root.latent.incident source (selector count) ||
    finAny count (fun i => root.latent.incident source (input i))

private theorem context_splice (left right : root.latent.Assignment) :
    contextRead defaultMenu root (FiniteProduct.splice (usesContext defaultMenu root) left right) =
      contextRead defaultMenu root left := by
  have preserve (node : Node count)
      (noParents : ∀ parent, (signature defaultMenu count).directed parent node = false)
      (allocated : ∀ source, root.latent.incident source node = true → usesContext defaultMenu root source = true) :
      root.eval (FiniteProduct.splice (usesContext defaultMenu root) left right) node = root.eval left node := by
    apply root.evalNodeUnder_unforced_congr_incident _ _ _ _ rfl
    · intro parent edge
      rw [noParents parent] at edge
      cases edge
    · intro source incident
      simp only [FiniteProduct.splice, allocated source incident, if_true]
  apply Prod.ext
  · apply congrArg (cast (valueSelector count))
    apply preserve _ (selector_root defaultMenu)
    intro source present
    unfold usesContext
    rw [present, Bool.true_or]
  · funext i
    apply congrArg (cast (valueInput i))
    apply preserve _ (input_root defaultMenu i)
    intro source present
    have listed : finAny count (fun j => root.latent.incident source (input j)) = true :=
      (finAny_eq_true_iff _).mpr ⟨i, present⟩
    unfold usesContext
    rw [listed, Bool.or_true]

private theorem outside_context
    (projected : ∀ a b, root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b)
    (source : Fin root.latent.count) {child : Node count}
    (outside : ¬ InContext child) (present : root.latent.incident source child = true) :
    usesContext defaultMenu root source = false := by
  have noShare {node : Node count} (inside : InContext node)
      (incident : root.latent.incident source node = true) : False := by
    have separate := context_separated defaultMenu inside outside
    have clique := root.rootChildMask_isClique (graph defaultMenu count) projected source node child
      incident present (fun equal => outside (equal ▸ inside))
    rw [separate] at clique
    cases clique
  cases tested : usesContext defaultMenu root source
  · rfl
  · rcases Bool.or_eq_true_iff.mp tested with selectorHit | settingsHit
    · exact False.elim (noShare selector_inContext selectorHit)
    · obtain ⟨i, atInput⟩ := (finAny_eq_true_iff _).mp settingsHit
      exact False.elim (noShare (input_inContext i) atInput)

private theorem rows_splice
    (projected : ∀ a b, root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b)
    (left right : root.latent.Assignment) :
    responseRows defaultMenu root (FiniteProduct.splice (usesContext defaultMenu root) left right) =
      responseRows defaultMenu root right := by
  funext context
  apply Prod.ext
  · funext i
    change cast (valueOutput i) (root.mechanism (output i) (responseParents defaultMenu i (context.2 i))
      (fun source _ => (FiniteProduct.splice (usesContext defaultMenu root) left right) source)) = _
    apply congrArg (cast (valueOutput i))
    congr 1
    funext source present
    simp only [FiniteProduct.splice, outside_context defaultMenu root projected source
      (output_outsideContext i) present, Bool.false_eq_true, if_false]
  · change cast (valueReporter count) (root.mechanism (reporter count) (reporterParents defaultMenu context.1)
      (fun source _ => (FiniteProduct.splice (usesContext defaultMenu root) left right) source)) = _
    apply congrArg (cast (valueReporter count))
    congr 1
    funext source present
    simp only [FiniteProduct.splice, outside_context defaultMenu root projected source
      reporter_outsideContext present, Bool.false_eq_true, if_false]

/-- Every mixed observational event can be evaluated from the independent
context and response-row records. This does not assume the witness
model's specific mechanisms or root topology. -/
private theorem observed_product
    (projected : ∀ a b, root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b)
    (event : Event (MenuObservation count menus)) :
    (root.observationalValue (fun observed => event (decodeObservation defaultMenu observed))).Equiv
      (((root.prior.map (contextRead defaultMenu root)).product
        (root.prior.map (responseRows defaultMenu root))).probVal (fun pair => event (pair.1, pair.2 pair.1))) := by
  refine QProb.equiv_trans (root.observationalValue_eq _) ?_
  refine QProb.equiv_trans (root.prior.probVal_congr _
    (fun unit => event (contextRead defaultMenu root unit,
      responseRows defaultMenu root unit (contextRead defaultMenu root unit)))
    (fun unit => congrArg event (observation_from_rows defaultMenu root unit))) ?_
  exact FiniteProduct.readouts_product_probVal root.prior root.factor root.product_law
    root.latent.valueEnumeration root.latent.value_complete root.latent.valueDecidableEq
    (usesContext defaultMenu root) (contextRead defaultMenu root) (responseRows defaultMenu root)
    (context_splice defaultMenu root) (rows_splice defaultMenu root projected) (fun pair => event (pair.1, pair.2 pair.1))

/-- Compare an arbitrary fixed response row to the advertised row.
The two joint observations identify their context marginal first.
Cancel that common marginal only at the supported selected context. -/
private theorem fit_row (law : MenuLaw count menus)
    (jointFit : ∀ event : Event (MenuObservation count menus),
      (((root.prior.map (contextRead defaultMenu root)).product
        (root.prior.map (responseRows defaultMenu root))).probVal (fun pair => event (pair.1, pair.2 pair.1))).Equiv
        (law.reference.probVal event))
    (selected : MenuContext count menus) (supported : law.context.EventPositive (singletonEvent selected))
    (event : Event (Observation count)) :
    (root.prior.probVal (fun unit => event (responseRows defaultMenu root unit selected))).Equiv
      ((law.row selected).probVal event) := by
  let contexts := root.prior.map (contextRead defaultMenu root)
  let rows := root.prior.map (responseRows defaultMenu root)
  let inContext := singletonEvent selected
  have observed (event : Event (Observation count)) :
      (QProb.mul (contexts.probVal inContext) (rows.probVal (fun row => event (row selected)))).Equiv
        (QProb.mul (law.context.probVal inContext) ((law.row selected).probVal event)) := by
    refine QProb.equiv_trans (QProb.equiv_symm
      (product_probVal_at_context contexts rows (fun place row => row place) selected event)) ?_
    exact QProb.equiv_trans (jointFit (fun view => inContext view.1 && event view.2))
      (law.reference_slice selected event)
  have scales : (contexts.probVal inContext).Equiv (law.context.probVal inContext) := by
    have unit {A : Type} (record : FiniteProbRecord A) (scale : QProb) :
        (QProb.mul scale (record.probVal topEvent)).Equiv scale :=
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) record.normalization) (QProb.mul_one _)
    exact QProb.equiv_trans (QProb.equiv_symm (unit rows (contexts.probVal inContext)))
      (QProb.equiv_trans (observed topEvent) (unit (law.row selected) (law.context.probVal inContext)))
  have scaled := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm scales) (QProb.equiv_refl _)) (observed event)
  have exactRow := FixedMeasurementArithmetic.mul_cancel_positive
    (show 0 < (law.context.probVal inContext).num from supported) scaled
  exact QProb.equiv_trans (QProb.equiv_symm (root.prior.map_probVal (responseRows defaultMenu root) _)) exactRow

private local instance : DecidableEq (Word count) := (wordWitness count).decidableEq

private theorem context_positive (law : MenuLaw count menus)
    (menu : Fin menus) (setting : Word count)
    (menuPositive : law.selector.EventPositive (singletonEvent menu))
    (settingPositive : law.settings.EventPositive (singletonEvent setting)) :
    law.context.EventPositive (singletonEvent (menu, setting)) := by
  have filter_eq (unit : MenuContext count menus) :
      singletonEvent (menu, setting) unit = (singletonEvent menu unit.1 && singletonEvent setting unit.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq, Bool.and_eq_true_iff, Prod.ext_iff]
  have joint := QProb.equiv_trans (law.context.probVal_congr _ _ filter_eq)
    (law.selector.product_probVal law.settings (singletonEvent menu) (singletonEvent setting))
  exact (QProb.equiv_num_pos_iff joint).mpr (Nat.mul_pos menuPositive settingPositive)

private theorem exists_setting (law : MenuLaw count menus) (event : Event (Word count))
    (positive : law.settings.EventPositive event) :
    ∃ setting, law.settings.EventPositive (singletonEvent setting) ∧ event setting = true := by
  obtain ⟨setting, live, holds⟩ := (eventPositive_iff_exists_supported law.settings event).mp positive
  have supported : law.settings.EventPositive (singletonEvent setting) := of_decide_eq_true live
  exact ⟨setting, supported, holds⟩

/-- The inferred distribution of each response's parity, computed from one
source grouping of the fitting model's latent collapse. The distribution
for an arm has exactly the same definition at every menu entry. -/
def nativeResponseParities {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (i : Fin count) : FiniteProbRecord Bool :=
  let root := native.toLatentRootSCM
  let agrees := fun a b => (native.toLatentRootSCM_projectedGraph a b).trans (projected a b)
  ((outputs defaultMenu).factor root i).map (fun block =>
    let read := (outputs defaultMenu).localResponse root agrees (responseParents defaultMenu)
      (fun i => cast (valueOutput i)) i block
    Bool.xor (read false) (read true))

private theorem native_fit_rows {law : MenuLaw count menus}
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (admissible : law.Admissible)
    (fit : ∀ event, (native.observationalValue event).Equiv ((reference defaultMenu law).probVal event))
    (menu : Fin menus) (setting : Word count)
    (seen : law.settings.EventPositive (singletonEvent setting)) (event : Event (Observation count)) :
    let root := native.toLatentRootSCM
    (root.prior.probVal (fun unit => event (responseRows defaultMenu root unit (menu, setting)))).Equiv
      ((law.row (menu, setting)).probVal event) := by
  let root := native.toLatentRootSCM
  have agrees (a b : Node count) :
      root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b :=
    (native.toLatentRootSCM_projectedGraph a b).trans (projected a b)
  have jointFit (event : Event (MenuObservation count menus)) :
      (((root.prior.map (contextRead defaultMenu root)).product
        (root.prior.map (responseRows defaultMenu root))).probVal
          (fun pair => event (pair.1, pair.2 pair.1))).Equiv (law.reference.probVal event) := by
    refine QProb.equiv_trans (QProb.equiv_symm (observed_product defaultMenu root agrees event)) ?_
    change (native.toLatentRootSCM.observationalValue _).Equiv _
    rw [native.toLatentRootSCM_observationalValue]
    refine QProb.equiv_trans (fit (fun observed => event (decodeObservation defaultMenu observed))) ?_
    refine QProb.equiv_trans (law.reference.map_probVal (encodeObservation defaultMenu) _) ?_
    exact law.reference.probVal_congr _ _ (fun view => congrArg event (decode_encode defaultMenu view))
  exact fit_row defaultMenu root law jointFit (menu, setting)
    (context_positive law menu setting (admissible.menuPositive menu) seen) event

private theorem some_setting (law : MenuLaw count menus) :
    ∃ setting, law.settings.EventPositive (singletonEvent setting) := by
  have positive : law.settings.EventPositive topEvent :=
    (QProb.equiv_num_pos_iff law.settings.normalization).mpr Nat.zero_lt_one
  obtain ⟨setting, seen, _⟩ := exists_setting law topEvent positive
  exact ⟨setting, seen⟩

private theorem supported_levels {law : MenuLaw count menus} (admissible : law.Admissible)
    (menu : Fin menus) (i : Fin count) (on : law.active menu i = true) (value : Bool) :
    ∃ setting, law.settings.EventPositive (singletonEvent setting) ∧ setting i = value := by
  obtain ⟨setting, seen, holds⟩ := exists_setting law _ (admissible.levels menu i on value)
  exact ⟨setting, seen, beq_iff_eq.mp holds⟩

private theorem zero_at_fitting_row {law : MenuLaw count menus}
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (admissible : law.Admissible)
    (fit : ∀ event, (native.observationalValue event).Equiv ((reference defaultMenu law).probVal event))
    (menu : Fin menus) (setting : Word count)
    (seen : law.settings.EventPositive (singletonEvent setting)) :
    let root := native.toLatentRootSCM
    (root.prior.probVal (fun unit => !((responseRows defaultMenu root unit (menu, setting)).2.acceptsOn
      (law.active menu) (law.demand menu) setting (responseRows defaultMenu root unit (menu, setting)).1))).num = 0 :=
  (QProb.equiv_num_zero_iff (native_fit_rows defaultMenu native projected admissible fit menu setting seen
    (fun obs => !(obs.2.acceptsOn (law.active menu) (law.demand menu) setting obs.1)))).mpr
    (referenceRowOn_zero (law.reports menu) (law.active menu) (law.demand menu) setting
      (admissible.reportsAdmitted menu))

private theorem parityProfile_product
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (menu : Fin menus) (event : Event (Word count)) :
    let root := native.toLatentRootSCM
    ((FiniteProduct.record count (fun _ => Bool) (nativeResponseParities defaultMenu native projected)).probVal event).Equiv
      ((root.prior.map (panel defaultMenu root menu).parityProfile).probVal event) := by
  let root := native.toLatentRootSCM
  have agrees (a b : Node count) :
      root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b :=
    (native.toLatentRootSCM_projectedGraph a b).trans (projected a b)
  let witness := wordWitness count
  let words := deduplicate witness.enumeration
  apply probVal_extensional_of_singletons _ _ words (deduplicate_nodup _)
    (fun word => (mem_deduplicate _ _).mpr (witness.enumeration_complete word)) _ event
  intro target
  have rectangle : FiniteProduct.rectangularEvent count (fun _ => Bool) (fun i => singletonEvent (target i)) =
      singletonEvent target := by
    funext sample
    apply Bool.eq_iff_iff.mpr
    simp only [FiniteProduct.rectangularEvent_eq_true_iff, singletonEvent, decide_eq_true_eq]
    exact ⟨funext, congrFun⟩
  refine QProb.equiv_trans ?_ (QProb.equiv_symm
    (root.prior.map_probVal (panel defaultMenu root menu).parityProfile _))
  have rectangular := FiniteProduct.record_rectangular_probVal count (fun _ => Bool)
    (nativeResponseParities defaultMenu native projected) (fun i => singletonEvent (target i))
  rw [rectangle] at rectangular
  refine QProb.equiv_trans rectangular ?_
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr count (right := fun i =>
    ((outputs defaultMenu).factor root i).probVal (fun block => passes (target i)
      ((outputs defaultMenu).localResponse root agrees (responseParents defaultMenu)
        (fun i => cast (valueOutput i)) i block))) (fun i => ?_)) ?_
  · let response := (outputs defaultMenu).localResponse root agrees (responseParents defaultMenu)
      (fun i => cast (valueOutput i)) i
    refine QProb.equiv_trans (((outputs defaultMenu).factor root i).map_probVal
      (fun block => Bool.xor (response block false) (response block true)) _) ?_
    apply ((outputs defaultMenu).factor root i).probVal_congr
    intro block
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq, passes, beq_iff_eq, response]
  · refine QProb.equiv_trans (QProb.equiv_symm ((outputs defaultMenu).parityProduct root agrees
      (responseParents defaultMenu) (fun i => cast (valueOutput i)) target)) ?_
    apply root.prior.probVal_congr
    intro unit
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, singletonEvent, decide_eq_true_eq, passes, beq_iff_eq, panel]
    exact ⟨fun holds => funext (fun i => holds i (List.mem_finRange i)), fun equal i _ => congrFun equal i⟩

/-- The factor extracted from an arbitrary native model is the law of
the same-unit response contrast for that arm. -/
theorem nativeResponseParities_probVal
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (i : Fin count) (event : Event Bool) :
    ((nativeResponseParities defaultMenu native projected i).probVal event).Equiv
      (native.prior.probVal (fun noise => event (armResponseParity defaultMenu native i noise))) := by
  let root := native.toLatentRootSCM
  let rows := panel defaultMenu root defaultMenu
  refine QProb.equiv_trans (QProb.equiv_symm (FiniteProduct.record_coordinate_probVal count Bool
    (nativeResponseParities defaultMenu native projected) i event)) ?_
  refine QProb.equiv_trans (parityProfile_product defaultMenu native projected defaultMenu (fun word => event (word i))) ?_
  refine QProb.equiv_trans (root.prior.map_probVal rows.parityProfile _) ?_
  apply native.prior.probVal_congr
  intro noise
  apply congrArg event
  have reply (bit : Bool) :
      rows.response noise i bit =
        cast (valueOutput i) (native.evalObserved (armSetting defaultMenu i bit) noise (output i)) := by
    rw [← congrFun (native.toLatentRootSCM_evalUnder (armSetting defaultMenu i bit) noise) (output i),
      armReply_under]
    rfl
  change Bool.xor (rows.response noise i false) (rows.response noise i true) = _
  rw [reply false, reply true]
  rfl

/-- Collapsing a constructed native witness and recovering its response
factors returns the assigned factor law at every arm. -/
theorem model_nativeResponseParities {law : MenuLaw count menus}
    (allocation : MenuAllocation law) (i : Fin count) (event : Event Bool) :
    ((nativeResponseParities defaultMenu (model defaultMenu allocation) (fun _ _ => rfl) i).probVal event).Equiv
      ((allocation.factors i).probVal event) := by
  exact QProb.equiv_trans (nativeResponseParities_probVal defaultMenu
      (model defaultMenu allocation) (fun _ _ => rfl) i event)
    (model_armResponseParity_probVal defaultMenu allocation i event)

/-- Recover an actual finite allocation from any native fit. The joint
record uses the model's parity and report label for each unit. Its
two margins are respectively the product of the inferred per-arm
parity laws and the compiled report law of that menu entry. -/
def nativeAllocation {law : MenuLaw count menus}
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (admissible : law.Admissible)
    (fit : ∀ event, (native.observationalValue event).Equiv ((reference defaultMenu law).probVal event)) : MenuAllocation law where
  factors := nativeResponseParities defaultMenu native projected
  routing := fun menu =>
    let rows := panel defaultMenu native.toLatentRootSCM menu
    rows.prior.map (fun unit => (rows.parityProfile unit, (rows.report unit).route))
  parityMarginal := by
    intro menu event
    rw [map_comp]
    exact parityProfile_product defaultMenu native projected menu event
  reportMarginal := by
    intro menu event
    rw [map_comp]
    obtain ⟨setting, seen⟩ := some_setting law
    let rows := panel defaultMenu native.toLatentRootSCM menu
    refine QProb.equiv_trans (rows.prior.map_probVal (fun unit => (rows.report unit).route) event) ?_
    refine QProb.equiv_trans (native_fit_rows defaultMenu native projected admissible fit menu setting seen
      (fun obs => event obs.2.route)) ?_
    exact referenceRowOn_routeMass (law.reports menu) (law.active menu) (law.demand menu) setting event
  honest := by
    intro menu atom listed positive
    obtain ⟨⟨unit, weight⟩, original, equal⟩ := List.mem_map.mp listed
    rw [← equal] at positive ⊢
    let rows := panel defaultMenu native.toLatentRootSCM menu
    exact rows.honest_routeOn (law.active menu) (law.demand menu)
      (fun setting => law.settings.EventPositive (singletonEvent setting))
      (some_setting law) (supported_levels admissible menu)
      (zero_at_fitting_row defaultMenu native projected admissible fit menu) unit weight original positive

/-- Exact compatibility with a declared, admissible menu is equivalent
to existence of a finite honest allocation. Both directions give data:
one extracts the allocation from any fitting hidden DAG, and the other
constructs a fitting native DAG from an allocation. -/
theorem native_fit_iff_allocation {law : MenuLaw count menus} (admissible : law.Admissible) :
    (∃ (projection : FiniteLatentProjection (signature defaultMenu count))
      (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection),
      (∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b) ∧
      ∀ event, (native.observationalValue event).Equiv ((reference defaultMenu law).probVal event)) ↔
      Nonempty (MenuAllocation law) := by
  constructor
  · rintro ⟨projection, native, projected, fit⟩
    exact ⟨nativeAllocation defaultMenu native projected admissible fit⟩
  · rintro ⟨allocation⟩
    exact ⟨_, model defaultMenu allocation, fun _ _ => rfl, model_fits defaultMenu allocation⟩

/-- The shared-menu converse on the declared projection. Every exact
native fit satisfies all advertised products with one family of parity
laws. The input requirements are support for each menu and for both
input levels of each tested arm, plus admissible report labels. -/
theorem fitted_menu_products {law : MenuLaw count menus}
    {projection : FiniteLatentProjection (signature defaultMenu count)}
    (native : FiniteHiddenDAGSCM (signature defaultMenu count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (graph defaultMenu count).bidirected a b)
    (admissible : law.Admissible)
    (fit : ∀ event, (native.observationalValue event).Equiv ((reference defaultMenu law).probVal event)) :
    ∀ menu, ((law.reports menu).probVal Option.isNone).Equiv
      (FiniteProduct.qProduct count (fun i =>
        if law.active menu i then (nativeResponseParities defaultMenu native projected i).probVal
          (singletonEvent (law.demand menu i)) else QProb.one)) := by
  let root := native.toLatentRootSCM
  have agrees (a b : Node count) :
      root.latent.projectedBidirected a b = (graph defaultMenu count).bidirected a b :=
    (native.toLatentRootSCM_projectedGraph a b).trans (projected a b)
  intro menu
  let checked : Word count → Prop := fun setting => law.settings.EventPositive (singletonEvent setting)
  obtain ⟨setting, seen⟩ := some_setting law
  have row := native_fit_rows defaultMenu native projected admissible fit menu
  have advertised := QProb.equiv_trans (row setting seen (fun observed => observed.2.isAll))
    (referenceRowOn_allMass (law.reports menu) (law.active menu) (law.demand menu) setting)
  have correct := (panel defaultMenu root menu).reportMass_eq_passMassOn (law.active menu) (law.demand menu)
    checked (some_setting law) (supported_levels admissible menu)
      (zero_at_fitting_row defaultMenu native projected admissible fit menu)
  refine QProb.equiv_trans (QProb.equiv_symm advertised) (QProb.equiv_trans correct ?_)
  refine QProb.equiv_trans ((outputs defaultMenu).parityProductOn root agrees (responseParents defaultMenu)
    (fun i => cast (valueOutput i)) (law.active menu) (law.demand menu)) ?_
  apply FiniteProduct.qProduct_congr count
  intro i
  cases law.active menu i
  · exact ((outputs defaultMenu).factor root i).normalization
  · apply QProb.equiv_symm
    let response := (outputs defaultMenu).localResponse root agrees (responseParents defaultMenu)
      (fun i => cast (valueOutput i)) i
    refine QProb.equiv_trans (((outputs defaultMenu).factor root i).map_probVal
      (fun block => Bool.xor (response block false) (response block true)) _) ?_
    apply ((outputs defaultMenu).factor root i).probVal_congr
    intro block
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq, Bool.not_true, Bool.false_or, passes, beq_iff_eq, response]

end Thesis.Causality.ResponseParityMeasurement.MenuNative
