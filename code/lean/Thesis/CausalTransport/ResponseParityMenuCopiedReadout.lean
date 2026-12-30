import Thesis.CausalTransport.ResponseParityMenuConverse
import Thesis.CausalTransport.CopiedResponseIntervention
import Thesis.Causality.ConservativeLearning

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative.CopiedReadout

open Probability FiniteProbRecord

variable {count menus : Nat} (defaultMenu : Fin menus)

/-!
# Read an old response contrast through a terminal copy

The old response keeps its original input. The terminal binary
response has a separate input drawn from the existing menu inputs.
The restricted subsystem drops only the added output. A fitting
extension with independent supported synchronized settings and
equal observed replies has a split intervention that measures the
old same-unit contrast.

The terminal specification fixes the observed value set and arrow.
It does not impose a deterministic mechanism on candidate models.
-/

def spec (proxy : Fin count) : TerminalVariableSpec (signature defaultMenu count) where
  Value := Bool
  valueEnumeration := [false, true]
  value_complete := fun value => by cases value <;> decide
  value_nodup := by decide
  defaultValue := false
  valueDecidableEq := inferInstance
  parents := NodeSet.singleton (input proxy)
  mechanism := fun _ => false

private theorem input_separate {main proxy : Fin count} (different : main ≠ proxy) :
    input main ≠ input proxy := by
  intro equal
  exact different (Fin.ext (congrArg (fun node : Node count => node.val) equal))

private theorem output_away (main proxy : Fin count) : output main ≠ input proxy := by
  intro equal
  have values := congrArg Fin.val equal
  change count + main.val = proxy.val at values
  have proxyBound := proxy.isLt
  omega

/-- The two output equations see different input vertices. Casts
interchange only the declared Boolean alphabets. -/
def pair (main proxy : Fin count) (different : main ≠ proxy) :
    CopiedInputs (spec defaultMenu proxy).extendSignature where
  leftInput := (input main).castSucc
  rightInput := (input proxy).castSucc
  leftOutput := (output main).castSucc
  rightOutput := Fin.last (signature defaultMenu count).count
  inputsDistinct := fun eq => input_separate different (Fin.ext (congrArg (fun node : Fin ((signature defaultMenu count).count + 1) => node.val) eq))
  leftOutputAway := ⟨fun eq => output_away main main (Fin.ext (congrArg (fun node : Fin ((signature defaultMenu count).count + 1) => node.val) eq)),
    fun eq => output_away main proxy (Fin.ext (congrArg (fun node : Fin ((signature defaultMenu count).count + 1) => node.val) eq))⟩
  rightOutputAway := ⟨fun eq => (Nat.ne_of_lt (input main).isLt) (congrArg Fin.val eq).symm,
    fun eq => (Nat.ne_of_lt (input proxy).isLt) (congrArg Fin.val eq).symm⟩
  leftParent := by
    intro parent edge
    refine TerminalVariableSpec.terminalCases (motive := fun node =>
      (spec defaultMenu proxy).extendSignature.directed node (output main).castSucc = true →
        node = (input main).castSucc) ?_ ?_ parent edge
    · intro impossible
      rw [TerminalVariableSpec.directed_new_old (spec defaultMenu proxy) (output main)] at impossible
      cases impossible
    · intro old oldEdge
      have here : (signature defaultMenu count).directed old (output main) = true := by simpa using oldEdge
      exact congrArg Fin.castSucc (parent_of_output defaultMenu main here)
  rightParent := by
    intro parent edge
    refine TerminalVariableSpec.terminalCases (motive := fun node =>
      (spec defaultMenu proxy).extendSignature.directed node (Fin.last (signature defaultMenu count).count) = true →
        node = (input proxy).castSucc) ?_ ?_ parent edge
    · intro impossible
      rw [TerminalVariableSpec.directed_new_new (spec defaultMenu proxy)] at impossible
      cases impossible
    · intro old oldEdge
      rw [TerminalVariableSpec.directed_old_new (spec defaultMenu proxy) old] at oldEdge
      have here : (NodeSet.singleton (input proxy)) old = true := oldEdge
      exact congrArg Fin.castSucc (of_decide_eq_true here)
  leftValue := fun bit => cast ((spec defaultMenu proxy).value_oldNode (input main)).symm (cast (valueInput main).symm bit)
  rightValue := fun bit => cast ((spec defaultMenu proxy).value_oldNode (input proxy)).symm (cast (valueInput proxy).symm bit)
  leftRead := fun bit => cast (valueOutput main) (cast ((spec defaultMenu proxy).value_oldNode (output main)) bit)
  rightRead := cast ((spec defaultMenu proxy).value_newNode)

/-- The factual reference copies the observed response onto the added
output. This imposes equality in observation, even though its new
mechanism is allowed to see the other input. -/
def attach (main proxy : Fin count) (old : (signature defaultMenu count).Assignment) :
    (spec defaultMenu proxy).extendSignature.Assignment :=
  (spec defaultMenu proxy).extendAssignment old (cast (valueOutput main) (old (output main)))

def reference (law : MenuLaw count menus) (main proxy : Fin count) :
    FiniteProbRecord (spec defaultMenu proxy).extendSignature.Assignment :=
  (MenuNative.reference defaultMenu law).map (attach defaultMenu main proxy)

/-- Drop the additional output, keeping the old graph and exact
law at the observed variables. This uses the latent-root collapse
and realization for arbitrary native models. -/
def restricted (proxy : Fin count) {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection) :
    ExactModel (signature defaultMenu count) :=
  (spec defaultMenu proxy).restrictModel model.toLatentRootSCM

theorem restricted_projected (proxy : Fin count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection) (i j : Node count) :
    (restricted defaultMenu proxy model).latent.rootProjection.observedGraph.bidirected i j =
      projection.observedGraph.bidirected i.castSucc j.castSucc := by
  change ((spec defaultMenu proxy).restrictModel model.toLatentRootSCM).observedGraph.bidirected i j = _
  rw [TerminalVariableSpec.restrictModel_observedGraph]
  exact model.toLatentRootSCM_projectedGraph _ _

theorem restricted_fits (law : MenuLaw count menus) (main proxy : Fin count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv ((reference defaultMenu law main proxy).probVal event))
    (event : Event (signature defaultMenu count).Assignment) :
    ((LatentRootNative.model (restricted defaultMenu proxy model)).observationalValue event).Equiv
      ((MenuNative.reference defaultMenu law).probVal event) := by
  let extension := spec defaultMenu proxy
  let lifted := extension.liftEvent event
  refine QProb.equiv_trans (LatentRootNative.observationalValue (restricted defaultMenu proxy model) event) ?_
  refine QProb.equiv_trans
    (QProb.equiv_symm (extension.restrictModel_observationalValue_old model.toLatentRootSCM event)) ?_
  rw [model.toLatentRootSCM_observationalValue]
  refine QProb.equiv_trans (observed lifted) ?_
  refine QProb.equiv_trans ((MenuNative.reference defaultMenu law).map_probVal (attach defaultMenu main proxy) lifted) ?_
  apply probVal_congr
  intro old
  apply congrArg event
  funext i
  exact extension.restrict_extendAssignment _ _ i

/-- Choices for the potential left response agree with those of the
old subsystem at a setting of its own input. Forcing the other input
in the synchronized experiment cannot change this evaluation. -/
theorem leftResponse_restricted (main proxy : Fin count) (different : main ≠ proxy)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (unit : model.toLatentRootSCM.latent.Assignment) (bit : Bool) :
    (pair defaultMenu main proxy different).leftResponse model.toLatentRootSCM unit bit =
      cast (valueOutput main) ((restricted defaultMenu proxy model).evalUnder
        (armSetting defaultMenu main bit).value unit (output main)) := by
  let p := pair defaultMenu main proxy different
  let extension := spec defaultMenu proxy
  let both := p.setting bit bit
  let project := extension.restrictIntervention both
  let base := restricted defaultMenu proxy model
  have leftSet : both.value p.leftInput = some (p.leftValue bit) :=
    (HardIntervention.set_away_from_target _ _ _ _ p.inputsDistinct).trans
      (HardIntervention.set_at_target _ _ _)
  have oldInput : project.value (input main) = some (cast (valueInput main).symm bit) := by
    change Option.map (cast (extension.value_oldNode (input main))) (both.value p.leftInput) = _
    rw [leftSet]
    simp only [Option.map_some, p, pair, TerminalVariableSpec.cast_symm_cast]
  have leftFree : both.value p.leftOutput = none :=
    (HardIntervention.set_away_from_target _ _ _ _ p.leftOutputAway.2).trans
      (HardIntervention.set_away_from_target _ _ _ _ p.leftOutputAway.1)
  have oldFree : project.value (output main) = none := by
    change Option.map (cast (extension.value_oldNode (output main))) (both.value p.leftOutput) = none
    rw [leftFree]
    rfl
  have sameInput : (armSetting defaultMenu main bit).value (input main) =
      some (cast (valueInput main).symm bit) := HardIntervention.set_at_target _ _ _
  have sameFree : (armSetting defaultMenu main bit).value (output main) = none := by
    unfold armSetting
    rw [HardIntervention.set_away_from_target _ _ _ _ (output_away main main)]
    rfl
  change cast (valueOutput main) (extension.restrictAssignment (model.toLatentRootSCM.evalUnder both.value unit)
    (output main)) = _
  rw [extension.restrictModel_evalUnder_restrict]
  apply congrArg (cast (valueOutput main))
  refine base.evalUnder_eq_of_same_forced_parents _ _ unit _ oldFree sameFree ?_ ?_
  · intro parent edge
    rw [parent_of_output defaultMenu main edge, oldInput]
    rfl
  · intro parent edge
    rw [parent_of_output defaultMenu main edge, oldInput, sameInput]

/-- Under the supported factual copy tests, the split-setting risk is
the parity rate of the original arm of the restricted native model.
The independence hypothesis is exactly that of the copied-input
driver theorem. -/
theorem split_risk_eq_restricted_parity (main proxy : Fin count) (different : main ≠ proxy)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = graph.bidirected i j)
    (driver : (pair defaultMenu main proxy different).Driver graph)
    (zero : (model.observationalValue (driver.violation)).num = 0)
    (positive : ∀ bit, 0 <
      (model.observationalValue (fun observed => driver.read (observed driver.node) == bit)).num) :
    (model.interventionalValue ((pair defaultMenu main proxy different).setting false true)
      ((pair defaultMenu main proxy different).readParity true)).Equiv
    ((LatentRootNative.model (restricted defaultMenu proxy model)).prior.probVal
      (fun unit => singletonEvent true (armResponseParity defaultMenu
        (LatentRootNative.model (restricted defaultMenu proxy model)) main unit))) := by
  let p := pair defaultMenu main proxy different
  let base := restricted defaultMenu proxy model
  let contrast := fun unit => passes true (p.leftResponse model.toLatentRootSCM unit)
  refine QProb.equiv_trans (p.nativeSplitSetting_eq_parity_of_observed model projected driver zero positive true) ?_
  apply QProb.equiv_symm
  refine QProb.equiv_trans ?_ (LatentRootNative.prior_probVal base contrast)
  apply probVal_congr
  intro unit
  change singletonEvent true (Bool.xor
    (cast (valueOutput main) ((LatentRootNative.model base).evalObserved (armSetting defaultMenu main false) unit (output main)))
    (cast (valueOutput main) ((LatentRootNative.model base).evalObserved (armSetting defaultMenu main true) unit (output main)))) =
      contrast (LatentRootNative.decodeNoise base unit)
  rw [LatentRootNative.evalObserved base (armSetting defaultMenu main false) unit,
    LatentRootNative.evalObserved base (armSetting defaultMenu main true) unit]
  change singletonEvent true (Bool.xor _ _) = passes true (p.leftResponse model.toLatentRootSCM _)
  rw [← leftResponse_restricted defaultMenu main proxy different model _ false,
    ← leftResponse_restricted defaultMenu main proxy different model _ true]
  unfold passes
  cases Bool.xor (p.leftResponse model.toLatentRootSCM (LatentRootNative.decodeNoise base unit) false)
    (p.leftResponse model.toLatentRootSCM (LatentRootNative.decodeNoise base unit) true) <;> rfl

/-- Use the left input as the observed setting driver. Neither output
may share a latent source with that driver. -/
def driver (main proxy : Fin count) (different : main ≠ proxy)
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (leftSeparate : graph.bidirected (input main).castSucc (output main).castSucc = false)
    (rightSeparate : graph.bidirected (input main).castSucc (Fin.last (signature defaultMenu count).count) = false) :
    (pair defaultMenu main proxy different).Driver graph where
  node := (input main).castSucc
  read := fun value => cast (valueInput main) (cast ((spec defaultMenu proxy).value_oldNode (input main)) value)
  root := fun parent => TerminalVariableSpec.terminalCases
    (motive := fun node => (spec defaultMenu proxy).extendSignature.directed node (input main).castSucc = false)
    (TerminalVariableSpec.directed_new_old _ _)
    (fun old => (TerminalVariableSpec.directed_old_old _ _ _).trans (input_root defaultMenu main old))
    parent
  leftAway := (pair defaultMenu main proxy different).leftOutputAway.1.symm
  rightAway := (pair defaultMenu main proxy different).rightOutputAway.1.symm
  leftSeparate := leftSeparate
  rightSeparate := rightSeparate

/-- The input vector in the complete menu reference has the declared
setting law. This marginal does not depend on the report quotas. -/
theorem reference_settings (law : MenuLaw count menus) (event : Event (Word count)) :
    ((MenuNative.reference defaultMenu law).probVal
      (fun observed => event (decodeObservation defaultMenu observed).1.2)).Equiv
      (law.settings.probVal event) := by
  refine QProb.equiv_trans (law.reference.map_probVal (encodeObservation defaultMenu) _) ?_
  refine QProb.equiv_trans (law.reference.probVal_congr _ (fun view => event view.1.2)
    (fun view => by rw [decode_encode])) ?_
  refine QProb.equiv_trans ((law.context.product (law.reportTable.product (fairSigns count))).map_probVal
    law.referenceRead (fun view => event view.1.2)) ?_
  refine QProb.equiv_trans ((law.context.product _).probVal_congr _
    (fun unit => event unit.1.2 && topEvent unit.2) (fun unit => (Bool.and_true _).symm)) ?_
  refine QProb.equiv_trans (law.context.product_probVal _ (fun context => event context.2) topEvent) ?_
  have settings : (law.context.probVal (fun context => event context.2)).Equiv (law.settings.probVal event) := by
    refine QProb.equiv_trans (law.context.probVal_congr _
      (fun context => topEvent context.1 && event context.2) (fun unit => (Bool.true_and _).symm)) ?_
    refine QProb.equiv_trans (law.selector.product_probVal law.settings topEvent event) ?_
    exact QProb.equiv_trans (QProb.mul_congr law.selector.normalization (QProb.equiv_refl _)) (QProb.one_mul _)
  exact QProb.equiv_trans (QProb.mul_congr settings ((law.reportTable.product (fairSigns count)).normalization))
    (QProb.mul_one _)

/-- Adding the copied output retains the entire input setting marginal. -/
theorem copied_reference_settings (law : MenuLaw count menus) (main proxy : Fin count)
    (event : Event (Word count)) :
    ((reference defaultMenu law main proxy).probVal
      (fun observed => event (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment observed)).1.2)).Equiv
      (law.settings.probVal event) := by
  let old := MenuNative.reference defaultMenu law
  let extendedEvent : Event (spec defaultMenu proxy).extendSignature.Assignment :=
    fun observed => event (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment observed)).1.2
  refine QProb.equiv_trans (old.map_probVal (attach defaultMenu main proxy) extendedEvent) ?_
  refine QProb.equiv_trans (old.probVal_congr _ (fun obs => event (decodeObservation defaultMenu obs).1.2) ?_) ?_
  · intro observed
    have same : (spec defaultMenu proxy).restrictAssignment (attach defaultMenu main proxy observed) = observed := by
      funext i
      exact (spec defaultMenu proxy).restrict_extendAssignment _ _ i
    change event (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment
      (attach defaultMenu main proxy observed))).1.2 = _
    rw [same]
  · exact reference_settings defaultMenu law event

private theorem violation_eq_readings (main proxy : Fin count) (different : main ≠ proxy)
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (leftSeparate : graph.bidirected (input main).castSucc (output main).castSucc = false)
    (rightSeparate : graph.bidirected (input main).castSucc (Fin.last (signature defaultMenu count).count) = false)
    (observed : (signature defaultMenu count).Assignment) :
    CopiedInputs.Driver.violation (pair defaultMenu main proxy different)
      (driver defaultMenu main proxy different graph leftSeparate rightSeparate) (attach defaultMenu main proxy observed) =
      !(cast (valueInput proxy) (observed (input proxy)) == cast (valueInput main) (observed (input main))) := by
  let extension := spec defaultMenu proxy
  let copied := attach defaultMenu main proxy observed
  let p := pair defaultMenu main proxy different
  let leftBit := cast (valueInput main) (observed (input main))
  let rightBit := cast (valueInput proxy) (observed (input proxy))
  let value := cast (valueOutput main) (observed (output main))
  have toOld (i : Node count) :
      cast (extension.value_oldNode i) (copied i.castSucc) = observed i :=
    extension.restrict_extendAssignment _ _ i
  have leftEq : copied p.leftInput = p.leftValue leftBit := by
    change copied (input main).castSucc = cast (extension.value_oldNode (input main)).symm
      (cast (valueInput main).symm leftBit)
    have translated := congrArg (cast (extension.value_oldNode (input main)).symm) (toOld (input main))
    simpa only [TerminalVariableSpec.cast_symm_cast, leftBit] using translated
  have rightEq : copied p.rightInput = p.rightValue rightBit := by
    change copied (input proxy).castSucc = cast (extension.value_oldNode (input proxy)).symm
      (cast (valueInput proxy).symm rightBit)
    have translated := congrArg (cast (extension.value_oldNode (input proxy)).symm) (toOld (input proxy))
    simpa only [TerminalVariableSpec.cast_symm_cast, rightBit] using translated
  have leftReply : p.leftRead (copied p.leftOutput) = value :=
    congrArg (cast (valueOutput main)) (toOld (output main))
  have rightReply : p.rightRead (copied p.rightOutput) = value := by
    change cast extension.value_newNode ((extension.extendAssignment observed value) (Fin.last _)) = value
    simp only [TerminalVariableSpec.extendAssignment, FiniteProduct.extend_last, TerminalVariableSpec.cast_symm_cast]
  have driverRead : (driver defaultMenu main proxy different graph leftSeparate rightSeparate).read
      (copied (input main).castSucc) = leftBit :=
    congrArg (cast (valueInput main)) (toOld (input main))
  let monitor := driver defaultMenu main proxy different graph leftSeparate rightSeparate
  let setting := monitor.read (copied (input main).castSucc)
  change ((!(copied p.leftInput == p.leftValue setting)) ||
    (!(copied p.rightInput == p.rightValue setting)) || p.readParity true copied) = !(rightBit == leftBit)
  have read_eq : setting = leftBit := driverRead
  rw [read_eq, leftEq, rightEq]
  have noMismatch : (false == true) = false := rfl
  simp only [CopiedInputs.readParity, leftReply, rightReply, Bool.xor_self, noMismatch, beq_self_eq_true,
    Bool.not_true, Bool.false_or, Bool.or_false]
  have injective {a b : Bool} (same : p.rightValue a = p.rightValue b) : a = b := by
    have read := congrArg (fun value => cast (valueInput proxy) (cast (extension.value_oldNode (input proxy)) value)) same
    simpa only [p, pair, TerminalVariableSpec.cast_symm_cast] using read
  have compared : (p.rightValue rightBit == p.rightValue leftBit) = (rightBit == leftBit) :=
    Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨injective, congrArg p.rightValue⟩)
  rw [compared]

theorem fitted_driver_tests (law : MenuLaw count menus) (main proxy : Fin count)
    (different : main ≠ proxy) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv ((reference defaultMenu law main proxy).probVal event))
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (leftSeparate : graph.bidirected (input main).castSucc (output main).castSucc = false)
    (rightSeparate : graph.bidirected (input main).castSucc (Fin.last (signature defaultMenu count).count) = false) :
    let monitor := driver defaultMenu main proxy different graph leftSeparate rightSeparate
    (model.observationalValue monitor.violation).num = 0 ∧
      ∀ bit, 0 < (model.observationalValue (fun result => monitor.read (result monitor.node) == bit)).num := by
  let monitor := driver defaultMenu main proxy different graph leftSeparate rightSeparate
  let off := fun word : Word count => !(word proxy == word main)
  have conflict : ((reference defaultMenu law main proxy).probVal monitor.violation).Equiv
      (law.settings.probVal off) := by
    let original := MenuNative.reference defaultMenu law
    let readInputs : Event (spec defaultMenu proxy).extendSignature.Assignment := fun result =>
      off (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment result)).1.2
    refine QProb.equiv_trans (original.map_probVal (attach defaultMenu main proxy) monitor.violation) ?_
    refine QProb.equiv_trans (original.probVal_congr _ (fun old => readInputs (attach defaultMenu main proxy old)) ?_) ?_
    · intro old
      have same : (spec defaultMenu proxy).restrictAssignment (attach defaultMenu main proxy old) = old := by
        funext i
        exact (spec defaultMenu proxy).restrict_extendAssignment _ _ i
      change CopiedInputs.Driver.violation (pair defaultMenu main proxy different) monitor
        (attach defaultMenu main proxy old) =
        off (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment (attach defaultMenu main proxy old))).1.2
      rw [same]
      exact violation_eq_readings defaultMenu main proxy different graph leftSeparate rightSeparate old
    · exact QProb.equiv_trans (QProb.equiv_symm (original.map_probVal (attach defaultMenu main proxy) readInputs))
        (copied_reference_settings defaultMenu law main proxy off)
  constructor
  · apply (QProb.equiv_num_zero_iff (QProb.equiv_trans (observed _) conflict)).mpr
    rw [settings]
    rfl
  · intro bit
    have level : (model.observationalValue (fun result => monitor.read (result monitor.node) == bit)).Equiv
        (law.settings.probVal (fun word => word main == bit)) :=
      QProb.equiv_trans (observed _)
        (copied_reference_settings defaultMenu law main proxy (fun word => word main == bit))
    exact (QProb.equiv_num_pos_iff level).mpr (settings ▸ MenuLaw.endpointSettings_positive main bit)

/-- At each setting the advertised factual replies are the same fair
sign. The choice of report and its quotas can affect other readouts but
leave this pair and its independence from the setting unchanged. -/
theorem reference_copied_readout (law : MenuLaw count menus) (main proxy : Fin count)
    (different : main ≠ proxy) (bit : Bool) (score : Bool → Bool → Bool) :
    let extension := spec defaultMenu proxy
    ((reference defaultMenu law main proxy).probVal (fun result =>
      (cast (valueInput main) (extension.restrictAssignment result (input main)) == bit) &&
        (pair defaultMenu main proxy different).readOutputs score result)).Equiv
      ((law.settings.probVal (fun word => word main == bit)).mul
        (fairBit.probVal (fun reply => score reply reply))) := by
  let extension := spec defaultMenu proxy
  let p := pair defaultMenu main proxy different
  let observed := fun result : extension.extendSignature.Assignment =>
    (cast (valueInput main) (extension.restrictAssignment result (input main)) == bit) && p.readOutputs score result
  let viewEvent := fun view : MenuObservation count menus =>
    (view.1.2 main == bit) && score (view.2.1 main) (view.2.1 main)
  let signEvent := fun signs : Word count => score (signs main) (signs main)
  change ((reference defaultMenu law main proxy).probVal observed).Equiv _
  refine QProb.equiv_trans ((MenuNative.reference defaultMenu law).map_probVal
    (attach defaultMenu main proxy) observed) ?_
  refine QProb.equiv_trans (law.reference.map_probVal (encodeObservation defaultMenu) _) ?_
  refine QProb.equiv_trans (law.reference.probVal_congr _ viewEvent (fun view => ?_)) ?_
  · let old := encodeObservation defaultMenu view
    let copied := attach defaultMenu main proxy old
    have toOld (i : Node count) : extension.restrictAssignment copied i = old i :=
      extension.restrict_extendAssignment _ _ i
    have decode := decode_encode defaultMenu view
    have setting : cast (valueInput main) (old (input main)) = view.1.2 main :=
      congrArg (fun measured : MenuObservation count menus => measured.1.2 main) decode
    have reply : cast (valueOutput main) (old (output main)) = view.2.1 main :=
      congrArg (fun measured : MenuObservation count menus => measured.2.1 main) decode
    have leftReply : p.leftRead (copied p.leftOutput) = view.2.1 main :=
      (congrArg (cast (valueOutput main)) (toOld (output main))).trans reply
    have rightReply : p.rightRead (copied p.rightOutput) = view.2.1 main := by
      change cast extension.value_newNode ((extension.extendAssignment old
        (cast (valueOutput main) (old (output main)))) (Fin.last _)) = _
      simpa only [TerminalVariableSpec.extendAssignment, FiniteProduct.extend_last,
        TerminalVariableSpec.cast_symm_cast] using reply
    change ((cast (valueInput main) (extension.restrictAssignment copied (input main)) == bit) &&
      p.readOutputs score copied) = viewEvent view
    unfold CopiedInputs.readOutputs viewEvent
    rw [toOld, setting, leftReply, rightReply]
  · refine QProb.equiv_trans ((law.context.product (law.reportTable.product (fairSigns count))).map_probVal
      law.referenceRead viewEvent) ?_
    refine QProb.equiv_trans (law.context.product_probVal (law.reportTable.product (fairSigns count))
      (fun context => context.2 main == bit) (fun unit => signEvent unit.2)) ?_
    have setting : (law.context.probVal (fun context => context.2 main == bit)).Equiv
        (law.settings.probVal (fun word => word main == bit)) := by
      refine QProb.equiv_trans (law.context.probVal_congr _
        (fun context => topEvent context.1 && (context.2 main == bit)) (fun _ => rfl)) ?_
      refine QProb.equiv_trans (law.selector.product_probVal law.settings topEvent (fun word => word main == bit)) ?_
      exact QProb.equiv_trans (QProb.mul_congr law.selector.normalization (QProb.equiv_refl _)) (QProb.one_mul _)
    apply QProb.mul_congr setting
    refine QProb.equiv_trans ((law.reportTable.product (fairSigns count)).probVal_congr _
      (fun unit => topEvent unit.1 && signEvent unit.2) (fun _ => rfl)) ?_
    refine QProb.equiv_trans (law.reportTable.product_probVal (fairSigns count) topEvent signEvent) ?_
    refine QProb.equiv_trans (QProb.mul_congr law.reportTable.normalization (QProb.equiv_refl _)) ?_
    exact QProb.equiv_trans (QProb.one_mul _)
      (FiniteProduct.record_coordinate_probVal count Bool (fun _ => fairBit) main (fun reply => score reply reply))

/-- The synchronized rows have the same fair marginal in every fit.
After splitting the inputs each output keeps its own marginal, so the
selected literal cylinder has half the previously measured parity risk. -/
theorem fitted_split_offDiagonal (law : MenuLaw count menus) (main proxy : Fin count)
    (different : main ≠ proxy) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv ((reference defaultMenu law main proxy).probVal event))
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = graph.bidirected i j)
    (leftSeparate : graph.bidirected (input main).castSucc (output main).castSucc = false)
    (rightSeparate : graph.bidirected (input main).castSucc (Fin.last (signature defaultMenu count).count) = false) :
    let p := pair defaultMenu main proxy different
    (model.interventionalValue (p.setting false true) p.offDiagonal).Equiv
      (QProb.mul ⟨1, 2, by decide⟩ (model.interventionalValue (p.setting false true) (p.readParity true))) := by
  let p := pair defaultMenu main proxy different
  let monitor := driver defaultMenu main proxy different graph leftSeparate rightSeparate
  obtain ⟨zero, live⟩ := fitted_driver_tests defaultMenu law main proxy different settings model observed
    graph leftSeparate rightSeparate
  have row (bit : Bool) (score : Bool → Bool → Bool) :
      (model.interventionalValue (p.setting bit bit) (p.readOutputs score)).Equiv
        (fairBit.probVal (fun reply => score reply reply)) := by
    have actual := p.synchronized_readout_factor model projected monitor zero bit score
    let level := fun result : (spec defaultMenu proxy).extendSignature.Assignment =>
      monitor.read (result monitor.node) == bit
    have levelEq : (model.observationalValue level).Equiv (law.settings.probVal (fun word => word main == bit)) :=
      QProb.equiv_trans (observed level)
        (copied_reference_settings defaultMenu law main proxy (fun word => word main == bit))
    have fitted := QProb.equiv_trans (observed (fun result => level result && p.readOutputs score result))
      (reference_copied_readout defaultMenu law main proxy different bit score)
    exact FixedMeasurementArithmetic.mul_cancel_positive (live bit)
      (QProb.equiv_trans (QProb.equiv_symm actual) (QProb.equiv_trans fitted
        (QProb.mul_congr (QProb.equiv_symm levelEq) (QProb.equiv_refl _))))
  have split := p.nativeSplit_marginals model
  apply p.offDiagonal_eq_half_parity (model.interventionalDist (p.setting false true))
  exact QProb.equiv_trans (QProb.equiv_trans split.1 (row false (fun left _ => left)))
    (QProb.equiv_symm (QProb.equiv_trans split.2 (row true (fun _ right => right))))

/-- The synchronized endpoint reference supplies the copy and support
tests. Thus a fit on any projected graph with the two driver
separations measures the old contrast by one split intervention. -/
theorem fitted_split_risk (law : MenuLaw count menus) (main proxy : Fin count)
    (different : main ≠ proxy) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv ((reference defaultMenu law main proxy).probVal event))
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = graph.bidirected i j)
    (leftSeparate : graph.bidirected (input main).castSucc (output main).castSucc = false)
    (rightSeparate : graph.bidirected (input main).castSucc (Fin.last (signature defaultMenu count).count) = false) :
    (model.interventionalValue ((pair defaultMenu main proxy different).setting false true)
      ((pair defaultMenu main proxy different).readParity true)).Equiv
    ((LatentRootNative.model (restricted defaultMenu proxy model)).prior.probVal
      (fun unit => singletonEvent true (armResponseParity defaultMenu
        (LatentRootNative.model (restricted defaultMenu proxy model)) main unit))) := by
  obtain ⟨zero, live⟩ :=
    fitted_driver_tests defaultMenu law main proxy different settings model observed graph leftSeparate rightSeparate
  exact split_risk_eq_restricted_parity defaultMenu main proxy different model graph projected
    (driver defaultMenu main proxy different graph leftSeparate rightSeparate) zero live

end Thesis.Causality.ResponseParityMeasurement.MenuNative.CopiedReadout
