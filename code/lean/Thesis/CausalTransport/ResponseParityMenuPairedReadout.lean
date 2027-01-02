import Thesis.CausalTransport.ResponseParityMenuCopiedReadout

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative.PairedReadout

open Probability FiniteProbRecord

variable {count menus : Nat} (defaultMenu : Fin menus)

/-!
# Observe two copied responses through one terminal readout

Each component retains its own original response and reads the same
proxy input. A fitted model has an arbitrary pair-valued mechanism.
Equality of each component with its original reply is imposed only
by the factual reference and carried to the split experiment by the
copied-input theorem.
-/

def component (side : Bool) (value : Bool × Bool) : Bool :=
  if side then value.2 else value.1

def arm {n : Nat} (first second : Fin n) (side : Bool) : Fin n :=
  if side then second else first

@[simp] theorem component_pair (first second : Bool) (side : Bool) :
    component side (first, second) = if side then second else first := by
  cases side <;> rfl

def spec (proxy : Fin count) : TerminalVariableSpec (signature defaultMenu count) where
  Value := Bool × Bool
  valueEnumeration := [(false, false), (false, true), (true, false), (true, true)]
  value_complete := fun ⟨left, right⟩ => by cases left <;> cases right <;> decide
  value_nodup := by decide
  defaultValue := (false, false)
  valueDecidableEq := inferInstance
  parents := NodeSet.singleton (input proxy)
  mechanism := fun _ => (false, false)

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
def pair (first second proxy : Fin count) (side : Bool) (different : arm first second side ≠ proxy) :
    CopiedInputs (spec defaultMenu proxy).extendSignature :=
  let main := arm first second side
  {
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
    rightRead := fun value => component side (cast ((spec defaultMenu proxy).value_newNode) value)
  }

section SplitAction

variable (first second proxy : Fin count)
  (different : ∀ side, arm first second side ≠ proxy)
  (distinct : first ≠ second)

local notation "copyAt(" side ")" => pair defaultMenu first second proxy side (different side)

/-- Force both original settings low and the shared proxy high. -/
def splitAction : HardIntervention (spec defaultMenu proxy).extendSignature :=
  ((copyAt(false)).setting false true).set (copyAt(true)).leftInput ((copyAt(true)).leftValue false)

local notation "split" => splitAction defaultMenu first second proxy different

include distinct in
private theorem leftInputsDistinct : (copyAt(false)).leftInput ≠ (copyAt(true)).leftInput := by
  intro same
  apply distinct
  exact Fin.ext (congrArg (fun node : Fin (spec defaultMenu proxy).extendSignature.count => node.val) same)

private theorem proxy_ne_second : (copyAt(false)).rightInput ≠ (copyAt(true)).leftInput :=
  (copyAt(true)).inputsDistinct.symm

include distinct in
theorem left_forced (side : Bool) : (split).value (copyAt(side)).leftInput =
    some ((copyAt(side)).leftValue false) := by
  cases side
  · unfold splitAction
    rw [HardIntervention.set_away_from_target _ _ _ _ (leftInputsDistinct defaultMenu first second proxy different distinct)]
    exact (HardIntervention.set_away_from_target _ _ _ _ (copyAt(false)).inputsDistinct).trans
      (HardIntervention.set_at_target _ _ _)
  · exact HardIntervention.set_at_target _ _ _

theorem right_forced (side : Bool) : (split).value (copyAt(side)).rightInput =
    some ((copyAt(side)).rightValue true) := by
  change (split).value (copyAt(false)).rightInput = some ((copyAt(false)).rightValue true)
  unfold splitAction
  rw [HardIntervention.set_away_from_target _ _ _ _ (proxy_ne_second defaultMenu first second proxy different)]
  exact HardIntervention.set_at_target _ _ _

private theorem unforced_of_index (node : Fin (spec defaultMenu proxy).extendSignature.count)
    (bound : count ≤ node.val) : (split).value node = none := by
  have away (side : Bool) : node ≠ (copyAt(side)).leftInput := by
    intro same
    have values := congrArg (fun target : Fin (spec defaultMenu proxy).extendSignature.count => target.val) same
    change node.val = (arm first second side).val at values
    rw [values] at bound
    exact (Nat.not_lt_of_ge bound) (arm first second side).isLt
  have proxyAway : node ≠ (copyAt(false)).rightInput := by
    intro same
    have values := congrArg (fun target : Fin (spec defaultMenu proxy).extendSignature.count => target.val) same
    change node.val = proxy.val at values
    rw [values] at bound
    exact (Nat.not_lt_of_ge bound) proxy.isLt
  unfold splitAction CopiedInputs.setting
  rw [HardIntervention.set_away_from_target _ _ _ _ (away true),
    HardIntervention.set_away_from_target _ _ _ _ proxyAway,
    HardIntervention.set_away_from_target _ _ _ _ (away false)]
  rfl

theorem left_free (side : Bool) : (split).value (copyAt(side)).leftOutput = none :=
  unforced_of_index defaultMenu first second proxy different _ (Nat.le_add_right _ _)

theorem right_free (side : Bool) : (split).value (copyAt(side)).rightOutput = none :=
  unforced_of_index defaultMenu first second proxy different _ (by change count ≤ count + count + 1 + 1; omega)

theorem selector_free : (split).value (selector count).castSucc = none :=
  unforced_of_index defaultMenu first second proxy different _ (Nat.le_add_right _ _)

theorem reporter_free : (split).value (reporter count).castSucc = none :=
  unforced_of_index defaultMenu first second proxy different _ (by change count ≤ count + count + 1; omega)

end SplitAction

/-- The selected old row, read from the assignment with the terminal copy. -/
def selected (proxy : Fin count) (sample : (spec defaultMenu proxy).extendSignature.Assignment) : Fin menus :=
  cast (valueSelector count) ((spec defaultMenu proxy).restrictAssignment sample (selector count))

/-- The decisive report requires a particular menu and label and a
failed copied parity. The three tests are evaluated on the same unit. -/
def decisiveReport (proxy : Fin count) (readout : CopiedInputs (spec defaultMenu proxy).extendSignature)
    (row : Fin menus) (label : Route count) : Event (spec defaultMenu proxy).extendSignature.Assignment :=
  fun sample =>
    (singletonEvent row (selected defaultMenu proxy sample) &&
      singletonEvent label (cast (valueReporter count)
        ((spec defaultMenu proxy).restrictAssignment sample (reporter count))).route) &&
      readout.readParity false sample

theorem selected_of_decisiveReport (proxy : Fin count)
    (readout : CopiedInputs (spec defaultMenu proxy).extendSignature)
    (row : Fin menus) (label : Route count) (sample : (spec defaultMenu proxy).extendSignature.Assignment)
    (yes : decisiveReport defaultMenu proxy readout row label sample = true) :
    selected defaultMenu proxy sample = row :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1).1

/-- The factual reference copies the observed response onto the added
output. This imposes equality in observation, even though its new
mechanism is allowed to see the other input. -/
def attach (first second proxy : Fin count) (old : (signature defaultMenu count).Assignment) :
    (spec defaultMenu proxy).extendSignature.Assignment :=
  (spec defaultMenu proxy).extendAssignment old
    (cast (valueOutput first) (old (output first)), cast (valueOutput second) (old (output second)))

def reference (law : MenuLaw count menus) (first second proxy : Fin count) :
    FiniteProbRecord (spec defaultMenu proxy).extendSignature.Assignment :=
  (MenuNative.reference defaultMenu law).map (attach defaultMenu first second proxy)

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

theorem restricted_fits (law : MenuLaw count menus) (first second proxy : Fin count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv ((reference defaultMenu law first second proxy).probVal event))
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
  refine QProb.equiv_trans ((MenuNative.reference defaultMenu law).map_probVal (attach defaultMenu first second proxy) lifted) ?_
  apply probVal_congr
  intro old
  apply congrArg event
  funext i
  exact extension.restrict_extendAssignment _ _ i

/-- Choices for the potential left response agree with those of the
old subsystem at a setting of its own input. Forcing the other input
in the synchronized experiment cannot change this evaluation. -/
theorem leftResponse_restricted (first second proxy : Fin count) (side : Bool) (different : arm first second side ≠ proxy)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (unit : model.toLatentRootSCM.latent.Assignment) (bit : Bool) :
    (pair defaultMenu first second proxy side different).leftResponse model.toLatentRootSCM unit bit =
      cast (valueOutput (arm first second side)) ((restricted defaultMenu proxy model).evalUnder
        (armSetting defaultMenu (arm first second side) bit).value unit (output (arm first second side))) := by
  let main := arm first second side
  let p := pair defaultMenu first second proxy side different
  let extension := spec defaultMenu proxy
  let both := p.setting bit bit
  let project := extension.restrictIntervention both
  let base := restricted defaultMenu proxy model
  have leftSet : both.value p.leftInput = some (p.leftValue bit) :=
    (HardIntervention.set_away_from_target _ _ _ _ p.inputsDistinct).trans
      (HardIntervention.set_at_target _ _ _)
  have oldInput : project.value (input (arm first second side)) = some (cast (valueInput (arm first second side)).symm bit) := by
    change Option.map (cast (extension.value_oldNode (input (arm first second side)))) (both.value p.leftInput) = _
    rw [leftSet]
    simp only [Option.map_some, p, pair, TerminalVariableSpec.cast_symm_cast]
  have leftFree : both.value p.leftOutput = none :=
    (HardIntervention.set_away_from_target _ _ _ _ p.leftOutputAway.2).trans
      (HardIntervention.set_away_from_target _ _ _ _ p.leftOutputAway.1)
  have oldFree : project.value (output (arm first second side)) = none := by
    change Option.map (cast (extension.value_oldNode (output (arm first second side)))) (both.value p.leftOutput) = none
    rw [leftFree]
    rfl
  have sameInput : (armSetting defaultMenu (arm first second side) bit).value (input (arm first second side)) =
      some (cast (valueInput (arm first second side)).symm bit) := HardIntervention.set_at_target _ _ _
  have sameFree : (armSetting defaultMenu (arm first second side) bit).value (output (arm first second side)) = none := by
    unfold armSetting
    rw [HardIntervention.set_away_from_target _ _ _ _ (output_away (arm first second side) (arm first second side))]
    rfl
  change cast (valueOutput (arm first second side)) (extension.restrictAssignment (model.toLatentRootSCM.evalUnder both.value unit)
    (output (arm first second side))) = _
  rw [extension.restrictModel_evalUnder_restrict]
  apply congrArg (cast (valueOutput (arm first second side)))
  refine base.evalUnder_eq_of_same_forced_parents _ _ unit _ oldFree sameFree ?_ ?_
  · intro parent edge
    rw [parent_of_output defaultMenu (arm first second side) edge, oldInput]
    rfl
  · intro parent edge
    rw [parent_of_output defaultMenu (arm first second side) edge, oldInput, sameInput]

def driver (first second proxy : Fin count) (side : Bool) (different : arm first second side ≠ proxy)
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (leftSeparate : graph.bidirected (input (arm first second side)).castSucc (output (arm first second side)).castSucc = false)
    (rightSeparate : graph.bidirected (input (arm first second side)).castSucc (Fin.last (signature defaultMenu count).count) = false) :
    (pair defaultMenu first second proxy side different).Driver graph where
  node := (input (arm first second side)).castSucc
  read := fun value => cast (valueInput (arm first second side)) (cast ((spec defaultMenu proxy).value_oldNode (input (arm first second side))) value)
  root := fun parent => TerminalVariableSpec.terminalCases
    (motive := fun node => (spec defaultMenu proxy).extendSignature.directed node (input (arm first second side)).castSucc = false)
    (TerminalVariableSpec.directed_new_old _ _)
    (fun old => (TerminalVariableSpec.directed_old_old _ _ _).trans (input_root defaultMenu (arm first second side) old))
    parent
  leftAway := (pair defaultMenu first second proxy side different).leftOutputAway.1.symm
  rightAway := (pair defaultMenu first second proxy side different).rightOutputAway.1.symm
  leftSeparate := leftSeparate
  rightSeparate := rightSeparate

/-- Adding the copied output retains the entire input setting marginal. -/
theorem copied_reference_settings (law : MenuLaw count menus) (first second proxy : Fin count)
    (event : Event (Word count)) :
    ((reference defaultMenu law first second proxy).probVal
      (fun observed => event (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment observed)).1.2)).Equiv
      (law.settings.probVal event) := by
  let old := MenuNative.reference defaultMenu law
  let extendedEvent : Event (spec defaultMenu proxy).extendSignature.Assignment :=
    fun observed => event (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment observed)).1.2
  refine QProb.equiv_trans (old.map_probVal (attach defaultMenu first second proxy) extendedEvent) ?_
  refine QProb.equiv_trans (old.probVal_congr _ (fun obs => event (decodeObservation defaultMenu obs).1.2) ?_) ?_
  · intro observed
    have same : (spec defaultMenu proxy).restrictAssignment (attach defaultMenu first second proxy observed) = observed := by
      funext i
      exact (spec defaultMenu proxy).restrict_extendAssignment _ _ i
    change event (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment
      (attach defaultMenu first second proxy observed))).1.2 = _
    rw [same]
  · exact CopiedReadout.reference_settings defaultMenu law event

private theorem violation_eq_readings (first second proxy : Fin count) (side : Bool) (different : arm first second side ≠ proxy)
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (leftSeparate : graph.bidirected (input (arm first second side)).castSucc (output (arm first second side)).castSucc = false)
    (rightSeparate : graph.bidirected (input (arm first second side)).castSucc (Fin.last (signature defaultMenu count).count) = false)
    (observed : (signature defaultMenu count).Assignment) :
    CopiedInputs.Driver.violation (pair defaultMenu first second proxy side different)
      (driver defaultMenu first second proxy side different graph leftSeparate rightSeparate) (attach defaultMenu first second proxy observed) =
      !(cast (valueInput proxy) (observed (input proxy)) == cast (valueInput (arm first second side)) (observed (input (arm first second side)))) := by
  let extension := spec defaultMenu proxy
  let copied := attach defaultMenu first second proxy observed
  let p := pair defaultMenu first second proxy side different
  let leftBit := cast (valueInput (arm first second side)) (observed (input (arm first second side)))
  let rightBit := cast (valueInput proxy) (observed (input proxy))
  let value := cast (valueOutput (arm first second side)) (observed (output (arm first second side)))
  have toOld (i : Node count) :
      cast (extension.value_oldNode i) (copied i.castSucc) = observed i :=
    extension.restrict_extendAssignment _ _ i
  have leftEq : copied p.leftInput = p.leftValue leftBit := by
    change copied (input (arm first second side)).castSucc = cast (extension.value_oldNode (input (arm first second side))).symm
      (cast (valueInput (arm first second side)).symm leftBit)
    have translated := congrArg (cast (extension.value_oldNode (input (arm first second side))).symm) (toOld (input (arm first second side)))
    simpa only [TerminalVariableSpec.cast_symm_cast, leftBit] using translated
  have rightEq : copied p.rightInput = p.rightValue rightBit := by
    change copied (input proxy).castSucc = cast (extension.value_oldNode (input proxy)).symm
      (cast (valueInput proxy).symm rightBit)
    have translated := congrArg (cast (extension.value_oldNode (input proxy)).symm) (toOld (input proxy))
    simpa only [TerminalVariableSpec.cast_symm_cast, rightBit] using translated
  have leftReply : p.leftRead (copied p.leftOutput) = value :=
    congrArg (cast (valueOutput (arm first second side))) (toOld (output (arm first second side)))
  have rightReply : p.rightRead (copied p.rightOutput) = value := by
    let replies : Bool × Bool :=
      (cast (valueOutput first) (observed (output first)), cast (valueOutput second) (observed (output second)))
    have copies : component side replies = value := by cases side <;> rfl
    change component side (cast extension.value_newNode
      ((attach defaultMenu first second proxy observed) (Fin.last _))) = value
    rw [attach, TerminalVariableSpec.extendAssignment, FiniteProduct.extend_last]
    change component side (cast extension.value_newNode (cast extension.value_newNode.symm replies)) = value
    exact (congrArg (component side)
      (TerminalVariableSpec.cast_symm_cast extension.value_newNode replies)).trans copies
  have driverRead : (driver defaultMenu first second proxy side different graph leftSeparate rightSeparate).read
      (copied (input (arm first second side)).castSucc) = leftBit :=
    congrArg (cast (valueInput (arm first second side))) (toOld (input (arm first second side)))
  let monitor := driver defaultMenu first second proxy side different graph leftSeparate rightSeparate
  let setting := monitor.read (copied (input (arm first second side)).castSucc)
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

theorem fitted_driver_tests (law : MenuLaw count menus) (first second proxy : Fin count)
    (side : Bool) (different : arm first second side ≠ proxy) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv ((reference defaultMenu law first second proxy).probVal event))
    (graph : ObservedGraph (spec defaultMenu proxy).extendSignature)
    (leftSeparate : graph.bidirected (input (arm first second side)).castSucc (output (arm first second side)).castSucc = false)
    (rightSeparate : graph.bidirected (input (arm first second side)).castSucc (Fin.last (signature defaultMenu count).count) = false) :
    let monitor := driver defaultMenu first second proxy side different graph leftSeparate rightSeparate
    (model.observationalValue monitor.violation).num = 0 ∧
      ∀ bit, 0 < (model.observationalValue (fun result => monitor.read (result monitor.node) == bit)).num := by
  let monitor := driver defaultMenu first second proxy side different graph leftSeparate rightSeparate
  let off := fun word : Word count => !(word proxy == word (arm first second side))
  have conflict : ((reference defaultMenu law first second proxy).probVal monitor.violation).Equiv
      (law.settings.probVal off) := by
    let original := MenuNative.reference defaultMenu law
    let readInputs : Event (spec defaultMenu proxy).extendSignature.Assignment := fun result =>
      off (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment result)).1.2
    refine QProb.equiv_trans (original.map_probVal (attach defaultMenu first second proxy) monitor.violation) ?_
    refine QProb.equiv_trans (original.probVal_congr _ (fun old => readInputs (attach defaultMenu first second proxy old)) ?_) ?_
    · intro old
      have same : (spec defaultMenu proxy).restrictAssignment (attach defaultMenu first second proxy old) = old := by
        funext i
        exact (spec defaultMenu proxy).restrict_extendAssignment _ _ i
      change CopiedInputs.Driver.violation (pair defaultMenu first second proxy side different) monitor
        (attach defaultMenu first second proxy old) =
        off (decodeObservation defaultMenu ((spec defaultMenu proxy).restrictAssignment (attach defaultMenu first second proxy old))).1.2
      rw [same]
      exact violation_eq_readings defaultMenu first second proxy side different graph leftSeparate rightSeparate old
    · exact QProb.equiv_trans (QProb.equiv_symm (original.map_probVal (attach defaultMenu first second proxy) readInputs))
        (copied_reference_settings defaultMenu law first second proxy off)
  constructor
  · apply (QProb.equiv_num_zero_iff (QProb.equiv_trans (observed _) conflict)).mpr
    rw [settings]
    rfl
  · intro bit
    have level : (model.observationalValue (fun result => monitor.read (result monitor.node) == bit)).Equiv
        (law.settings.probVal (fun word => word (arm first second side) == bit)) :=
      QProb.equiv_trans (observed _)
        (copied_reference_settings defaultMenu law first second proxy (fun word => word (arm first second side) == bit))
    exact (QProb.equiv_num_pos_iff level).mpr (settings ▸ MenuLaw.endpointSettings_positive (arm first second side) bit)

end Thesis.Causality.ResponseParityMeasurement.MenuNative.PairedReadout
