import Thesis.CausalTransport.ResponseParityMenuCopiedReadout
import Thesis.CausalTransport.HiddenDAGSemantics
import Thesis.Causality.ObservationalEvaluation
import Thesis.Probability.FiniteProductReplacement

namespace Thesis.Causality.ResponseParityMeasurement.MenuNative.CopiedReadout

open Probability FiniteProbRecord TerminalVariableSpec

/-!
# Literal kernel syntax for the copied-input readout

The reference assignment supplies both hard settings and one joint
off-diagonal result. An action-free expression reads the observed input
at the same reference. Its denominator is the entire observation and
its fifth power evaluates to `1/32` under the endpoint setting law.
-/

variable {count menus : Nat} (defaultMenu : Fin menus) (main proxy : Fin count) (different : main ≠ proxy)

private def splitAction : HardIntervention (spec defaultMenu proxy).extendSignature :=
  (pair defaultMenu main proxy different).setting false true

private def outcome : NodeSet (spec defaultMenu proxy).extendSignature :=
  let pair := pair defaultMenu main proxy different
  NodeSet.union (NodeSet.singleton pair.leftOutput) (NodeSet.singleton pair.rightOutput)

/-- The conditioning set is empty. The two action coordinates and the
single joint outcome label are specified by `queryReference`. -/
def source : Kernel (spec defaultMenu proxy).extendSignature :=
  ⟨outcome defaultMenu main proxy different, (splitAction defaultMenu main proxy different).targets, NodeSet.empty⟩

private def leftFalse :
    (spec defaultMenu proxy).extendSignature.Value (pair defaultMenu main proxy different).leftOutput :=
  let extension := spec defaultMenu proxy
  cast (extension.value_oldNode (MenuNative.output main)).symm
    (cast (MenuNative.valueOutput main).symm false)

private def rightTrue :
    (spec defaultMenu proxy).extendSignature.Value (pair defaultMenu main proxy different).rightOutput :=
  cast (spec defaultMenu proxy).value_newNode.symm true

/-- One complete reference supplies both forced settings and the one
selected output pair. Unmentioned coordinates are immaterial. -/
def queryReference : (spec defaultMenu proxy).extendSignature.Assignment :=
  let pair := pair defaultMenu main proxy different
  let outputs := FiniteProduct.replaceCoordinate pair.rightOutput (rightTrue defaultMenu main proxy different)
    (FiniteProduct.replaceCoordinate pair.leftOutput (leftFalse defaultMenu main proxy different) (spec defaultMenu proxy).extendSignature.defaultValue)
  (splitAction defaultMenu main proxy different).referenceFor outputs

private theorem left_input_forced :
    let pair := pair defaultMenu main proxy different
    (splitAction defaultMenu main proxy different).value pair.leftInput = some (pair.leftValue false) := by
  dsimp only
  exact (HardIntervention.set_away_from_target _ _ _ _ (pair defaultMenu main proxy different).inputsDistinct).trans
    (HardIntervention.set_at_target _ _ _)

private theorem query_left_input :
    queryReference defaultMenu main proxy different (pair defaultMenu main proxy different).leftInput = (pair defaultMenu main proxy different).leftValue false := by
  unfold queryReference HardIntervention.referenceFor
  rw [left_input_forced defaultMenu main proxy different]

private theorem outputs_distinct :
    (pair defaultMenu main proxy different).leftOutput ≠ (pair defaultMenu main proxy different).rightOutput := by
  intro same
  have values := congrArg Fin.val same
  exact (Nat.ne_of_lt (MenuNative.output main).isLt) values

private theorem query_left_output :
    queryReference defaultMenu main proxy different (pair defaultMenu main proxy different).leftOutput = leftFalse defaultMenu main proxy different := by
  let pair := pair defaultMenu main proxy different
  change (pair.setting false true).referenceFor _ pair.leftOutput = _
  have unforced : (pair.setting false true).value pair.leftOutput = none :=
    (HardIntervention.set_away_from_target _ _ _ _ pair.leftOutputAway.2).trans
      (HardIntervention.set_away_from_target _ _ _ _ pair.leftOutputAway.1)
  rw [HardIntervention.referenceFor, unforced]
  exact (FiniteProduct.replaceCoordinate_other _ _ _ _ (outputs_distinct defaultMenu main proxy different)).trans
    (FiniteProduct.replaceCoordinate_chosen _ _ _)

private theorem query_right_output :
    queryReference defaultMenu main proxy different (pair defaultMenu main proxy different).rightOutput = rightTrue defaultMenu main proxy different := by
  let pair := pair defaultMenu main proxy different
  change (pair.setting false true).referenceFor _ pair.rightOutput = _
  have unforced : (pair.setting false true).value pair.rightOutput = none :=
    (HardIntervention.set_away_from_target _ _ _ _ pair.rightOutputAway.2).trans
      (HardIntervention.set_away_from_target _ _ _ _ pair.rightOutputAway.1)
  rw [HardIntervention.referenceFor, unforced]
  exact FiniteProduct.replaceCoordinate_chosen _ _ _

private theorem decide_read {A B : Type} [DecidableEq A] (first : A = B) (second : B = Bool)
    (value : A) (bit : Bool) :
    decide (value = cast first.symm (cast second.symm bit)) = (cast second (cast first value) == bit) := by
  cases first
  cases second
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, beq_iff_eq]
  rfl

private theorem empty_condition {S : ObservedSignature} (kernel : Kernel S) (reference : S.Assignment)
    (empty : kernel.condition = NodeSet.empty) : kernel.conditionEvent reference = topEvent := by
  funext sample
  change Kernel.agreesOn kernel.condition reference sample = true
  rw [empty]
  exact (finAll_eq_true_iff ..).mpr (fun _ => rfl)

/-- The literal kernel's numerator event is the selected off-diagonal
cell, with no summation over the other disagreeing outcome. -/
theorem literal_event :
    (source defaultMenu main proxy different).numeratorEvent (queryReference defaultMenu main proxy different) = (pair defaultMenu main proxy different).offDiagonal := by
  let pair := pair defaultMenu main proxy different
  funext sample
  change (Kernel.agreesOn (outcome defaultMenu main proxy different) (queryReference defaultMenu main proxy different) sample &&
    (source defaultMenu main proxy different).conditionEvent (queryReference defaultMenu main proxy different) sample) = _
  rw [empty_condition (source defaultMenu main proxy different) _ rfl]
  change (Kernel.agreesOn (outcome defaultMenu main proxy different) (queryReference defaultMenu main proxy different) sample && true) = _
  rw [Bool.and_true]
  unfold outcome
  rw [Kernel.agreesOn_union, Kernel.agreesOn_singleton, Kernel.agreesOn_singleton,
    query_left_output, query_right_output]
  let extension := spec defaultMenu proxy
  have left : decide (sample pair.leftOutput = leftFalse defaultMenu main proxy different) =
      (pair.leftRead (sample pair.leftOutput) == false) :=
    decide_read (extension.value_oldNode (MenuNative.output main))
      (MenuNative.valueOutput main) (sample pair.leftOutput) false
  have right : decide (sample pair.rightOutput = rightTrue defaultMenu main proxy different) =
      (pair.rightRead (sample pair.rightOutput) == true) :=
    decide_read rfl extension.value_newNode (sample pair.rightOutput) true
  -- The two declared Boolean alphabets are the only casts in this comparison.
  change (decide (sample pair.leftOutput = _) && decide (sample pair.rightOutput = _)) = pair.offDiagonal sample
  rw [left, right]
  unfold CopiedInputs.offDiagonal CopiedInputs.readOutputs
  cases pair.leftRead (sample pair.leftOutput) <;> cases pair.rightRead (sample pair.rightOutput) <;> rfl

private def unconditionalValue {A : Type} (record : FiniteProbRecord A) (event : Event A) :
    ProbabilityResult.Equivalent
      (ProbabilityResult.divide (some (record.probVal event)) (some (record.probVal topEvent)))
      (some (record.probVal event)) := by
  have positive : 0 < (record.probVal topEvent).num := by
    change 0 < eventMass record.atoms topEvent
    rw [eventMass_top, record.total_mass]
    exact record.den_pos
  simp only [ProbabilityResult.divide, dif_pos positive]
  exact .value (QProb.div_equiv_of_den_equiv_one _ _ _ record.normalization)

/-- The native kernel evaluator reads the actual off-diagonal event under
one split intervention. The empty conditioner is supported in every fit. -/
def source_value {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection) :
    ProbabilityResult.Equivalent
      (model.termDenote (.kernel (source defaultMenu main proxy different)) (queryReference defaultMenu main proxy different))
      (some (model.interventionalValue (splitAction defaultMenu main proxy different)
        (pair defaultMenu main proxy different).offDiagonal)) := by
  have acts : (source defaultMenu main proxy different).hasAction = true := by
    apply (finAny_eq_true_iff _).mpr
    exact ⟨(pair defaultMenu main proxy different).leftInput, by
      simp only [source, HardIntervention.targets, left_input_forced, Option.isSome_some]⟩
  have action : (source defaultMenu main proxy different).intervention (queryReference defaultMenu main proxy different) =
      (splitAction defaultMenu main proxy different).value :=
    HardIntervention.intervention_referenceFor _ _ _ _
  change ProbabilityResult.Equivalent (model.kernelDenote _ _) _
  rw [FiniteHiddenDAGSCM.kernelDenote, FiniteHiddenDAGSCM.kernelDistribution, if_pos acts, action,
    empty_condition (source defaultMenu main proxy different) _ rfl, literal_event]
  exact unconditionalValue _ _

private def half : QProb := ⟨1, 2, by decide⟩

private def inputKernel : Kernel (spec defaultMenu proxy).extendSignature :=
  ⟨NodeSet.singleton (pair defaultMenu main proxy different).leftInput, NodeSet.empty, NodeSet.empty⟩

/-- The advertised observational expression reads the left setting
probability at `false` and raises it to the fifth power. -/
def formula : ProbabilityTerm (spec defaultMenu proxy).extendSignature :=
  let read := ProbabilityTerm.kernel (inputKernel defaultMenu main proxy different)
  let square := ProbabilityTerm.multiply read read
  .multiply (.multiply square square) read

theorem formula_actionFree : (formula defaultMenu main proxy different).ActionFree :=
  ⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => rfl⟩⟩, fun _ => rfl⟩

private def signal_value (law : MenuLaw count menus) (settings : law.settings = MenuLaw.endpointSettings count) :
    ProbabilityResult.Equivalent
      ((ProbabilityTerm.kernel (inputKernel defaultMenu main proxy different)).observationalDenote (reference defaultMenu law main proxy) (queryReference defaultMenu main proxy different))
      (some half) := by
  let extension := spec defaultMenu proxy
  let inputEvent := fun sample : (spec defaultMenu proxy).extendSignature.Assignment =>
    cast (MenuNative.valueInput main) (extension.restrictAssignment sample (MenuNative.input main)) == false
  have observed : ((reference defaultMenu law main proxy).probVal inputEvent).Equiv half := by
    have marginal := copied_reference_settings defaultMenu law main proxy (fun word => word main == false)
    refine QProb.equiv_trans marginal ?_
    rw [settings]
    rfl
  have numerator : (inputKernel defaultMenu main proxy different).numeratorEvent (queryReference defaultMenu main proxy different) = inputEvent := by
    funext sample
    change (Kernel.agreesOn (NodeSet.singleton _) (queryReference defaultMenu main proxy different) sample &&
      (inputKernel defaultMenu main proxy different).conditionEvent (queryReference defaultMenu main proxy different) sample) = _
    rw [empty_condition (inputKernel defaultMenu main proxy different) _ rfl]
    change (Kernel.agreesOn (NodeSet.singleton _) (queryReference defaultMenu main proxy different) sample && true) = _
    rw [Bool.and_true, Kernel.agreesOn_singleton, query_left_input]
    exact decide_read (extension.value_oldNode (MenuNative.input main))
      (MenuNative.valueInput main) (sample (pair defaultMenu main proxy different).leftInput) false
  have actionFree : (inputKernel defaultMenu main proxy different).hasAction = false := by
    unfold Kernel.hasAction
    exact (finAny_eq_false_iff _).mpr (fun _ => rfl)
  simp only [ProbabilityTerm.observationalDenote, actionFree, Bool.false_eq_true, if_false,
    numerator, empty_condition (inputKernel defaultMenu main proxy different) _ rfl]
  exact ProbabilityResult.trans (unconditionalValue _ _) (.value observed)

/-- The printed expression is defined and equals `1/32` on the exact
compiled observational law, regardless of rational solvability. -/
def formula_value (law : MenuLaw count menus) (settings : law.settings = MenuLaw.endpointSettings count) :
    ProbabilityResult.Equivalent ((formula defaultMenu main proxy different).observationalDenote (reference defaultMenu law main proxy) (queryReference defaultMenu main proxy different))
      (some ⟨1, 32, by decide⟩) := by
  have observed := signal_value defaultMenu main proxy different law settings
  let square := ProbabilityResult.multiply_congr observed observed
  have fifth := ProbabilityResult.multiply_congr (ProbabilityResult.multiply_congr square square) observed
  exact ProbabilityResult.trans fifth (.value (by decide))


end Thesis.Causality.ResponseParityMeasurement.MenuNative.CopiedReadout
