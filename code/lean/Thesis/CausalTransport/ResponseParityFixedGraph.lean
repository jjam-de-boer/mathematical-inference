import Thesis.CausalTransport.ResponseParityCalibratedCircuit
import Thesis.CausalTransport.ResponseParityMenuCopiedWitness
import Thesis.CausalTransport.ResponseParityMenuLiteralKernel
import Thesis.CausalTransport.ProjectedHiddenDAGModels

namespace Thesis.Causality.ResponseParityMeasurement.FixedGraphCalibration

open Probability QualitativeTies FiniteProbRecord RegisterWiring CalibratedCircuit

/-!
# Fixed graph and support, with one observed calibration

Fix a polynomial with one designated rational input. Its arithmetic
instructions, observation signature, projection and literal split
kernel are chosen once. Only the probability advertised by the extra
one-arm calibration row depends on the input. Its two report labels
remain positive throughout the closed unit interval. The disabled
switch provides a fit at every input; an enabled fit exists exactly
when the instantiated polynomial has a rational root.
-/

variable (problem : ParameterizedPolynomial)

private def defaultMenu := (BoundedCircuit.calibratedProgram problem.commands
  problem.calibrationRegister SwitchedCircuit.zero).defaultMenu

private def main : Fin (count problem.registerCount problem.commands.length) :=
  register problem.commands.length problem.switchRegister

private def proxy : Fin (count problem.registerCount problem.commands.length) :=
  spare problem.registerCount problem.commands.length

private theorem different : main problem ≠ proxy problem := by
  intro same
  have values := congrArg Fin.val same
  change 3 * problem.switchRegister.val + 0 = 3 * problem.registerCount + 35 * problem.commands.length at values
  have bound := problem.switchRegister.isLt
  omega

private def panelLaw (rate : BoundedRate) :=
  (BoundedCircuit.calibratedProgram problem.commands problem.calibrationRegister rate).law

/-- The extra output and both hard setting vertices are fixed before
choosing the calibration rate. -/
def signature : ObservedSignature :=
  (MenuNative.CopiedReadout.spec (defaultMenu problem) (proxy problem)).extendSignature

def graph : ObservedGraph (signature problem) :=
  MenuNative.CopiedReadout.graph (defaultMenu problem) (main problem) (proxy problem)

def reference (rate : BoundedRate) : FiniteProbRecord (signature problem).Assignment :=
  MenuNative.CopiedReadout.reference (defaultMenu problem) (panelLaw problem rate) (main problem) (proxy problem)

/-- The complete copied observed laws have the same support at every
calibration, including the zero and unit endpoints. -/
theorem reference_eventPositive_iff (left right : BoundedRate) (event : Event (signature problem).Assignment) :
    (reference problem left).EventPositive event ↔ (reference problem right).EventPositive event := by
  let attach := MenuNative.CopiedReadout.attach (defaultMenu problem) (main problem) (proxy problem)
  change ((BoundedCircuit.calibratedReference problem.commands problem.calibrationRegister left).map attach).EventPositive event ↔
    ((BoundedCircuit.calibratedReference problem.commands problem.calibrationRegister right).map attach).EventPositive event
  simp only [map_eventPositive_iff]
  exact BoundedCircuit.calibratedReference_positive_iff problem.commands problem.calibrationRegister left right _

theorem reference_support_eq (left right : BoundedRate) :
    (reference problem left).support = (reference problem right).support := by
  funext assignment
  apply Bool.eq_iff_iff.mpr
  simp only [support, decide_eq_true_eq]
  exact reference_eventPositive_iff problem left right (singletonEvent assignment)

private def readout : CopiedInputs (signature problem) :=
  MenuNative.CopiedReadout.pair (defaultMenu problem) (main problem) (proxy problem) (different problem)

def intervention : HardIntervention (signature problem) := (readout problem).setting false true

def source : Kernel (signature problem) :=
  MenuNative.CopiedReadout.source (defaultMenu problem) (main problem) (proxy problem) (different problem)

def queryReference : (signature problem).Assignment :=
  MenuNative.CopiedReadout.queryReference (defaultMenu problem) (main problem) (proxy problem) (different problem)

def formula : ProbabilityTerm (signature problem) :=
  MenuNative.CopiedReadout.formula (defaultMenu problem) (main problem) (proxy problem) (different problem)

theorem formula_actionFree : (formula problem).ActionFree :=
  MenuNative.CopiedReadout.formula_actionFree (defaultMenu problem) (main problem) (proxy problem) (different problem)

/-- Allow every finite rational hidden DAG with the fixed projection. -/
def NativeFit (rate : BoundedRate) :=
  { native : ProjectedHiddenDAGModel (graph problem) //
    ∀ event, (native.model.observationalValue event).Equiv ((reference problem rate).probVal event) }

variable {problem} {rate : BoundedRate}

private theorem settings : (panelLaw problem rate).settings =
    MenuLaw.endpointSettings (count problem.registerCount problem.commands.length) := rfl

/-- Removing the terminal output recovers a fit of the complete
calibrated circuit, including the one observation that fixes its input. -/
def restrict (fit : NativeFit problem rate) : BoundedCircuit.CalibratedFit
    problem.commands problem.calibrationRegister rate :=
  let root := MenuNative.CopiedReadout.restricted (defaultMenu problem) (proxy problem) fit.val.model
  ⟨root.latent.rootProjection, LatentRootNative.model root,
    fun i j => (MenuNative.CopiedReadout.restricted_projected _ _ fit.val.model i j).trans
      ((fit.val.projected i.castSucc j.castSucc).trans (MenuNative.CopiedReadout.graph_old _ _ _ i j)),
    MenuNative.CopiedReadout.restricted_fits _ (panelLaw problem rate) _ _ fit.val.model fit.property⟩

/-- The witness construction adds the same copy to every fitting
calibrated circuit. It transports both the disabled and enabled fits. -/
def lift (fit : BoundedCircuit.CalibratedFit problem.commands problem.calibrationRegister rate) : NativeFit problem rate :=
  let extended := MenuNative.CopiedReadout.lift (defaultMenu problem) (main problem) (proxy problem) fit.model
  ⟨⟨_, MenuNative.CopiedReadout.lift_projected _ _ _ fit.model fit.projected, extended⟩,
    MenuNative.CopiedReadout.lift_fits _ (panelLaw problem rate) _ _ settings fit.model fit.observed⟩

private def panelParity (fit : BoundedCircuit.CalibratedFit problem.commands problem.calibrationRegister rate) : QProb :=
  fit.model.prior.probVal (fun unit => singletonEvent true
    (MenuNative.armResponseParity (defaultMenu problem) fit.model (main problem) unit))

private theorem panelParity_eq (fit : BoundedCircuit.CalibratedFit problem.commands problem.calibrationRegister rate) :
    (panelParity fit).Equiv (RegisterRate.encode (fit.read problem.switchRegister).val) :=
  QProb.equiv_trans
    (QProb.equiv_symm (MenuNative.nativeResponseParities_probVal (defaultMenu problem) fit.model fit.projected
      (main problem) (singletonEvent true))) (QProb.equiv_symm (fit.read_encoded _))

private def parityRisk (fit : NativeFit problem rate) : QProb :=
  fit.val.model.interventionalValue (intervention problem) ((readout problem).readParity true)

def risk (fit : NativeFit problem rate) : QProb :=
  fit.val.model.interventionalValue (intervention problem) (readout problem).offDiagonal

private def half : QProb := ⟨1, 2, by decide⟩

def lower : QProb := ⟨1, 32, by decide⟩
def upper : QProb := ⟨1, 16, by decide⟩

private theorem risk_half (fit : NativeFit problem rate) : (risk fit).Equiv (half.mul (parityRisk fit)) :=
  MenuNative.CopiedReadout.fitted_split_offDiagonal (defaultMenu problem) (panelLaw problem rate)
    (main problem) (proxy problem) (different problem) settings fit.val.model fit.property (graph problem) fit.val.projected
    (MenuNative.CopiedReadout.graph_left_separate _ _ _) (MenuNative.CopiedReadout.graph_right_separate _ _ _)

private theorem risk_restrict (fit : NativeFit problem rate) :
    (risk fit).Equiv (half.mul (RegisterRate.encode ((restrict fit).read problem.switchRegister).val)) := by
  have read : (parityRisk fit).Equiv (panelParity (restrict fit)) :=
    MenuNative.CopiedReadout.fitted_split_risk (defaultMenu problem) (panelLaw problem rate)
      (main problem) (proxy problem) (different problem) settings fit.val.model fit.property (graph problem) fit.val.projected
      (MenuNative.CopiedReadout.graph_left_separate _ _ _) (MenuNative.CopiedReadout.graph_right_separate _ _ _)
  exact QProb.equiv_trans (risk_half fit) (QProb.mul_congr (QProb.equiv_refl _)
    (QProb.equiv_trans read (panelParity_eq _)))

private theorem risk_lift (fit : BoundedCircuit.CalibratedFit problem.commands problem.calibrationRegister rate) :
    (risk (lift fit)).Equiv (half.mul (RegisterRate.encode (fit.read problem.switchRegister).val)) := by
  have read : (parityRisk (lift fit)).Equiv (panelParity fit) :=
    MenuNative.CopiedReadout.lift_risk (defaultMenu problem) (main problem) (proxy problem) (different problem) fit.model
  exact QProb.equiv_trans (risk_half (lift fit)) (QProb.mul_congr (QProb.equiv_refl _)
    (QProb.equiv_trans read (panelParity_eq _)))

private theorem scale_zero {value : QProb} (zero : value.Equiv QProb.zero) :
    (half.mul (RegisterRate.encode value)).Equiv lower :=
  QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (RegisterRate.encode_congr zero)) (by decide)

private theorem scale_one {value : QProb} (one : value.Equiv QProb.one) :
    (half.mul (RegisterRate.encode value)).Equiv upper :=
  QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (RegisterRate.encode_congr one)) (by decide)

/-- Every input has a compatible observed law at this fixed projection. -/
def baseline (problem : ParameterizedPolynomial) (rate : BoundedRate) : NativeFit problem rate :=
  lift (problem.baseline rate)

theorem baseline_value (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    (risk (baseline problem rate)).Equiv lower :=
  QProb.equiv_trans (risk_lift (problem.baseline rate)) (scale_zero (problem.baseline_disabled rate))

/-- The attainable set for this one fixed literal query, as the single
calibration varies. Compatibility is unconditional in the input rate. -/
theorem attainable_risks (problem : ParameterizedPolynomial) (rate : BoundedRate) (value : QProb) :
    (∃ fit : NativeFit problem rate, (risk fit).Equiv value) ↔
      value.Equiv lower ∨ (value.Equiv upper ∧ problem.HasRootAt rate) := by
  constructor
  · rintro ⟨fit, same⟩
    let circuit := restrict fit
    have read := QProb.equiv_trans (QProb.equiv_symm same) (risk_restrict fit)
    rcases problem.switch_cases circuit.read_correct with disabled | enabled
    · exact Or.inl (QProb.equiv_trans read (scale_zero disabled))
    · exact Or.inr ⟨QProb.equiv_trans read (scale_one enabled),
        problem.root_of_enabled rate circuit.read_correct circuit.read_pinned enabled⟩
  · rintro (low | ⟨high, root⟩)
    · exact ⟨baseline problem rate, QProb.equiv_trans (baseline_value problem rate) (QProb.equiv_symm low)⟩
    · obtain ⟨fit, enabled⟩ := problem.exists_enabled rate root
      exact ⟨lift fit, QProb.equiv_trans (risk_lift fit)
        (QProb.equiv_trans (scale_one enabled) (QProb.equiv_symm high))⟩

/-- Actual disagreement yields a root, and a root gives a pair of
fitted models whose risks differ at the fixed literal cell. -/
theorem fits_disagree_iff (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    (∃ first second : NativeFit problem rate, ¬ (risk first).Equiv (risk second)) ↔ problem.HasRootAt rate := by
  constructor
  · rintro ⟨first, second, disagree⟩
    rcases (attainable_risks problem rate _).mp ⟨first, QProb.equiv_refl _⟩ with firstLow | firstHigh
    · rcases (attainable_risks problem rate _).mp ⟨second, QProb.equiv_refl _⟩ with secondLow | secondHigh
      · exact False.elim (disagree (QProb.equiv_trans firstLow (QProb.equiv_symm secondLow)))
      · exact secondHigh.2
    · exact firstHigh.2
  · intro root
    obtain ⟨fit, high⟩ := (attainable_risks problem rate upper).mpr (Or.inr ⟨QProb.equiv_refl _, root⟩)
    refine ⟨baseline problem rate, fit, fun same => ?_⟩
    exact (by decide : ¬ lower.Equiv upper)
      (QProb.equiv_trans (QProb.equiv_symm (baseline_value problem rate)) (QProb.equiv_trans same high))

/-- Identification at a compatible law holds exactly when the
calibrated arithmetic problem has no rational root. -/
theorem point_identified_iff (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    (∀ first second : NativeFit problem rate, (risk first).Equiv (risk second)) ↔ ¬ problem.HasRootAt rate := by
  constructor
  · intro agrees root
    obtain ⟨first, second, disagree⟩ := (fits_disagree_iff problem rate).mpr root
    exact disagree (agrees first second)
  · intro noRoot first second
    have low (fit : NativeFit problem rate) :=
      ((attainable_risks problem rate _).mp ⟨fit, QProb.equiv_refl _⟩).elim id (fun high => False.elim (noRoot high.2))
    exact QProb.equiv_trans (low first) (QProb.equiv_symm (low second))

def source_value (fit : NativeFit problem rate) :
    ProbabilityResult.Equivalent (fit.val.model.termDenote (.kernel (source problem)) (queryReference problem))
      (some (risk fit)) :=
  MenuNative.CopiedReadout.source_value (defaultMenu problem) (main problem) (proxy problem) (different problem) fit.val.model

def formula_value (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    ProbabilityResult.Equivalent ((formula problem).observationalDenote (reference problem rate) (queryReference problem))
      (some lower) :=
  MenuNative.CopiedReadout.formula_value (defaultMenu problem) (main problem) (proxy problem) (different problem)
    (panelLaw problem rate) settings

private theorem identifies_of_formula (problem : ParameterizedPolynomial) (rate : BoundedRate)
    (candidate : ProbabilityTerm (signature problem))
    (valid : ∀ fit : NativeFit problem rate, Nonempty (ProbabilityResult.Equivalent
      (fit.val.model.termDenote (.kernel (source problem)) (queryReference problem))
      (candidate.observationalDenote (reference problem rate) (queryReference problem)))) : ¬ problem.HasRootAt rate := by
  apply (point_identified_iff problem rate).mp
  intro first second
  obtain ⟨left⟩ := valid first
  obtain ⟨right⟩ := valid second
  have same := ProbabilityResult.trans (ProbabilityResult.symm (source_value first))
    (ProbabilityResult.trans left (ProbabilityResult.trans (ProbabilityResult.symm right) (source_value second)))
  cases same with
  | value equal => exact equal

/-- The fixed fifth-power expression is numerically valid across the
fits of the exact calibrated law exactly on the no-root branch. -/
theorem formula_correct_iff (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    (∀ fit : NativeFit problem rate, Nonempty (ProbabilityResult.Equivalent
      (fit.val.model.termDenote (.kernel (source problem)) (queryReference problem))
      ((formula problem).observationalDenote (reference problem rate) (queryReference problem)))) ↔
      ¬ problem.HasRootAt rate := by
  constructor
  · exact identifies_of_formula problem rate _
  · intro noRoot fit
    have agrees := (point_identified_iff problem rate).mpr noRoot
    have low := QProb.equiv_trans (agrees fit (baseline problem rate)) (baseline_value problem rate)
    exact ⟨ProbabilityResult.trans (source_value fit)
      (ProbabilityResult.trans (.value low) (ProbabilityResult.symm (formula_value problem rate)))⟩

/-- Choosing any action-free expression at this exact law has the same
boundary as validating the one supplied expression. -/
theorem exists_formula_iff (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    (∃ candidate : ProbabilityTerm (signature problem), candidate.ActionFree ∧
      ∀ fit : NativeFit problem rate, Nonempty (ProbabilityResult.Equivalent
        (fit.val.model.termDenote (.kernel (source problem)) (queryReference problem))
        (candidate.observationalDenote (reference problem rate) (queryReference problem)))) ↔ ¬ problem.HasRootAt rate := by
  constructor
  · rintro ⟨candidate, _, valid⟩
    exact identifies_of_formula problem rate candidate valid
  · intro noRoot
    exact ⟨formula problem, formula_actionFree problem, (formula_correct_iff problem rate).mpr noRoot⟩

end Thesis.Causality.ResponseParityMeasurement.FixedGraphCalibration
