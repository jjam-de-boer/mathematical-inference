import Thesis.CausalTransport.ResponseParitySwitchedCircuit
import Thesis.Causality.RationalEquationClearing

namespace Thesis.Causality.ResponseParityMeasurement.CalibratedCircuit

open Probability QualitativeTies

/-!
# Connect one calibrated register to a switched rational circuit

The polynomial and its designated parameter determine the instruction
list. The external register is calibrated by a separate observed row.
The circuit enforces that the parameter's positive numerator is the
external rate times the shared denominator, and its negative numerator
is zero. In the disabled branch all three controlled registers vanish,
so the equation still holds at every external rate.
-/

structure ParameterizedPolynomial where
  problem : RationalZeroProblem
  parameter : Fin problem.count

namespace ParameterizedPolynomial

/-- The arithmetic question for the actual supplied rational parameter. -/
def HasRootAt (problem : ParameterizedPolynomial) (rate : BoundedRate) : Prop :=
  ∃ values : Fin problem.problem.count → SignedRatio,
    (problem.problem.polynomial.evaluate values).Equiv .zero ∧ (values problem.parameter).Equiv rate.val.toSignedRatio

private def elementary (problem : ParameterizedPolynomial) : RationalEquationSystem :=
  ElementaryRationalEquations.compile problem.problem

private def parameterRegister (problem : ParameterizedPolynomial) : Fin problem.elementary.count :=
  ElementaryRationalEquations.inputRegister problem.problem problem.parameter

private def monomials (problem : ParameterizedPolynomial) : MonomialSystem :=
  RationalEquationClearing.compile problem.elementary

private def baseWidth (problem : ParameterizedPolynomial) : Nat :=
  problem.monomials.count + 2 + 16 * problem.monomials.equations.length

private def baseCommands (problem : ParameterizedPolynomial) : List (BoundedConstraint problem.baseWidth) :=
  BoundedMonomialEquations.compile problem.monomials

/-- The switch compiler adds two registers, and the calibration remains
outside the switched portion of the program. -/
def registerCount (problem : ParameterizedPolynomial) : Nat := problem.baseWidth + 2 + 1

def calibrationRegister (problem : ParameterizedPolynomial) : Fin problem.registerCount :=
  Fin.last (problem.baseWidth + 2)

def switchRegister (problem : ParameterizedPolynomial) : Fin problem.registerCount :=
  (SwitchedCircuit.switch problem.baseWidth).castSucc

private def inputRegister (problem : ParameterizedPolynomial) (index : Fin problem.monomials.count) :
    Fin problem.registerCount :=
  (SwitchedCircuit.original (BoundedMonomialEquations.inputRegister problem.monomials index)).castSucc

private def negativeZero (problem : ParameterizedPolynomial) : BoundedConstraint problem.registerCount :=
  .zero (problem.inputRegister (RationalEquationClearing.numerator problem.parameterRegister true))

private def scaledPin (problem : ParameterizedPolynomial) : BoundedConstraint problem.registerCount :=
  .multiply problem.calibrationRegister
    (problem.inputRegister (RationalEquationClearing.denominator problem.elementary.count))
    (problem.inputRegister (RationalEquationClearing.numerator problem.parameterRegister false))

def commands (problem : ParameterizedPolynomial) : List (BoundedConstraint problem.registerCount) :=
  (SwitchedCircuit.compile problem.baseCommands).map
    (BoundedConstraint.rename (target := problem.registerCount) Fin.castSucc) ++
    [problem.negativeZero, problem.scaledPin]

private theorem switched_solution (problem : ParameterizedPolynomial) {values : Fin problem.registerCount → BoundedRate}
    (correct : BoundedCircuit.Solution problem.commands values) :
    BoundedCircuit.Solution (SwitchedCircuit.compile problem.baseCommands) (values ∘ Fin.castSucc) := by
  intro req member
  exact (BoundedConstraint.holds_rename _ _ _).mp (correct _
    (List.mem_append_left _ (List.mem_map.mpr ⟨req, member, rfl⟩)))

theorem switch_cases (problem : ParameterizedPolynomial) {values : Fin problem.registerCount → BoundedRate}
    (correct : BoundedCircuit.Solution problem.commands values) :
    (values problem.switchRegister).val.Equiv QProb.zero ∨ (values problem.switchRegister).val.Equiv QProb.one :=
  SwitchedCircuit.switch_cases problem.baseCommands (values ∘ Fin.castSucc) (problem.switched_solution correct)

/-- A fitting enabled circuit gives an actual root at the calibrated
input, with the original rational witnesses decoded at their common scale. -/
theorem root_of_enabled (problem : ParameterizedPolynomial) (rate : BoundedRate)
    {values : Fin problem.registerCount → BoundedRate} (correct : BoundedCircuit.Solution problem.commands values)
    (pinned : (values problem.calibrationRegister).val.Equiv rate.val)
    (enabled : (values problem.switchRegister).val.Equiv QProb.one) : problem.HasRootAt rate := by
  let bounded := (values ∘ Fin.castSucc) ∘ SwitchedCircuit.original
  have solution : BoundedCircuit.Solution problem.baseCommands bounded :=
    SwitchedCircuit.enabled_solution problem.baseCommands _ (problem.switched_solution correct) enabled
  let inputs := bounded ∘ BoundedMonomialEquations.inputRegister problem.monomials
  have unscaled : problem.monomials.Satisfies inputs :=
    BoundedMonomialEquations.read_inputs problem.monomials bounded solution
  have zero := correct problem.negativeZero (List.mem_append_right _ List.mem_cons_self)
  have product := correct problem.scaledPin
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have link : RationalEquationClearing.PinnedInput problem.elementary problem.parameterRegister rate.val inputs :=
    ⟨zero, QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm pinned) (QProb.equiv_refl _)) product⟩
  obtain ⟨decoded, equations, value⟩ :=
    (RationalEquationClearing.compile_pinned_iff problem.elementary problem.parameterRegister rate).mp
      ⟨inputs, unscaled, link⟩
  exact ⟨decoded ∘ ElementaryRationalEquations.inputRegister problem.problem,
    ElementaryRationalEquations.compiled_evaluates_zero problem.problem decoded equations, value⟩

private theorem bounded_of_root (problem : ParameterizedPolynomial) (rate : BoundedRate) (root : problem.HasRootAt rate) :
    ∃ values : Fin problem.baseWidth → BoundedRate,
      BoundedCircuit.Solution problem.baseCommands values ∧
      RationalEquationClearing.PinnedInput problem.elementary problem.parameterRegister rate.val
        (values ∘ BoundedMonomialEquations.inputRegister problem.monomials) := by
  obtain ⟨values, vanishes, pinned⟩ := root
  obtain ⟨extended, valid, preserves⟩ := ElementaryRationalEquations.extend_root problem.problem values vanishes
  have calibration : (extended problem.parameterRegister).Equiv rate.val.toSignedRatio := by
    change (extended (ElementaryRationalEquations.inputRegister problem.problem problem.parameter)).Equiv _
    rw [preserves]
    exact pinned
  obtain ⟨inputs, satisfy, link⟩ :=
    (RationalEquationClearing.compile_pinned_iff problem.elementary problem.parameterRegister rate).mpr
      ⟨extended, valid, calibration⟩
  obtain ⟨bounded, correct, same⟩ := BoundedMonomialEquations.extend_inputs problem.monomials inputs satisfy
  have direct : bounded ∘ BoundedMonomialEquations.inputRegister problem.monomials = inputs := funext same
  exact ⟨bounded, correct, direct.symm ▸ link⟩

/-- Fill the switched bank and retain the independent calibration
coordinate, even when the circuit itself is switched off. -/
private def fill (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) : Fin problem.registerCount → BoundedRate :=
  FiniteProduct.extend rate (SwitchedCircuit.extend enabled values)

@[simp] private theorem fill_calibration (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) :
    problem.fill rate enabled values problem.calibrationRegister = rate :=
  FiniteProduct.extend_last _ _

private theorem fill_pinned (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) :
    (problem.fill rate enabled values problem.calibrationRegister).val.Equiv rate.val := by
  rw [fill_calibration]
  exact QProb.equiv_refl _

@[simp] private theorem fill_switch (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) :
    problem.fill rate enabled values problem.switchRegister =
      (if enabled then SwitchedCircuit.one else SwitchedCircuit.zero) := by
  unfold fill switchRegister
  rw [FiniteProduct.extend_castSucc, SwitchedCircuit.extend_switch]

private theorem fill_old (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) (index : Fin (problem.baseWidth + 2)) :
    problem.fill rate enabled values index.castSucc = SwitchedCircuit.extend enabled values index :=
  @FiniteProduct.extend_castSucc (problem.baseWidth + 2) (fun _ => BoundedRate)
    rate (SwitchedCircuit.extend enabled values) index

@[simp] private theorem fill_input (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) (index : Fin problem.monomials.count) :
    problem.fill rate enabled values (problem.inputRegister index) =
      (if enabled then values (BoundedMonomialEquations.inputRegister problem.monomials index) else SwitchedCircuit.zero) := by
  let input := BoundedMonomialEquations.inputRegister problem.monomials index
  exact (problem.fill_old rate enabled values (SwitchedCircuit.original input)).trans
    (SwitchedCircuit.extend_original enabled values input)

private theorem fill_correct (problem : ParameterizedPolynomial) (rate : BoundedRate) (enabled : Bool)
    (values : Fin problem.baseWidth → BoundedRate) (ready : enabled = true → BoundedCircuit.Solution problem.baseCommands values ∧
      RationalEquationClearing.PinnedInput problem.elementary problem.parameterRegister rate.val
        (values ∘ BoundedMonomialEquations.inputRegister problem.monomials)) :
    BoundedCircuit.Solution problem.commands (problem.fill rate enabled values) := by
  intro req member
  rcases List.mem_append.mp member with base | binding
  · obtain ⟨original, listed, rfl⟩ := List.mem_map.mp base
    apply (BoundedConstraint.holds_rename _ _ _).mpr
    have valid := SwitchedCircuit.extend_solution problem.baseCommands enabled values (fun on => (ready on).1)
    have agrees : problem.fill rate enabled values ∘ Fin.castSucc = SwitchedCircuit.extend enabled values :=
      funext (problem.fill_old rate enabled values)
    have term : (fun i => (problem.fill rate enabled values ((Fin.castSucc) i)).val) =
        fun i => (SwitchedCircuit.extend enabled values i).val :=
      congrArg (fun bank : Fin (problem.baseWidth + 2) → BoundedRate => fun i => (bank i).val) agrees
    rw [show (fun i => (problem.fill rate enabled values i).val) ∘ Fin.castSucc = _ from term]
    exact valid original listed
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at binding
    rcases binding with rfl | rfl
    · cases enabled
      · simpa only [negativeZero, BoundedConstraint.holds, fill_input, Bool.false_eq_true, if_false]
          using (QProb.equiv_refl QProb.zero)
      · simpa only [negativeZero, BoundedConstraint.holds, fill_input, if_true] using (ready rfl).2.1
    · cases enabled
      · simp only [scaledPin, BoundedConstraint.holds, fill_calibration, fill_input, Bool.false_eq_true, if_false]
        simp only [SwitchedCircuit.zero, QProb.Equiv, QProb.mul, QProb.zero, Nat.mul_zero, Nat.zero_mul]
      · simpa only [scaledPin, BoundedConstraint.holds, fill_calibration, fill_input, if_true] using (ready rfl).2.2

/-- Every input has a fitting disabled circuit, independently of
whether it admits a rational root in the active branch. -/
def baseline (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    BoundedCircuit.CalibratedFit problem.commands problem.calibrationRegister rate :=
  let values : Fin problem.baseWidth → BoundedRate := fun _ => SwitchedCircuit.zero
  BoundedCircuit.realizeCalibrated problem.commands (problem.fill rate false values)
    (problem.fill_correct rate false values (fun impossible => by cases impossible))
    (problem.fill_pinned rate false values)

theorem baseline_disabled (problem : ParameterizedPolynomial) (rate : BoundedRate) :
    ((problem.baseline rate).read problem.switchRegister).val.Equiv QProb.zero := by
  let values : Fin problem.baseWidth → BoundedRate := fun _ => SwitchedCircuit.zero
  have read := BoundedCircuit.read_realizeCalibrated problem.commands (problem.fill rate false values)
    (problem.fill_correct rate false values (fun impossible => by cases impossible))
    (problem.fill_pinned rate false values) problem.switchRegister
  rw [problem.fill_switch] at read
  exact read

/-- A root activates the switch in a model of exactly the same calibrated law. -/
theorem exists_enabled (problem : ParameterizedPolynomial) (rate : BoundedRate) (root : problem.HasRootAt rate) :
    ∃ fit : BoundedCircuit.CalibratedFit problem.commands problem.calibrationRegister rate,
      (fit.read problem.switchRegister).val.Equiv QProb.one := by
  obtain ⟨values, correct, link⟩ := problem.bounded_of_root rate root
  let bank := problem.fill rate true values
  have obeys := problem.fill_correct rate true values (fun _ => ⟨correct, link⟩)
  have pinned : (bank problem.calibrationRegister).val.Equiv rate.val :=
    problem.fill_pinned rate true values
  let fit := BoundedCircuit.realizeCalibrated problem.commands bank obeys pinned
  refine ⟨fit, ?_⟩
  have enabled := BoundedCircuit.read_realizeCalibrated problem.commands bank obeys pinned problem.switchRegister
  change (fit.read problem.switchRegister).val.Equiv (problem.fill rate true values problem.switchRegister).val at enabled
  rw [problem.fill_switch] at enabled
  exact enabled

end ParameterizedPolynomial
end Thesis.Causality.ResponseParityMeasurement.CalibratedCircuit
