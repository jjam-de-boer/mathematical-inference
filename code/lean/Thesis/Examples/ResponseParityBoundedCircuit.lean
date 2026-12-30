import Thesis.CausalTransport.ResponseParityPolynomialIntervention
import Thesis.CausalTransport.ResponseParityFixedGraph

namespace Thesis.Causality.ResponseParityMeasurement.BoundedCircuit.Examples

open Probability QualitativeTies

/-!
The half register feeds both ports of a product. Its output feeds
both ports of an addition and appears in a self-equality. All of
these ports are physically distinct, so the example tests repeated
names and shared intermediates in the complete native observation.
-/

private def half : BoundedRate := ⟨⟨1, 2, by decide⟩, by decide⟩
private def quarter : BoundedRate := ⟨⟨1, 4, by decide⟩, by decide⟩

private def witnessRates (i : Fin 3) : BoundedRate := if i.val = 1 then quarter else half

private def program : List (BoundedConstraint 3) :=
  [.half 0, .multiply 0 0 1, .add 1 1 2, .equal 1 1, .equal 2 0]

private theorem valid : Solution program witnessRates := by
  intro req listed
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl <;> unfold BoundedConstraint.holds <;> decide

/-- The same fit simultaneously realizes the repeated-operand
multiplication, repeated-operand addition, and equality tests. -/
theorem repeated_names_fit :
    ∃ model : NativeFit program,
      (model.read 0).val.Equiv half.val ∧ (model.read 1).val.Equiv quarter.val ∧
        (model.read 2).val.Equiv half.val :=
  ⟨realize program witnessRates valid, read_realize program witnessRates valid 0,
    read_realize program witnessRates valid 1, read_realize program witnessRates valid 2⟩

private def impossible : List (BoundedConstraint 3) :=
  [.half 0, .multiply 0 0 1, .add 1 1 2, .zero 2]

/-- Pinning the resulting sum to zero excludes every native fit. The
contradiction uses the computed intermediate rates, rather than a
conflict between two direct constant tests. -/
theorem inconsistent_circuit_has_no_native_fit : ¬ Nonempty (NativeFit impossible) := by
  intro fit
  obtain ⟨values, correct⟩ := (native_fit_iff impossible).mp fit
  have input : (values 0).val.Equiv half.val := correct (.half 0) List.mem_cons_self
  have multiplied : ((values 0).val.mul (values 0).val).Equiv (values 1).val :=
    correct (.multiply 0 0 1) (List.mem_cons_of_mem _ List.mem_cons_self)
  have added : ((values 1).val.add (values 1).val).Equiv (values 2).val :=
    correct (.add 1 1 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have pinned : (values 2).val.Equiv QProb.zero :=
    correct (.zero 2) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have product : (values 1).val.Equiv quarter.val :=
    QProb.equiv_trans (QProb.equiv_symm multiplied)
      (QProb.equiv_trans (QProb.mul_congr input input) (by decide))
  have sum : (values 2).val.Equiv half.val :=
    QProb.equiv_trans (QProb.equiv_symm added)
      (QProb.equiv_trans (QProb.add_congr product product) (by decide))
  exact (by decide : ¬ half.val.Equiv QProb.zero) (QProb.equiv_trans (QProb.equiv_symm sum) pinned)

private def constantOne : RationalZeroProblem := ⟨0, .constant 1⟩
private def coordinate : RationalZeroProblem := ⟨1, .variable 0⟩

/-- The guarded law stays compatible when the constant-one
polynomial has no root, and all its fits agree on the contrast. -/
theorem insoluble_polynomial_still_fits :
    Nonempty (PolynomialContrast.NativeFit constantOne) ∧
      ¬ (∃ first second : PolynomialContrast.NativeFit constantOne,
          ¬ (PolynomialContrast.disagreement constantOne first).Equiv
            (PolynomialContrast.disagreement constantOne second)) := by
  refine ⟨⟨PolynomialContrast.baseline _⟩, ?_⟩
  intro disagree
  obtain ⟨_, zero⟩ := (PolynomialContrast.fits_disagree_iff_rational_zero constantOne).mp disagree
  exact (by decide : ¬ SignedRatio.one.Equiv SignedRatio.zero) zero

/-- A zero of the coordinate polynomial yields a second fitting
model with a different same-unit response contrast. -/
theorem soluble_polynomial_gives_disagreement :
    ∃ first second : PolynomialContrast.NativeFit coordinate,
      ¬ (PolynomialContrast.disagreement coordinate first).Equiv
        (PolynomialContrast.disagreement coordinate second) :=
  (PolynomialContrast.fits_disagree_iff_rational_zero coordinate).mpr
    ⟨fun _ => SignedRatio.zero, SignedRatio.equiv_refl _⟩

/-- Even for an insoluble polynomial, the copied observation has
an actual fit and the split intervention always has risk `1/16`. -/
theorem insoluble_polynomial_identifies_split_risk :
    Nonempty (PolynomialIntervention.NativeFit constantOne) ∧
      ∀ fit : PolynomialIntervention.NativeFit constantOne,
        (PolynomialIntervention.risk fit).Equiv PolynomialIntervention.lower := by
  refine ⟨⟨PolynomialIntervention.baseline _⟩,
    (PolynomialIntervention.constant_lower_correct_iff_no_rational_zero constantOne).mpr ?_⟩
  rintro ⟨_, zero⟩
  exact (by decide : ¬ SignedRatio.one.Equiv SignedRatio.zero) zero

/-- The same copied observation for the coordinate polynomial
has models realizing both risks under the same split intervention. -/
theorem soluble_polynomial_attains_both_split_risks :
    (∃ fit : PolynomialIntervention.NativeFit coordinate,
      (PolynomialIntervention.risk fit).Equiv PolynomialIntervention.lower) ∧
    (∃ fit : PolynomialIntervention.NativeFit coordinate,
      (PolynomialIntervention.risk fit).Equiv PolynomialIntervention.upper) :=
  ⟨⟨PolynomialIntervention.baseline _, PolynomialIntervention.baseline_value _⟩,
    (PolynomialIntervention.attainable_risks coordinate _).mpr
      (Or.inr ⟨QProb.equiv_refl _, fun _ => SignedRatio.zero, SignedRatio.equiv_refl _⟩)⟩

open PolynomialIntervention.LiteralKernel

/-- The insoluble instance still has a fitted model, and the actual
literal kernel agrees with the action-free term on every fit. -/
theorem insoluble_literal_formula :
    ∀ fit : PolynomialIntervention.NativeFit constantOne,
      Nonempty (ProbabilityResult.Equivalent
        (fit.val.model.termDenote (.kernel (source constantOne))
          (queryReference constantOne))
        ((formula constantOne).observationalDenote
          (PolynomialIntervention.reference constantOne) (queryReference constantOne))) := by
  apply (formula_correct_iff_no_rational_zero constantOne).mpr
  rintro ⟨_, zero⟩
  exact (by decide : ¬ SignedRatio.one.Equiv SignedRatio.zero) zero

/-- A root of the coordinate polynomial yields a fitting native model
whose literal cell risk differs from the computed observational formula. -/
theorem soluble_literal_formula_counterexample :
    ∃ fit : PolynomialIntervention.NativeFit coordinate,
      ¬ Nonempty (ProbabilityResult.Equivalent
        (fit.val.model.termDenote (.kernel (source coordinate))
          (queryReference coordinate))
        ((formula coordinate).observationalDenote
          (PolynomialIntervention.reference coordinate) (queryReference coordinate))) := by
  obtain ⟨fit, high⟩ := (attainable_cell_risks coordinate upper).mpr
    (Or.inr ⟨QProb.equiv_refl _, fun _ => SignedRatio.zero, SignedRatio.equiv_refl _⟩)
  refine ⟨fit, ?_⟩
  rintro ⟨agrees⟩
  have different := ProbabilityResult.trans (ProbabilityResult.symm (source_value fit))
    (ProbabilityResult.trans agrees (formula_value coordinate))
  cases different with
  | value equal =>
    exact (by decide : ¬ upper.Equiv lower)
      (QProb.equiv_trans (QProb.equiv_symm high) equal)

private def calibratedCoordinate : CalibratedCircuit.ParameterizedPolynomial :=
  ⟨coordinate, ⟨0, by decide⟩⟩

/-- At both endpoints of the calibration interval the graph and query
are the same, and even the support of the copied observation agrees. -/
theorem calibrated_coordinate_support :
    (FixedGraphCalibration.reference calibratedCoordinate SwitchedCircuit.zero).support =
      (FixedGraphCalibration.reference calibratedCoordinate SwitchedCircuit.one).support :=
  FixedGraphCalibration.reference_support_eq calibratedCoordinate SwitchedCircuit.zero SwitchedCircuit.one

/-- A zero calibration admits the enabled fit and hence the upper
risk. A unit calibration identifies the same query at its lower risk. -/
theorem calibrated_coordinate_changes_identification :
    (∃ fit : FixedGraphCalibration.NativeFit calibratedCoordinate SwitchedCircuit.zero,
      (FixedGraphCalibration.risk fit).Equiv FixedGraphCalibration.upper) ∧
    (∀ first second : FixedGraphCalibration.NativeFit calibratedCoordinate SwitchedCircuit.one,
      (FixedGraphCalibration.risk first).Equiv (FixedGraphCalibration.risk second)) := by
  constructor
  · apply (FixedGraphCalibration.attainable_risks calibratedCoordinate _ _).mpr
    exact Or.inr ⟨QProb.equiv_refl _, fun _ => SignedRatio.zero,
      SignedRatio.equiv_refl _, by decide⟩
  · apply (FixedGraphCalibration.point_identified_iff calibratedCoordinate _).mpr
    rintro ⟨values, vanishes, pinned⟩
    change (values calibratedCoordinate.parameter).Equiv SignedRatio.zero at vanishes
    change (values calibratedCoordinate.parameter).Equiv SignedRatio.one at pinned
    exact (by decide : ¬ SignedRatio.zero.Equiv SignedRatio.one)
      (SignedRatio.equiv_trans (SignedRatio.equiv_symm vanishes) pinned)

end Thesis.Causality.ResponseParityMeasurement.BoundedCircuit.Examples
