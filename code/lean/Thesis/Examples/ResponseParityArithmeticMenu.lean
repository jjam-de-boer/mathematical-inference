import Thesis.CausalTransport.ResponseParityAffine
import Thesis.CausalTransport.ResponseParityInterval
import Thesis.CausalTransport.ResponseParityRegisterAddition
import Thesis.CausalTransport.ResponseParityRegisterMultiplication

namespace Thesis.Causality.ResponseParityMeasurement.ArithmeticMenu.Examples

open Probability FiniteProbRecord QualitativeTies

/-!
A multiplication row writes its result at panel arm 3. A scaling
gate reads that very arm and writes sixteen times its rate at arm 4.
Both gates share a single native reporter and factor bank. Two
different operand pairs fit the same observations.
-/

private def mulLayout : MultiplicationGate.Layout 6 where
  index := fun i => i.castAdd 2
  injective := fun equal => Fin.ext (congrArg (fun i : Fin 6 => i.val) equal)

private def scaleLayout : RateScaling.Layout 6 where
  index := Fin.natAdd 3
  injective := by
    intro i j equal
    have vals := congrArg (fun arm : Fin 6 => arm.val) equal
    change 3 + i.val = 3 + j.val at vals
    exact Fin.ext (Nat.add_left_cancel vals)

private def calibration : RateScaling.Calibration :=
  ⟨MultiplicationGate.fixedPass, ⟨⟨1, 256, by decide⟩, by decide⟩, by decide, by decide⟩

private def gates (i : Fin 2) : ArithmeticGate 6 :=
  if i.val = 0 then .multiply mulLayout MultiplicationGate.fixedPass (by decide)
  else .scale scaleLayout calibration

private def program := ArithmeticMenu.compile gates 0

private def rate (wide : Bool) (arm : Fin 6) : BoundedRate :=
  if arm.val = 0 then ⟨⟨1, 16, by decide⟩, by decide⟩
  else if arm.val = 1 ∨ arm.val = 4 then
    if wide then ⟨⟨1, 8, by decide⟩, by decide⟩ else ⟨⟨1, 16, by decide⟩, by decide⟩
  else if arm.val = 3 then
    if wide then ⟨⟨1, 128, by decide⟩, by decide⟩ else ⟨⟨1, 256, by decide⟩, by decide⟩
  else
    if wide then ⟨⟨1, 32, by decide⟩, by decide⟩ else ⟨⟨1, 16, by decide⟩, by decide⟩

private def factors (wide : Bool) (arm : Fin 6) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli (rate wide arm)

private theorem routable (wide : Bool) (block : Fin 2) : (program.gates block).Routable (factors wide) := by
  have blocks : ∀ block : Fin 2, block = 0 ∨ block = 1 := by decide
  rcases blocks block with rfl | rfl
  · change MultiplicationGate.RoutingConditions mulLayout MultiplicationGate.fixedPass (factors wide)
    cases wide <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · let tests := RateScaling.menu scaleLayout calibration
    change tests.Equations (factors wide) ∧
      ∀ row slot, (tests.rate (factors wide) row slot).LE (EqualQuotas.passLimit false)
    have equations : ∀ (wide : Bool) (row : Fin 2),
        ((tests.rate (factors wide) row 0).mul (tests.rate (factors wide) row 1)).Equiv (tests.pass row).val := by
      decide +kernel
    have small : ∀ (wide : Bool) (row slot : Fin 2),
        (tests.rate (factors wide) row slot).LE (EqualQuotas.passLimit false) := by decide +kernel
    exact ⟨equations wide, small wide⟩

private def witness (wide : Bool) : MenuAllocation program.law :=
  program.allocation (factors wide) (routable wide)

/-- The scaled product equation holds in every fit of the compiled
observations, including fits with other finite hidden topologies. -/
theorem fitted_scaled_product
    {projection : FiniteLatentProjection (MenuNative.signature program.defaultMenu 6)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature program.defaultMenu 6) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph program.defaultMenu 6).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference program.defaultMenu program.law).probVal event)) :
    let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities program.defaultMenu native projected)
    (rates 4).Equiv (QProb.scale 16 ((rates 0).mul (rates 1))) := by
  let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities program.defaultMenu native projected)
  have both := program.fitted_constraints native projected fit
  have product : (rates 3).Equiv ((rates 0).mul (rates 1)) := both 0
  have scaled : (calibration.left.val.mul (rates 4)).Equiv (calibration.right.val.mul (rates 3)) := both 1
  have calibrated (value : QProb) :
      (calibration.right.val.mul value).Equiv (calibration.left.val.mul (QProb.scale 16 value)) := by
    change (1 * value.num) * (4096 * value.den) = (1 * (16 * value.num)) * (256 * value.den)
    simp only [Nat.one_mul]
    calc
      _ = 4096 * (value.num * value.den) := by ac_rfl
      _ = _ := by change (16 * 256) * (value.num * value.den) = _; ac_rfl
  exact FixedMeasurementArithmetic.mul_cancel_positive calibration.leftPositive
    (QProb.equiv_trans scaled (QProb.equiv_trans (calibrated (rates 3))
      (QProb.mul_congr (QProb.equiv_refl _) (QProb.scale_congr 16 product))))

/-- Both fits agree on every observed event and realize distinct
native response rates at the final arm. -/
theorem scaled_product_witnesses (event : Event (MenuNative.signature program.defaultMenu 6).Assignment) :
    ((MenuNative.model program.defaultMenu (witness false)).observationalValue event).Equiv
      ((MenuNative.model program.defaultMenu (witness true)).observationalValue event) ∧
    (MultiplicationGate.armRate
      (MenuNative.nativeResponseParities program.defaultMenu (MenuNative.model program.defaultMenu (witness false))
        (fun _ _ => rfl)) 4).Equiv ⟨1, 16, by decide⟩ ∧
    (MultiplicationGate.armRate
      (MenuNative.nativeResponseParities program.defaultMenu (MenuNative.model program.defaultMenu (witness true))
        (fun _ _ => rfl)) 4).Equiv ⟨1, 8, by decide⟩ := by
  refine ⟨QProb.equiv_trans (program.allocation_fits _ (routable false) event)
    (QProb.equiv_symm (program.allocation_fits _ (routable true) event)), ?_, ?_⟩
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities _ _ 4 (singletonEvent true)) (by decide +kernel)
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities _ _ 4 (singletonEvent true)) (by decide +kernel)

private def affineLayout : AffineGate.Layout 8 := ⟨id, fun same => same⟩

private def lowerProduct : AffineGate.SourceRate :=
  ⟨AffineGate.sourceLower, by decide, by decide⟩

private def upperProduct : AffineGate.SourceRate :=
  ⟨AffineGate.sourceUpper, by decide, by decide⟩

/-- Both extremes of the multiplication output range fit the same
affine menu and map to the respective endpoints of the input range.
The larger product cannot map to the lower endpoint. -/
theorem affine_chart_ends :
    AffineGate.NativePair affineLayout lowerProduct.val MultiplicationGate.lowerBound ∧
      AffineGate.NativePair affineLayout upperProduct.val MultiplicationGate.upperBound ∧
      ¬ AffineGate.NativePair affineLayout upperProduct.val MultiplicationGate.lowerBound := by
  refine ⟨(AffineGate.fit_iff affineLayout lowerProduct _).mpr (by decide),
    (AffineGate.fit_iff affineLayout upperProduct _).mpr (by decide), ?_⟩
  intro fit
  have reject : ¬ MultiplicationGate.lowerBound.Equiv (AffineGate.evaluate upperProduct.val) := by decide
  exact reject ((AffineGate.fit_iff affineLayout upperProduct _).mp fit)

private def intervalLayout : TestedArms 3 3 := ⟨id, fun same => same⟩

private def positiveInterval : IntervalGate.Bounds := ⟨1, 2, 16, by decide, by decide⟩

/-- One observed law attains both interval endpoints. Smaller and
larger risks are excluded even when the hidden topology varies. -/
theorem interval_endpoints :
    IntervalGate.Attainable intervalLayout positiveInterval ⟨1, 16, by decide⟩ ∧
    IntervalGate.Attainable intervalLayout positiveInterval ⟨1, 8, by decide⟩ ∧
    ¬ IntervalGate.Attainable intervalLayout positiveInterval ⟨1, 32, by decide⟩ ∧
    ¬ IntervalGate.Attainable intervalLayout positiveInterval ⟨1, 4, by decide⟩ := by
  have tooSmall : ¬ positiveInterval.low.LE ⟨1, 32, by decide⟩ := by decide
  have tooLarge : ¬ (show QProb from ⟨1, 4, by decide⟩).LE positiveInterval.high := by decide
  exact ⟨(IntervalGate.attainable_iff _ _ _).mpr ⟨by decide, by decide⟩,
    (IntervalGate.attainable_iff _ _ _).mpr ⟨by decide, by decide⟩,
    fun fit => tooSmall ((IntervalGate.attainable_iff _ _ _).mp fit).1,
    fun fit => tooLarge ((IntervalGate.attainable_iff _ _ _).mp fit).2⟩

/-- A zero target remains attainable even though the same row must
realize an exact report distribution with zero all-pass mass. -/
theorem interval_zero_attained :
    IntervalGate.Attainable intervalLayout ⟨0, 1, 4, by decide, by decide⟩ QProb.zero :=
  (IntervalGate.attainable_iff _ _ _).mpr ⟨by decide, by decide⟩

/-!
## A product clipped by an interval observation

The first gate writes its product at arm 3. The next gate measures
that arm with two new routing arms. The product 1/256 fits the
compiled observation, whereas 1/128 satisfies the all-pass counts
but exceeds the interval's upper failure capacity.
-/

private def clipLayout : TestedArms 3 6 where
  index := Fin.natAdd 3
  injective := by
    intro i j equal
    have vals := congrArg (fun arm : Fin 6 => arm.val) equal
    change 3 + i.val = 3 + j.val at vals
    exact Fin.ext (Nat.add_left_cancel vals)

private def clipBounds : IntervalGate.Bounds := ⟨1, 2, 512, by decide, by decide⟩

private def clippedGates (i : Fin 2) : ArithmeticGate 6 :=
  if i.val = 0 then .multiply mulLayout MultiplicationGate.fixedPass (by decide)
  else .interval clipLayout clipBounds

private def clippedProgram := ArithmeticMenu.compile clippedGates 0

private def clippedRate (wide : Bool) (arm : Fin 6) : BoundedRate :=
  if arm.val = 0 then ⟨⟨1, 16, by decide⟩, by decide⟩
  else if arm.val = 1 then
    if wide then ⟨⟨1, 8, by decide⟩, by decide⟩ else ⟨⟨1, 16, by decide⟩, by decide⟩
  else if arm.val = 2 then
    if wide then ⟨⟨1, 32, by decide⟩, by decide⟩ else ⟨⟨1, 16, by decide⟩, by decide⟩
  else if arm.val = 3 then
    if wide then ⟨⟨1, 128, by decide⟩, by decide⟩ else ⟨⟨1, 256, by decide⟩, by decide⟩
  else if arm.val = 4 then
    if wide then ⟨⟨255, 1022, by decide⟩, by decide⟩ else ⟨⟨255, 511, by decide⟩, by decide⟩
  else ⟨QProb.one, by decide⟩

private def clippedFactors (wide : Bool) (arm : Fin 6) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli (clippedRate wide arm)

private theorem clippedRoutable (block : Fin 2) :
    (clippedProgram.gates block).Routable (clippedFactors false) := by
  have blocks : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases blocks block with rfl | rfl
  · change MultiplicationGate.RoutingConditions mulLayout MultiplicationGate.fixedPass (clippedFactors false)
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · change IntervalGate.Routable clipLayout clipBounds (clippedFactors false)
    exact ⟨by decide, by decide, by decide, by decide⟩

private def clippedWitness := clippedProgram.allocation (clippedFactors false) clippedRoutable

/-- The selected product at the interval endpoint has a native fit
of the full observation, including the selector and both settings. -/
theorem clipped_product_attained (event : Event (MenuNative.signature clippedProgram.defaultMenu 6).Assignment) :
    ((MenuNative.model clippedProgram.defaultMenu clippedWitness).observationalValue event).Equiv
      ((MenuNative.reference clippedProgram.defaultMenu clippedProgram.law).probVal event) ∧
    (MultiplicationGate.armRate
      (MenuNative.nativeResponseParities clippedProgram.defaultMenu
        (MenuNative.model clippedProgram.defaultMenu clippedWitness) (fun _ _ => rfl)) 3).Equiv
      ⟨1, 256, by decide⟩ := by
  refine ⟨clippedProgram.allocation_fits _ clippedRoutable event, ?_⟩
  exact QProb.equiv_trans (MenuNative.model_nativeResponseParities _ _ 3 (singletonEvent true)) (by decide)

/-- The wider operand pair obeys every advertised all-pass product
in the compiled menu. Its exclusion requires the report capacities. -/
theorem wide_product_obeys_all_pass : clippedProgram.law.ProductEquations (clippedFactors true) := by
  have finite : ∀ row, ((clippedProgram.law.reports row).probVal Option.isNone).Equiv
      (FiniteProduct.qProduct 6 (fun arm =>
        if clippedProgram.law.active row arm then
          ((clippedFactors true) arm).probVal (singletonEvent (clippedProgram.law.demand row arm))
        else QProb.one)) := by decide +kernel
  exact finite

/-- Any finite hidden DAG fitting this same observation must reject
the wider operand pair, even though its all-pass equations hold. -/
theorem clipped_product_rejects_wide
    {projection : FiniteLatentProjection (MenuNative.signature clippedProgram.defaultMenu 6)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature clippedProgram.defaultMenu 6) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph clippedProgram.defaultMenu 6).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference clippedProgram.defaultMenu clippedProgram.law).probVal event)) :
    let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities clippedProgram.defaultMenu native projected)
    (rates 0).Equiv ⟨1, 16, by decide⟩ → (rates 1).Equiv ⟨1, 8, by decide⟩ → False := by
  intro rates left right
  have constraints := clippedProgram.fitted_constraints native projected fit
  have product : (rates 3).Equiv ((rates 0).mul (rates 1)) := constraints 0
  have interval : clipBounds.low.LE (rates 3) ∧ (rates 3).LE clipBounds.high := constraints 1
  have wide : (rates 3).Equiv ⟨1, 128, by decide⟩ :=
    QProb.equiv_trans product (QProb.equiv_trans (QProb.mul_congr left right) (by decide))
  have exceeds : ¬ (show QProb from ⟨1, 128, by decide⟩).LE clipBounds.high := by decide
  exact exceeds (QProb.le_congr wide (QProb.equiv_refl _) interval.2)

private def registerLayout : RegisterAddition.Layout 13 := ⟨id, fun same => same⟩

private def registerZero : BoundedRate := ⟨QProb.zero, by decide⟩
private def registerOne : BoundedRate := ⟨QProb.one, by decide⟩

/-- The same native addition law attains both a double-zero sum and
a sum reaching the top of the unit interval. The fixed positive
offset keeps all four gate witnesses defined. -/
theorem register_addition_zero_and_one :
    RegisterAddition.NativeTriple registerLayout registerZero registerZero registerZero ∧
    RegisterAddition.NativeTriple registerLayout registerZero registerOne registerOne ∧
    ¬ RegisterAddition.NativeTriple registerLayout registerOne registerOne registerOne := by
  have wrong : ¬ QProb.one.Equiv (QProb.one.add QProb.one) := by decide
  exact ⟨(RegisterAddition.fit_iff _ _ _ _).mpr (by decide),
    (RegisterAddition.fit_iff _ _ _ _).mpr (by decide),
    fun fit => wrong ((RegisterAddition.fit_iff _ _ _ _).mp fit)⟩

/-- The multiplication balance detects an encoded zero without any
division by a decoded operand. -/
theorem register_product_zero_balance :
    (RegisterRate.productLeft (RegisterRate.encode QProb.zero) (RegisterRate.encode QProb.one)).Equiv
      (RegisterRate.productRight (RegisterRate.encode QProb.zero) (RegisterRate.encode QProb.one)
        (RegisterRate.encode QProb.zero)) ∧
    ¬ (RegisterRate.productLeft (RegisterRate.encode QProb.zero) (RegisterRate.encode QProb.one)).Equiv
      (RegisterRate.productRight (RegisterRate.encode QProb.zero) (RegisterRate.encode QProb.one)
        (RegisterRate.encode QProb.one)) := by
  have wrong : ¬ QProb.one.Equiv (QProb.zero.mul QProb.one) := by decide
  exact ⟨(RegisterRate.product_balance_iff _ _ _).mpr (by decide),
    fun balance => wrong ((RegisterRate.product_balance_iff _ _ _).mp balance)⟩

private def productRegisterLayout : RegisterMultiplication.Layout 32 := ⟨id, fun same => same⟩
private def registerHalf : BoundedRate := ⟨⟨1, 2, by decide⟩, by decide⟩
private def registerQuarter : BoundedRate := ⟨⟨1, 4, by decide⟩, by decide⟩

/-- One complete native observation admits the zero, interior and unit
products. It excludes an incorrect interior product on every finite
hidden topology with the declared projection. -/
theorem native_register_products :
    RegisterMultiplication.NativeTriple productRegisterLayout registerZero registerOne registerZero ∧
    RegisterMultiplication.NativeTriple productRegisterLayout registerHalf registerHalf registerQuarter ∧
    RegisterMultiplication.NativeTriple productRegisterLayout registerOne registerOne registerOne ∧
    ¬ RegisterMultiplication.NativeTriple productRegisterLayout registerHalf registerHalf registerHalf := by
  have wrong : ¬ registerHalf.val.Equiv (registerHalf.val.mul registerHalf.val) := by decide
  exact ⟨(RegisterMultiplication.fit_iff _ _ _ _).mpr (by decide),
    (RegisterMultiplication.fit_iff _ _ _ _).mpr (by decide),
    (RegisterMultiplication.fit_iff _ _ _ _).mpr (by decide),
    fun fit => wrong ((RegisterMultiplication.fit_iff _ _ _ _).mp fit)⟩

end Thesis.Causality.ResponseParityMeasurement.ArithmeticMenu.Examples
