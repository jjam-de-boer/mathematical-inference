import Thesis.CausalTransport.ResponseParityAdditionWitness
import Thesis.CausalTransport.ResponseParityArithmeticMenu
import Thesis.CausalTransport.ResponseParityRegister

namespace Thesis.Causality.ResponseParityMeasurement.RegisterAddition

open Probability QualitativeTies FiniteProbRecord

/-!
# Native addition with one shared register encoding

An observed menu computes the two sides of the register sum
balance, then compares them with a rate copy. The offset is
calibrated independently. The three boundary arms encode values
in the rational unit interval, so logical zero uses a positive
physical factor and does not invalidate either sum's routing.
-/

abbrev Layout (count : Nat) := TestedArms 13 count

variable {count : Nat} (layout : Layout count)

private def leftSide : AdditionGate.Layout count where
  index := fun i => layout.index (i.castAdd 7)
  injective := fun equal => Fin.ext (congrArg (fun i : Fin 13 => i.val) (layout.injective equal))

private def rightSlot (i : Fin 6) : Fin 13 := (Fin.natAdd 6 i).castSucc

private def rightSide : AdditionGate.Layout count where
  index := fun i => layout.index (rightSlot i)
  injective := by
    intro i j equal
    have vals := congrArg (fun arm : Fin 13 => arm.val) (layout.injective equal)
    change 6 + i.val = 6 + j.val at vals
    exact Fin.ext (Nat.add_left_cancel vals)

private def checkSlot (i : Fin 3) : Fin 13 :=
  if i.val = 0 then 2 else if i.val = 1 then 8 else 12

private def comparison : RateScaling.Layout count where
  index := fun i => layout.index (checkSlot i)
  injective := by
    have distinct : ∀ i j : Fin 3, checkSlot i = checkSlot j → i = j := by decide
    intro i j equal
    exact distinct i j (layout.injective equal)

def left : Fin count := AdditionGate.operand (leftSide layout) false
def right : Fin count := AdditionGate.operand (leftSide layout) true
def result : Fin count := AdditionGate.operand (rightSide layout) false

private def zero : BoundedRate := ⟨QProb.zero, by decide⟩
private def offset : BoundedRate := ⟨RegisterRate.offset, by decide⟩

private def calibration : RateScaling.Calibration :=
  .copy MultiplicationGate.fixedPass (by decide)

/-- The four gate descriptions can also be placed in a larger menu
with other gates reading the same boundary arms. -/
def gates (i : Fin 4) : ArithmeticGate count :=
  if i.val = 0 then .add (leftSide layout)
  else if i.val = 1 then .add (rightSide layout)
  else if i.val = 2 then .constant (AdditionGate.operand (rightSide layout) true) offset
  else .scale (comparison layout) calibration

/-- The arithmetic rows use only arms of their containing layout. -/
theorem gates_within (scope : Fin count → Prop) (included : ∀ i, scope (layout.index i)) (j : Fin 4) :
    (gates layout j).Within scope := by
  have each : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases each j with rfl | rfl | rfl | rfl
  · exact fun i => included (i.castAdd 7)
  · exact fun i => included (rightSlot i)
  · exact included (rightSlot 1)
  · exact fun i => included (checkSlot i)

def program := ArithmeticMenu.compile (gates layout) 0

/-- All four arithmetic relations refer to the same factors. Cancel
the positive copy calibration before substituting the two sums. -/
theorem balance_of_constraints (bank : Fin count → FiniteProbRecord Bool)
    (constraints : ∀ i, (gates layout i).Constraint bank) :
    let rate := MultiplicationGate.armRate bank
    ((rate (left layout)).add (rate (right layout))).Equiv
      ((rate (result layout)).add RegisterRate.offset) := by
  let rate := MultiplicationGate.armRate bank
  have first : (rate (RateScaling.left (comparison layout))).Equiv
      ((rate (left layout)).add (rate (right layout))) := constraints 0
  have second : (rate (RateScaling.right (comparison layout))).Equiv
      ((rate (result layout)).add (rate (AdditionGate.operand (rightSide layout) true))) := constraints 1
  have calibrated : (rate (AdditionGate.operand (rightSide layout) true)).Equiv RegisterRate.offset :=
    constraints 2
  have copied : (calibration.left.val.mul (rate (RateScaling.right (comparison layout)))).Equiv
      (calibration.left.val.mul (rate (RateScaling.left (comparison layout)))) := constraints 3
  exact QProb.equiv_trans (QProb.equiv_symm first)
    (QProb.equiv_trans (QProb.equiv_symm (FixedMeasurementArithmetic.mul_cancel_positive calibration.leftPositive copied))
      (QProb.equiv_trans second (QProb.add_congr (QProb.equiv_refl _) calibrated)))

private def operands (x y : BoundedRate) : AdditionGate.QuotaOperands :=
  .ofBox (RegisterRate.input x) (RegisterRate.input y)

private theorem sum_lower (x y : BoundedRate) :
    (show QProb from ⟨1, 8, by decide⟩).LE ((RegisterRate.encode x.val).add (RegisterRate.encode y.val)) :=
  QProb.le_trans (by decide) (QProb.add_le_add (RegisterRate.input x).lower (RegisterRate.input y).lower)

private def summed (x y : BoundedRate) : RateScaling.Rate where
  val := (RegisterRate.encode x.val).add (RegisterRate.encode y.val)
  positive := by
    change 0 < (x.val.num + x.val.den) * (16 * y.val.den) + _
    exact Nat.lt_of_lt_of_le
      (Nat.mul_pos (Nat.lt_of_lt_of_le x.val.den_pos (Nat.le_add_left _ _)) (Nat.mul_pos (by decide) y.val.den_pos))
      (Nat.le_add_right _ _)
  small :=
    QProb.le_trans (QProb.add_le_add (RegisterRate.input x).upper (RegisterRate.input y).upper) (by decide)

private theorem room (x y : BoundedRate) :
    calibration.left.val.LE ((summed x y).val.mul (EqualQuotas.passLimit false)) :=
  QProb.le_trans (by decide) (QProb.mul_le_mul (sum_lower x y) (QProb.le_refl _))

private def comparisonFactors (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) :=
  RateScaling.factors (comparison layout) calibration (summed x y) (summed z zero) (room x y) background

private def rightFactors (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) :=
  AdditionGate.quotaFactors (rightSide layout) (operands z zero) (comparisonFactors layout x y z background)

/-- Install both sums over the comparison factor bank. Each sum
assigns its own auxiliary factors. The comparison's private factor
survives both installations. -/
def factors (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) :=
  AdditionGate.quotaFactors (leftSide layout) (operands x y) (rightFactors layout x y z background)

private theorem outsideLeft {slot : Fin 13} (outside : 6 ≤ slot.val) :
    (leftSide layout).lookup (layout.index slot) = none := by
  cases found : (leftSide layout).lookup (layout.index slot) with
  | none => rfl
  | some i =>
    have equal := layout.injective ((leftSide layout).lookup_sound found)
    have vals := congrArg (fun index : Fin 13 => index.val) equal
    change i.val = slot.val at vals
    have lt := i.isLt
    omega

private theorem outsideRight {slot : Fin 13} (outside : 12 ≤ slot.val) :
    (rightSide layout).lookup (layout.index slot) = none := by
  cases found : (rightSide layout).lookup (layout.index slot) with
  | none => rfl
  | some i =>
    have equal := layout.injective ((rightSide layout).lookup_sound found)
    have vals := congrArg (fun index : Fin 13 => index.val) equal
    change 6 + i.val = slot.val at vals
    have lt := i.isLt
    omega

private theorem factors_at_right (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool)
    (i : Fin 6) :
    factors layout x y z background ((rightSide layout).index i) =
      rightFactors layout x y z background ((rightSide layout).index i) :=
  AdditionGate.quotaFactors_outside _ _ _ (outsideLeft layout (slot := rightSlot i) (Nat.le_add_right _ _))

theorem boundary_rates (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) :
    let rate := MultiplicationGate.armRate (factors layout x y z background)
    rate (left layout) = RegisterRate.encode x.val ∧ rate (right layout) = RegisterRate.encode y.val ∧
      rate (result layout) = RegisterRate.encode z.val := by
  refine ⟨AdditionGate.quota_operand_rate _ _ _ false, AdditionGate.quota_operand_rate _ _ _ true, ?_⟩
  unfold MultiplicationGate.armRate result AdditionGate.operand
  rw [factors_at_right]
  exact AdditionGate.quota_operand_rate _ _ _ false

/-- A rational sum in the unit interval gives an honest joint
allocation for every declared row of the chart program. -/
theorem routed (x y z : BoundedRate) (sum : z.val.Equiv (x.val.add y.val))
    (background : Fin count → FiniteProbRecord Bool) (block : Fin 4) :
    (gates layout block).Routable (factors layout x y z background) := by
  let bank := factors layout x y z background
  have casesBlock : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases casesBlock block with rfl | rfl | rfl | rfl
  · exact AdditionGate.quota_routing (leftSide layout) (operands x y) _
  · apply AdditionGate.quota_routing_of_factors (rightSide layout) (operands z zero) bank
    intro i
    dsimp only [bank]
    rw [factors_at_right]
    simp only [rightFactors, AdditionGate.quotaFactors, (rightSide layout).lookup_index i]
  · change (MultiplicationGate.armRate bank (AdditionGate.operand (rightSide layout) true)).Equiv offset.val
    have installed : MultiplicationGate.armRate bank (AdditionGate.operand (rightSide layout) true) = offset.val := by
      unfold MultiplicationGate.armRate AdditionGate.operand
      dsimp only [bank]
      rw [factors_at_right]
      exact AdditionGate.quota_operand_rate _ _ _ true
    rw [installed]
    exact QProb.equiv_refl _
  · have same := (RegisterRate.sum_balance_iff x.val y.val z.val).mpr sum
    have copied : (calibration.left.val.mul (summed z zero).val).Equiv
        (calibration.right.val.mul (summed x y).val) :=
      QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm same)
    have first : MultiplicationGate.armRate bank (RateScaling.left (comparison layout)) = (summed x y).val :=
      AdditionGate.quota_result_rate _ _ _
    have second : MultiplicationGate.armRate bank (RateScaling.right (comparison layout)) = (summed z zero).val := by
      change MultiplicationGate.armRate bank (AdditionGate.result (rightSide layout)) = _
      unfold MultiplicationGate.armRate AdditionGate.result
      dsimp only [bank]
      rw [factors_at_right]
      exact AdditionGate.quota_result_rate _ _ _
    have slack : MultiplicationGate.armRate bank (RateScaling.auxiliary (comparison layout)) =
        RateScaling.slackRate calibration (summed x y) := by
      change ((factors layout x y z background) (layout.index 12)).probVal (singletonEvent true) = _
      rw [factors, AdditionGate.quotaFactors_outside _ _ _ (outsideLeft layout (slot := 12) (by decide))]
      rw [rightFactors, AdditionGate.quotaFactors_outside _ _ _ (outsideRight layout (slot := 12) (by decide))]
      exact (RateScaling.selected_rates (comparison layout) calibration (summed x y) (summed z zero)
        (room x y) background).2.2
    exact RateScaling.routable_of_rates (comparison layout) calibration (summed x y) (summed z zero)
      (room x y) copied bank first second slack

/-- The gate law is independent of the chosen operand values. A
native fit realizes a triple when the three boundary rates are its
encoded values. -/
def NativeTriple (x y z : BoundedRate) : Prop :=
  ∃ (projection : FiniteLatentProjection (MenuNative.signature (program layout).defaultMenu count))
    (native : FiniteHiddenDAGSCM (MenuNative.signature (program layout).defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph (program layout).defaultMenu count).bidirected i j),
    (∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference (program layout).defaultMenu (program layout).law).probVal event)) ∧
      let rate := MultiplicationGate.armRate (MenuNative.nativeResponseParities (program layout).defaultMenu native projected)
      (rate (left layout)).Equiv (RegisterRate.encode x.val) ∧
      (rate (right layout)).Equiv (RegisterRate.encode y.val) ∧
      (rate (result layout)).Equiv (RegisterRate.encode z.val)

/-- At the one observed law, the encoded unit triples attained by
native fits are exactly those with the indicated decoded sum. -/
theorem fit_iff (x y z : BoundedRate) :
    NativeTriple layout x y z ↔ z.val.Equiv (x.val.add y.val) := by
  constructor
  · rintro ⟨projection, native, projected, fit, first, second, resultRate⟩
    have balance := balance_of_constraints layout _ ((program layout).fitted_constraints native projected fit)
    apply (RegisterRate.sum_balance_iff x.val y.val z.val).mp
    exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm first) (QProb.equiv_symm second))
      (QProb.equiv_trans balance (QProb.add_congr resultRate (QProb.equiv_refl _)))
  · intro sum
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let bank := factors layout x y z background
    let witness := (program layout).allocation bank (routed layout x y z sum background)
    let native := MenuNative.model (program layout).defaultMenu witness
    refine ⟨_, native, fun _ _ => rfl, MenuNative.model_fits _ witness, ?_⟩
    have assigned (i : Fin count) (value : QProb) (exactRate : MultiplicationGate.armRate bank i = value) :
        (MultiplicationGate.armRate
          (MenuNative.nativeResponseParities (program layout).defaultMenu native (fun _ _ => rfl)) i).Equiv value := by
      have actual := MenuNative.model_nativeResponseParities (program layout).defaultMenu witness i (singletonEvent true)
      exact QProb.equiv_trans actual (exactRate ▸ QProb.equiv_refl _)
    obtain ⟨first, second, third⟩ := boundary_rates layout x y z background
    exact ⟨assigned _ _ first, assigned _ _ second, assigned _ _ third⟩

end Thesis.Causality.ResponseParityMeasurement.RegisterAddition
