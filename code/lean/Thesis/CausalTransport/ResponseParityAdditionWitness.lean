import Thesis.CausalTransport.ResponseParityAddition

namespace Thesis.Causality.ResponseParityMeasurement.AdditionGate

open Probability FiniteProbRecord QualitativeTies

/-!
# Realize all sums on the declared input box

The ratio factor uses masses proportional to the left and right
operands on a common scale. This realizes both complementary rates in
one record. Each of the two auxiliary rates is the fixed pass mass
divided by its positive operand.
-/

abbrev InputRate := MultiplicationGate.InputRate

private def sumRate (a b : InputRate) : QProb := a.val.add b.val

private theorem input_positive (a : InputRate) : 0 < a.val.num := by
  have lower := a.lower
  change 1 * a.val.den ≤ a.val.num * 16 at lower
  exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one a.val.den_pos) lower)

private theorem sum_bound (a b : InputRate) : (sumRate a b).LE EqualQuotas.quarter :=
  QProb.le_trans (QProb.add_le_add a.upper b.upper) (by decide)

private def sideInput (a b : InputRate) (side : Bool) : InputRate := if side then b else a

private def slackRate (a : InputRate) : QProb := fixedPass.val.div a.val (input_positive a)

private theorem slack_bound (a : InputRate) : (slackRate a).LE EqualQuotas.quarter := by
  have lower := a.lower
  change 1 * a.val.den ≤ a.val.num * 16 at lower
  change (1 * a.val.den) * 4 ≤ 1 * (4096 * a.val.num)
  omega

private theorem slack_product (a : InputRate) : ((slackRate a).mul a.val).Equiv fixedPass.val :=
  QProb.equiv_trans (QProb.mul_comm _ _) (QProb.mul_div_cancel fixedPass.val a.val (input_positive a))

private def leftMass (a b : InputRate) : Nat := a.val.num * b.val.den
private def rightMass (a b : InputRate) : Nat := b.val.num * a.val.den
private def ratioTotal (a b : InputRate) : Nat := leftMass a b + rightMass a b

private def ratioFactor (a b : InputRate) : FiniteProbRecord Bool where
  atoms := [(false, rightMass a b), (true, leftMass a b)]
  den := ratioTotal a b
  den_pos := Nat.lt_of_lt_of_le (Nat.mul_pos (input_positive a) b.val.den_pos) (Nat.le_add_right _ _)
  total_mass := by
    simp only [totalMass, Nat.add_zero, ratioTotal]
    exact Nat.add_comm _ _

private theorem dominates (a b : InputRate) : leftMass a b ≤ 2 * rightMass a b := by
  have bound : a.val.LE (QProb.scale 2 b.val) :=
    QProb.le_trans a.upper (QProb.le_trans (by decide) (QProb.scale_le_scale 2 b.lower))
  change leftMass a b ≤ (2 * b.val.num) * a.val.den at bound
  rw [Nat.mul_assoc] at bound
  exact bound

private theorem ratio_bound (a b : InputRate) (side : Bool) :
    ((ratioFactor a b).probVal (singletonEvent (!side))).LE EqualQuotas.threeQuarters := by
  have left := dominates a b
  have right := dominates b a
  change rightMass a b ≤ 2 * leftMass a b at right
  cases side
  · change (leftMass a b + 0) * 4 ≤ 3 * ratioTotal a b
    unfold ratioTotal
    omega
  · change (rightMass a b + 0) * 4 ≤ 3 * ratioTotal a b
    unfold ratioTotal
    omega

private theorem sum_ratio (a b : InputRate) (side : Bool) :
    ((sumRate a b).mul ((ratioFactor a b).probVal (singletonEvent (!side)))).Equiv (sideInput a b side).val := by
  cases side
  · change (ratioTotal a b * (leftMass a b + 0)) * a.val.den =
      a.val.num * ((a.val.den * b.val.den) * ratioTotal a b)
    simp only [Nat.add_zero, leftMass]
    ac_rfl
  · change (ratioTotal a b * (rightMass a b + 0)) * b.val.den =
      b.val.num * ((a.val.den * b.val.den) * ratioTotal a b)
    simp only [Nat.add_zero, rightMass]
    ac_rfl

private def inputFactor (a : InputRate) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨a.val, QProb.le_trans a.upper (by decide)⟩

private def resultFactor (a b : InputRate) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨sumRate a b, QProb.le_trans (sum_bound a b) (by decide)⟩

private def slackFactor (a : InputRate) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨slackRate a, QProb.le_trans (slack_bound a) (by decide)⟩

private def slotFactor (a b : InputRate) (slot : Fin 6) : FiniteProbRecord Bool :=
  if slot.val = 0 then inputFactor a
  else if slot.val = 1 then inputFactor b
  else if slot.val = 2 then resultFactor a b
  else if slot.val = 3 then ratioFactor a b
  else if slot.val = 4 then slackFactor a
  else slackFactor b

variable {count : Nat} (layout : Layout count)

/-- Assign the gate factors, retaining any background factors at the
other observed arms. -/
def boxFactors (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (arm : Fin count) :
    FiniteProbRecord Bool :=
  match layout.lookup arm with
  | none => background arm
  | some slot => slotFactor a b slot

theorem boxFactors_outside (a b : InputRate) (background : Fin count → FiniteProbRecord Bool)
    {arm : Fin count} (untested : layout.lookup arm = none) :
    boxFactors layout a b background arm = background arm := by
  simp only [boxFactors, untested]

private theorem slot_factor (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (slot : Fin 6) :
    boxFactors layout a b background (layout.index slot) = slotFactor a b slot := by
  simp only [boxFactors, layout.lookup_index]

theorem box_operand_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    MultiplicationGate.armRate (boxFactors layout a b background) (operand layout side) = (sideInput a b side).val := by
  unfold MultiplicationGate.armRate operand
  rw [slot_factor]
  cases side <;> exact FixedMeasurementArithmetic.bernoulli_true _

theorem box_result_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (boxFactors layout a b background) (result layout) = a.val.add b.val := by
  unfold MultiplicationGate.armRate result
  rw [slot_factor]
  exact FixedMeasurementArithmetic.bernoulli_true _

private theorem box_auxiliary_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    MultiplicationGate.armRate (boxFactors layout a b background) (auxiliary layout side) =
      slackRate (sideInput a b side) := by
  unfold MultiplicationGate.armRate auxiliary
  rw [slot_factor]
  cases side <;> exact FixedMeasurementArithmetic.bernoulli_true _

private theorem box_ratio_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    ratioRate layout (boxFactors layout a b background) side =
      (ratioFactor a b).probVal (singletonEvent (!side)) := by
  unfold ratioRate ratio
  rw [slot_factor]
  rfl

theorem box_routing (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    RoutingConditions layout (boxFactors layout a b background) where
  operandSmall := fun side => by
    rw [box_operand_rate]
    exact QProb.le_trans (sideInput a b side).upper (by decide)
  resultSmall := by
    rw [box_result_rate]
    exact sum_bound a b
  ratioBound := fun side => by
    rw [box_ratio_rate]
    exact ratio_bound a b side
  auxiliarySmall := fun side => by
    rw [box_auxiliary_rate]
    exact slack_bound (sideInput a b side)
  triplePass := fun side => by
    rw [box_result_rate, box_ratio_rate, box_auxiliary_rate]
    exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (sum_ratio a b side))
      (slack_product (sideInput a b side))
  pairPass := fun side => by
    rw [box_operand_rate, box_auxiliary_rate]
    exact slack_product (sideInput a b side)

def boxAllocation (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    MenuAllocation (law layout) :=
  allocation layout (boxFactors layout a b background) (box_routing layout a b background)

theorem box_fits (a b : InputRate) (background : Fin count → FiniteProbRecord Bool)
    (event : Event (MenuNative.signature (0 : Fin 4) count).Assignment) :
    ((MenuNative.model 0 (boxAllocation layout a b background)).observationalValue event).Equiv
      ((MenuNative.reference 0 (law layout)).probVal event) :=
  MenuNative.model_fits 0 (boxAllocation layout a b background) event

/-- On the operand box, the set of attainable native rate triples
under the one fixed observed law is exactly the graph of addition. -/
theorem box_fit_iff (a b : InputRate) (z : QProb) :
    (∃ (projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 4) count))
      (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 4) count) projection)
      (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph (0 : Fin 4) count).bidirected i j),
      (∀ event, (native.observationalValue event).Equiv ((MenuNative.reference 0 (law layout)).probVal event)) ∧
        let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities 0 native projected)
        (rates (operand layout false)).Equiv a.val ∧ (rates (operand layout true)).Equiv b.val ∧
          (rates (result layout)).Equiv z) ↔ z.Equiv (a.val.add b.val) := by
  constructor
  · rintro ⟨projection, native, projected, fit, aRate, bRate, zRate⟩
    refine QProb.equiv_trans (QProb.equiv_symm zRate) ?_
    exact QProb.equiv_trans (fitted_addition layout native projected fit) (QProb.add_congr aRate bRate)
  · intro equal
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let witness := boxAllocation layout a b background
    refine ⟨_, MenuNative.model 0 witness, fun _ _ => rfl, box_fits layout a b background, ?_⟩
    have assigned (i : Fin count) (p : QProb) (rate_eq : MultiplicationGate.armRate witness.factors i = p) :
        (MultiplicationGate.armRate
          (MenuNative.nativeResponseParities 0 (MenuNative.model 0 witness) (fun _ _ => rfl)) i).Equiv p := by
      rw [← rate_eq]
      exact MenuNative.model_nativeResponseParities 0 witness i (singletonEvent true)
    exact ⟨assigned _ _ (box_operand_rate layout a b background false),
      assigned _ _ (box_operand_rate layout a b background true),
      QProb.equiv_trans (assigned _ _ (box_result_rate layout a b background)) (QProb.equiv_symm equal)⟩

end Thesis.Causality.ResponseParityMeasurement.AdditionGate
