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

/-- The arithmetic conditions sufficient for the asymmetric report
quotas. The operands may have different bounds as long as their sum,
complementary ratios, and auxiliary rates remain in the quota range. -/
structure QuotaOperands where
  left : QProb
  right : QProb
  leftSmall : left.LE EqualQuotas.quarter
  rightSmall : right.LE EqualQuotas.quarter
  sumSmall : (left.add right).LE EqualQuotas.quarter
  leftRoom : fixedPass.val.LE (left.mul EqualQuotas.quarter)
  rightRoom : fixedPass.val.LE (right.mul EqualQuotas.quarter)
  leftCompare : left.LE (QProb.scale 3 right)
  rightCompare : right.LE (QProb.scale 3 left)

namespace QuotaOperands

def value (inputs : QuotaOperands) (side : Bool) : QProb := if side then inputs.right else inputs.left

private theorem operand_small (inputs : QuotaOperands) (side : Bool) : (inputs.value side).LE EqualQuotas.quarter := by
  cases side
  · exact inputs.leftSmall
  · exact inputs.rightSmall

private theorem room (inputs : QuotaOperands) (side : Bool) :
    fixedPass.val.LE ((inputs.value side).mul EqualQuotas.quarter) := by
  cases side
  · exact inputs.leftRoom
  · exact inputs.rightRoom

private theorem operand_positive (inputs : QuotaOperands) (side : Bool) :
    0 < (inputs.value side).num := by
  have bound := inputs.room side
  change 1 * ((inputs.value side).den * 4) ≤ ((inputs.value side).num * 1) * 4096 at bound
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one (Nat.mul_pos (inputs.value side).den_pos (by decide))) bound))

private def slackRate (inputs : QuotaOperands) (side : Bool) : QProb :=
  fixedPass.val.div (inputs.value side) (inputs.operand_positive side)

private theorem slack_bound (inputs : QuotaOperands) (side : Bool) :
    (inputs.slackRate side).LE EqualQuotas.quarter := by
  have bound := inputs.room side
  change 1 * ((inputs.value side).den * 4) ≤ ((inputs.value side).num * 1) * 4096 at bound
  change (1 * (inputs.value side).den) * 4 ≤ 1 * (4096 * (inputs.value side).num)
  simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_comm 4096] using bound

private theorem slack_product (inputs : QuotaOperands) (side : Bool) :
    ((inputs.slackRate side).mul (inputs.value side)).Equiv fixedPass.val :=
  QProb.equiv_trans (QProb.mul_comm _ _)
    (QProb.mul_div_cancel fixedPass.val _ (inputs.operand_positive side))

private def leftMass (inputs : QuotaOperands) : Nat := inputs.left.num * inputs.right.den
private def rightMass (inputs : QuotaOperands) : Nat := inputs.right.num * inputs.left.den
private def ratioTotal (inputs : QuotaOperands) : Nat := inputs.leftMass + inputs.rightMass

private def ratioFactor (inputs : QuotaOperands) : FiniteProbRecord Bool where
  atoms := [(false, inputs.rightMass), (true, inputs.leftMass)]
  den := inputs.ratioTotal
  den_pos := Nat.lt_of_lt_of_le (Nat.mul_pos (inputs.operand_positive false) inputs.right.den_pos) (Nat.le_add_right _ _)
  total_mass := by
    simp only [totalMass, Nat.add_zero, ratioTotal]
    exact Nat.add_comm _ _

private theorem ratio_bound (inputs : QuotaOperands) (side : Bool) :
    ((inputs.ratioFactor).probVal (singletonEvent (!side))).LE EqualQuotas.threeQuarters := by
  have left := inputs.leftCompare
  have right := inputs.rightCompare
  change inputs.leftMass ≤ (3 * inputs.right.num) * inputs.left.den at left
  change inputs.rightMass ≤ (3 * inputs.left.num) * inputs.right.den at right
  rw [Nat.mul_assoc] at left right
  change inputs.leftMass ≤ 3 * inputs.rightMass at left
  change inputs.rightMass ≤ 3 * inputs.leftMass at right
  cases side
  · change (inputs.leftMass + 0) * 4 ≤ 3 * inputs.ratioTotal
    unfold ratioTotal
    omega
  · change (inputs.rightMass + 0) * 4 ≤ 3 * inputs.ratioTotal
    unfold ratioTotal
    omega

private theorem sum_ratio (inputs : QuotaOperands) (side : Bool) :
    ((inputs.left.add inputs.right).mul (inputs.ratioFactor.probVal (singletonEvent (!side)))).Equiv
      (inputs.value side) := by
  cases side
  · change (inputs.ratioTotal * (inputs.leftMass + 0)) * inputs.left.den =
      inputs.left.num * ((inputs.left.den * inputs.right.den) * inputs.ratioTotal)
    simp only [Nat.add_zero, leftMass]
    ac_rfl
  · change (inputs.ratioTotal * (inputs.rightMass + 0)) * inputs.right.den =
      inputs.right.num * ((inputs.left.den * inputs.right.den) * inputs.ratioTotal)
    simp only [Nat.add_zero, rightMass]
    ac_rfl

private def inputFactor (inputs : QuotaOperands) (side : Bool) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨inputs.value side, QProb.le_trans (inputs.operand_small side) (by decide)⟩

private def resultFactor (inputs : QuotaOperands) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨inputs.left.add inputs.right, QProb.le_trans inputs.sumSmall (by decide)⟩

private def slackFactor (inputs : QuotaOperands) (side : Bool) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨inputs.slackRate side, QProb.le_trans (inputs.slack_bound side) (by decide)⟩

/-- The factor installed at each of the six addition arms. The ratio
arm uses the canonical two-cell law, including its false-cell weight. -/
def slotFactor (inputs : QuotaOperands) (slot : Fin 6) : FiniteProbRecord Bool :=
  if slot.val = 0 then inputs.inputFactor false
  else if slot.val = 1 then inputs.inputFactor true
  else if slot.val = 2 then inputs.resultFactor
  else if slot.val = 3 then inputs.ratioFactor
  else if slot.val = 4 then inputs.slackFactor false
  else inputs.slackFactor true

end QuotaOperands

variable {count : Nat} (layout : Layout count)

/-- Assign the gate factors, retaining any background factors at the
other observed arms. -/
def quotaFactors (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) (arm : Fin count) :
    FiniteProbRecord Bool :=
  match layout.lookup arm with
  | none => background arm
  | some slot => inputs.slotFactor slot

theorem quotaFactors_outside (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool)
    {arm : Fin count} (untested : layout.lookup arm = none) :
    quotaFactors layout inputs background arm = background arm := by
  simp only [quotaFactors, untested]

theorem quotaFactors_index (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) (slot : Fin 6) :
    quotaFactors layout inputs background (layout.index slot) = inputs.slotFactor slot := by
  simp only [quotaFactors, layout.lookup_index]

theorem quota_operand_rate (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    MultiplicationGate.armRate (quotaFactors layout inputs background) (operand layout side) = inputs.value side := by
  unfold MultiplicationGate.armRate operand
  rw [quotaFactors_index]
  cases side <;> exact FixedMeasurementArithmetic.bernoulli_true _

theorem quota_result_rate (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (quotaFactors layout inputs background) (result layout) = inputs.left.add inputs.right := by
  unfold MultiplicationGate.armRate result
  rw [quotaFactors_index]
  exact FixedMeasurementArithmetic.bernoulli_true _

private theorem quota_auxiliary_rate (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    MultiplicationGate.armRate (quotaFactors layout inputs background) (auxiliary layout side) =
      inputs.slackRate side := by
  unfold MultiplicationGate.armRate auxiliary
  rw [quotaFactors_index]
  cases side <;> exact FixedMeasurementArithmetic.bernoulli_true _

private theorem quota_ratio_rate (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    ratioRate layout (quotaFactors layout inputs background) side =
      inputs.ratioFactor.probVal (singletonEvent (!side)) := by
  unfold ratioRate ratio
  rw [quotaFactors_index]
  rfl

theorem quota_routing (inputs : QuotaOperands) (background : Fin count → FiniteProbRecord Bool) :
    RoutingConditions layout (quotaFactors layout inputs background) where
  operandSmall := fun side => by
    rw [quota_operand_rate]
    exact inputs.operand_small side
  resultSmall := by
    rw [quota_result_rate]
    exact inputs.sumSmall
  ratioBound := fun side => by
    rw [quota_ratio_rate]
    exact inputs.ratio_bound side
  auxiliarySmall := fun side => by
    rw [quota_auxiliary_rate]
    exact inputs.slack_bound side
  triplePass := fun side => by
    rw [quota_result_rate, quota_ratio_rate, quota_auxiliary_rate]
    exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (inputs.sum_ratio side)) (inputs.slack_product side)
  pairPass := fun side => by
    rw [quota_operand_rate, quota_auxiliary_rate]
    exact inputs.slack_product side

/-- Route an addition gate whose six factors have already been
placed in a larger bank. The factors at all other arms are free. -/
theorem quota_routing_of_factors (inputs : QuotaOperands) (bank : Fin count → FiniteProbRecord Bool)
    (placed : ∀ slot, bank (layout.index slot) = quotaFactors layout inputs bank (layout.index slot)) :
    RoutingConditions layout bank := by
  let canonical := quotaFactors layout inputs bank
  have known := quota_routing layout inputs bank
  have rates (slot : Fin 6) :
      MultiplicationGate.armRate bank (layout.index slot) =
        MultiplicationGate.armRate canonical (layout.index slot) := by
    exact congrArg (fun factor => factor.probVal (singletonEvent true)) (placed slot)
  have operandRate (side : Bool) :
      MultiplicationGate.armRate bank (operand layout side) =
        MultiplicationGate.armRate canonical (operand layout side) :=
    rates (operandSlot side)
  have auxiliaryRate (side : Bool) :
      MultiplicationGate.armRate bank (auxiliary layout side) =
        MultiplicationGate.armRate canonical (auxiliary layout side) :=
    rates (auxiliarySlot side)
  have resultRate :
      MultiplicationGate.armRate bank (result layout) = MultiplicationGate.armRate canonical (result layout) :=
    rates 2
  have ratioRate_eq (side : Bool) : ratioRate layout bank side = ratioRate layout canonical side :=
    congrArg (fun factor => factor.probVal (singletonEvent (!side))) (placed 3)
  exact ⟨fun side => operandRate side ▸ known.operandSmall side,
    resultRate ▸ known.resultSmall, fun side => ratioRate_eq side ▸ known.ratioBound side,
    fun side => auxiliaryRate side ▸ known.auxiliarySmall side,
    fun side => by
      rw [auxiliaryRate, resultRate, ratioRate_eq]
      exact known.triplePass side,
    fun side => by
      rw [auxiliaryRate, operandRate]
      exact known.pairPass side⟩

private theorem box_room (a : InputRate) : fixedPass.val.LE (a.val.mul EqualQuotas.quarter) := by
  have lower := a.lower
  change 1 * a.val.den ≤ a.val.num * 16 at lower
  change 1 * (a.val.den * 4) ≤ (a.val.num * 1) * 4096
  omega

/-- The entire pair of input boxes fits the four fixed report rows. -/
def QuotaOperands.ofBox (a b : InputRate) : QuotaOperands where
  left := a.val
  right := b.val
  leftSmall := QProb.le_trans a.upper (by decide)
  rightSmall := QProb.le_trans b.upper (by decide)
  sumSmall := QProb.le_trans (QProb.add_le_add a.upper b.upper) (by decide)
  leftRoom := box_room a
  rightRoom := box_room b
  leftCompare := QProb.le_trans a.upper (QProb.le_trans (by decide) (QProb.scale_le_scale 3 b.lower))
  rightCompare := QProb.le_trans b.upper (QProb.le_trans (by decide) (QProb.scale_le_scale 3 a.lower))

private def sideInput (a b : InputRate) (side : Bool) : InputRate := if side then b else a

def boxFactors (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    Fin count → FiniteProbRecord Bool :=
  quotaFactors layout (QuotaOperands.ofBox a b) background

theorem boxFactors_outside (a b : InputRate) (background : Fin count → FiniteProbRecord Bool)
    {arm : Fin count} (untested : layout.lookup arm = none) :
    boxFactors layout a b background arm = background arm :=
  quotaFactors_outside layout (QuotaOperands.ofBox a b) background untested

theorem box_operand_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (side : Bool) :
    MultiplicationGate.armRate (boxFactors layout a b background) (operand layout side) = (sideInput a b side).val := by
  cases side <;> exact quota_operand_rate layout (QuotaOperands.ofBox a b) background _

theorem box_result_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (boxFactors layout a b background) (result layout) = a.val.add b.val :=
  quota_result_rate layout (QuotaOperands.ofBox a b) background

theorem box_routing (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    RoutingConditions layout (boxFactors layout a b background) :=
  quota_routing layout (QuotaOperands.ofBox a b) background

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
