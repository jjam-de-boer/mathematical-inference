import Thesis.CausalTransport.ResponseParityArithmeticMenu
import Thesis.CausalTransport.ResponseParityAdditionWitness
import Thesis.Probability.RationalNorm

namespace Thesis.Causality.ResponseParityMeasurement.AffineGate

open Probability FiniteProbRecord QualitativeTies

/-!
# Convert the full multiplication output interval back to an input interval

The fixed map is `x ↦ (16/3)*x + 1/24`. It maps
`[1/256, 1/64]` onto `[1/16, 1/8]`. The scaling row supplies the
first summand. A one-arm calibration fixes the offset. The addition
rows then use those two arms in the same native panel.
-/

abbrev Layout (count : Nat) := TestedArms 8 count

def sourceLower : QProb := ⟨1, 256, by decide⟩
def sourceUpper : QProb := ⟨1, 64, by decide⟩
def slope : QProb := ⟨16, 3, by decide⟩
def offset : BoundedRate := ⟨⟨1, 24, by decide⟩, by decide⟩

private def calibration : RateScaling.Calibration :=
  ⟨⟨⟨3, 16384, by decide⟩, by decide⟩, ⟨⟨1, 1024, by decide⟩, by decide⟩, by decide, by decide⟩

structure SourceRate where
  val : QProb
  lower : sourceLower.LE val
  upper : val.LE sourceUpper

def evaluate (value : QProb) : QProb := (slope.mul value).add offset.val

private def scaled (x : SourceRate) : QProb := slope.mul x.val

private def scaledLower : QProb := ⟨1, 48, by decide⟩
private def scaledUpper : QProb := ⟨1, 12, by decide⟩

private theorem scaled_lower (x : SourceRate) : scaledLower.LE (scaled x) :=
  QProb.le_trans (by decide) (QProb.mul_le_mul (QProb.le_refl slope) x.lower)

private theorem scaled_upper (x : SourceRate) : (scaled x).LE scaledUpper :=
  QProb.le_trans (QProb.mul_le_mul (QProb.le_refl slope) x.upper) (by decide)

theorem target_range (x : SourceRate) :
    MultiplicationGate.lowerBound.LE (evaluate x.val) ∧ (evaluate x.val).LE MultiplicationGate.upperBound :=
  ⟨QProb.le_trans (by decide) (QProb.add_le_add (scaled_lower x) (QProb.le_refl offset.val)),
    QProb.le_trans (QProb.add_le_add (scaled_upper x) (QProb.le_refl offset.val)) (by decide)⟩

/-- Every rational gate input has an explicit inverse image in the
full multiplication output interval. -/
def preimage (value : MultiplicationGate.InputRate) : SourceRate where
  val := ⟨24 * value.val.num - value.val.den, 128 * value.val.den,
    Nat.mul_pos (by decide) value.val.den_pos⟩
  lower := by
    have low := value.lower
    change 1 * value.val.den ≤ value.val.num * 16 at low
    change 1 * (128 * value.val.den) ≤ (24 * value.val.num - value.val.den) * 256
    omega
  upper := by
    have high := value.upper
    change value.val.num * 8 ≤ 1 * value.val.den at high
    change (24 * value.val.num - value.val.den) * 64 ≤ 1 * (128 * value.val.den)
    omega

theorem evaluate_preimage (value : MultiplicationGate.InputRate) :
    (evaluate (preimage value).val).Equiv value.val := by
  have low := value.lower
  change 1 * value.val.den ≤ value.val.num * 16 at low
  change ((16 * (24 * value.val.num - value.val.den)) * 24 + 1 * (3 * (128 * value.val.den))) *
      value.val.den = value.val.num * ((3 * (128 * value.val.den)) * 24)
  have numerator : 16 * (24 * value.val.num - value.val.den) * 24 + 1 * (3 * (128 * value.val.den)) =
      9216 * value.val.num := by omega
  have denominator : 3 * (128 * value.val.den) * 24 = 9216 * value.val.den := by omega
  rw [numerator, denominator]
  ac_rfl

private theorem source_positive (x : SourceRate) : 0 < x.val.num := by
  have lower := x.lower
  change 1 * x.val.den ≤ x.val.num * 256 at lower
  exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one x.val.den_pos) lower)

private def scalingInput (x : SourceRate) : RateScaling.Rate :=
  ⟨x.val, source_positive x, QProb.le_trans x.upper (by decide)⟩

private def scalingResult (x : SourceRate) : RateScaling.Rate :=
  ⟨scaled x, Nat.mul_pos (by decide) (source_positive x), QProb.le_trans (scaled_upper x) (by decide)⟩

private theorem scaling_room (x : SourceRate) :
    calibration.left.val.LE ((scalingInput x).val.mul (EqualQuotas.passLimit false)) :=
  QProb.le_trans (by decide) (QProb.mul_le_mul x.lower (QProb.le_refl _))

private theorem calibrated (value : QProb) :
    (calibration.left.val.mul (slope.mul value)).Equiv (calibration.right.val.mul value) :=
  QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.mul_congr (by decide) (QProb.equiv_refl value))

private def operands (x : SourceRate) : AdditionGate.QuotaOperands where
  left := scaled x
  right := offset.val
  leftSmall := QProb.le_trans (scaled_upper x) (by decide)
  rightSmall := by decide
  sumSmall := QProb.le_trans (target_range x).2 (by decide)
  leftRoom := QProb.le_trans (by decide) (QProb.mul_le_mul (scaled_lower x) (QProb.le_refl _))
  rightRoom := by decide
  leftCompare := QProb.le_trans (scaled_upper x) (by decide)
  rightCompare := QProb.le_trans (by decide) (QProb.scale_le_scale 3 (scaled_lower x))

variable {count : Nat} (layout : Layout count)

def source : Fin count := layout.index 6
def target : Fin count := layout.index 2

private def addLayout : AdditionGate.Layout count where
  index := fun i => layout.index (i.castAdd 2)
  injective := fun equal => Fin.ext (congrArg (fun i : Fin 8 => i.val) (layout.injective equal))

private def scaleSlot (i : Fin 3) : Fin 8 := if i.val = 0 then 6 else if i.val = 1 then 0 else 7

private def scaleLayout : RateScaling.Layout count where
  index := fun i => layout.index (scaleSlot i)
  injective := by
    have separate : ∀ i j : Fin 3, scaleSlot i = scaleSlot j → i = j := by decide
    intro i j equal
    exact separate i j (layout.injective equal)

private def gates (i : Fin 3) : ArithmeticGate count :=
  if i.val = 0 then .scale (scaleLayout layout) calibration
  else if i.val = 1 then .constant (AdditionGate.operand (addLayout layout) true) offset
  else .add (addLayout layout)

/-- The affine observation is independent of the source rate. -/
def program := ArithmeticMenu.compile (gates layout) 0

/-- All native fits on the compiled projection satisfy the same affine
constraint, without a source-interval assumption on this direction. -/
theorem fitted_affine
    {projection : FiniteLatentProjection (MenuNative.signature (program layout).defaultMenu count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature (program layout).defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph (program layout).defaultMenu count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference (program layout).defaultMenu (program layout).law).probVal event)) :
    let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities (program layout).defaultMenu native projected)
    (rates (target layout)).Equiv (evaluate (rates (source layout))) := by
  let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities (program layout).defaultMenu native projected)
  have all := (program layout).fitted_constraints native projected fit
  have cross : (calibration.left.val.mul (rates (layout.index 0))).Equiv
      (calibration.right.val.mul (rates (source layout))) := all 0
  have pinned : (rates (layout.index 1)).Equiv offset.val := all 1
  have added : (rates (target layout)).Equiv ((rates (layout.index 0)).add (rates (layout.index 1))) := all 2
  have rescaled := FixedMeasurementArithmetic.mul_cancel_positive calibration.leftPositive
    (QProb.equiv_trans cross (QProb.equiv_symm (calibrated (rates (source layout)))))
  exact QProb.equiv_trans added (QProb.add_congr rescaled pinned)

private theorem outside_addition {slot : Fin 8} (outside : 6 ≤ slot.val) :
    (addLayout layout).lookup (layout.index slot) = none := by
  cases found : (addLayout layout).lookup (layout.index slot) with
  | none => rfl
  | some i =>
    have equal := layout.injective ((addLayout layout).lookup_sound found)
    have values := congrArg (fun j : Fin 8 => j.val) equal
    change i.val = slot.val at values
    have bound := i.isLt
    omega

private def scaleBank (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) :=
  RateScaling.factors (scaleLayout layout) calibration (scalingInput x) (scalingResult x) (scaling_room x) background

/-- Install the affine witness. Arms outside the layout use the
supplied background, and the scaled rate is shared with addition. -/
def factors (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) : Fin count → FiniteProbRecord Bool :=
  AdditionGate.quotaFactors (addLayout layout) (operands x) (scaleBank layout x background)

theorem source_rate (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (factors layout x background) (source layout) = x.val := by
  unfold MultiplicationGate.armRate factors source
  rw [AdditionGate.quotaFactors_outside _ _ _ (outside_addition layout (slot := 6) (by decide))]
  exact (RateScaling.selected_rates (scaleLayout layout) calibration (scalingInput x) (scalingResult x)
    (scaling_room x) background).1

theorem target_rate (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (factors layout x background) (target layout) = evaluate x.val :=
  AdditionGate.quota_result_rate (addLayout layout) (operands x) (scaleBank layout x background)

private theorem scaled_term_rate (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (factors layout x background) (layout.index 0) = scaled x :=
  AdditionGate.quota_operand_rate (addLayout layout) (operands x) (scaleBank layout x background) false

private theorem offset_rate (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (factors layout x background) (layout.index 1) = offset.val :=
  AdditionGate.quota_operand_rate (addLayout layout) (operands x) (scaleBank layout x background) true

private theorem slack_rate (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (factors layout x background) (layout.index 7) =
      RateScaling.slackRate calibration (scalingInput x) := by
  unfold MultiplicationGate.armRate factors
  rw [AdditionGate.quotaFactors_outside _ _ _ (outside_addition layout (slot := 7) (by decide))]
  exact (RateScaling.selected_rates (scaleLayout layout) calibration (scalingInput x) (scalingResult x)
    (scaling_room x) background).2.2

private theorem routed (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) (block : Fin 3) :
    ((program layout).gates block).Routable (factors layout x background) := by
  have blocks : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases blocks block with rfl | rfl | rfl
  · exact RateScaling.routable_of_rates (scaleLayout layout) calibration (scalingInput x) (scalingResult x)
      (scaling_room x) (calibrated x.val) (factors layout x background)
      (source_rate layout x background) (scaled_term_rate layout x background) (slack_rate layout x background)
  · change (MultiplicationGate.armRate (factors layout x background) (layout.index 1)).Equiv offset.val
    rw [offset_rate]
    exact QProb.equiv_refl _
  · exact AdditionGate.quota_routing (addLayout layout) (operands x) (scaleBank layout x background)

def allocation (x : SourceRate) (background : Fin count → FiniteProbRecord Bool) : MenuAllocation (program layout).law :=
  (program layout).allocation (factors layout x background) (routed layout x background)

theorem allocation_fits (x : SourceRate) (background : Fin count → FiniteProbRecord Bool)
    (event : Event (MenuNative.signature (program layout).defaultMenu count).Assignment) :
    ((MenuNative.model (program layout).defaultMenu (allocation layout x background)).observationalValue event).Equiv
      ((MenuNative.reference (program layout).defaultMenu (program layout).law).probVal event) :=
  (program layout).allocation_fits (factors layout x background) (routed layout x background) event

/-- The selected native rate pair is attained at the one compiled
observation, with the given source value. -/
def NativePair (x y : QProb) : Prop :=
  ∃ (projection : FiniteLatentProjection (MenuNative.signature (program layout).defaultMenu count))
    (native : FiniteHiddenDAGSCM (MenuNative.signature (program layout).defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph (program layout).defaultMenu count).bidirected i j),
    (∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference (program layout).defaultMenu (program layout).law).probVal event)) ∧
      let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities (program layout).defaultMenu native projected)
      (rates (source layout)).Equiv x ∧ (rates (target layout)).Equiv y

/-- At every rational source in the declared interval, the attainable
target rates are exactly the affine value. -/
theorem fit_iff (x : SourceRate) (y : QProb) :
    NativePair layout x.val y ↔ y.Equiv (evaluate x.val) := by
  constructor
  · rintro ⟨projection, native, projected, fit, inputRate, outputRate⟩
    refine QProb.equiv_trans (QProb.equiv_symm outputRate) (QProb.equiv_trans (fitted_affine layout native projected fit) ?_)
    exact QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) inputRate) (QProb.equiv_refl _)
  · intro equal
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let witness := allocation layout x background
    refine ⟨_, MenuNative.model (program layout).defaultMenu witness, fun _ _ => rfl,
      allocation_fits layout x background, ?_⟩
    have assigned (i : Fin count) (p : QProb) (rate_eq : MultiplicationGate.armRate witness.factors i = p) :
        (MultiplicationGate.armRate
          (MenuNative.nativeResponseParities (program layout).defaultMenu
            (MenuNative.model (program layout).defaultMenu witness) (fun _ _ => rfl)) i).Equiv p := by
      rw [← rate_eq]
      exact MenuNative.model_nativeResponseParities _ witness i (singletonEvent true)
    exact ⟨assigned _ _ (source_rate layout x background),
      QProb.equiv_trans (assigned _ _ (target_rate layout x background)) (QProb.equiv_symm equal)⟩

end Thesis.Causality.ResponseParityMeasurement.AffineGate
