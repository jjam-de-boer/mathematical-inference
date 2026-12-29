import Thesis.CausalTransport.ResponseParityPairedMenu
import Thesis.CausalTransport.ResponseParityMultiplication

namespace Thesis.Causality.ResponseParityMeasurement.RateScaling

open Probability FiniteProbRecord QualitativeTies

/-!
# Copy or rescale a native response rate

Two tested pairs share an auxiliary arm. For prescribed positive
all-pass masses `p` and `q`, the shared rate `w` must satisfy
`w*x = p` and `w*y = q`. Hence every native fit satisfies
`p*y = q*x`. With equal advertised masses this forces a rate copy.

The realization division uses only rational arithmetic. The supplied
input rates and the computed auxiliary rate must lie in the proved
equal-quota range of the two-arm rows.
-/

abbrev Layout (count : Nat) := TestedArms 3 count

structure Calibration where
  left : BoundedRate
  right : BoundedRate
  leftPositive : 0 < left.val.num
  rightPositive : 0 < right.val.num

def Calibration.copy (pass : BoundedRate) (positive : 0 < pass.val.num) : Calibration :=
  ⟨pass, pass, positive, positive⟩

variable {count : Nat} (layout : Layout count)

def left : Fin count := layout.index 0
def right : Fin count := layout.index 1
def auxiliary : Fin count := layout.index 2

private def rowSlot (menu slot : Fin 2) : Fin 3 :=
  if slot.val = 0 then menu.castSucc else 2

private def arms (menu : Fin 2) : TestedArms 2 count where
  index := fun slot => layout.index (rowSlot menu slot)
  injective := by
    have distinct : ∀ i j k, rowSlot i j = rowSlot i k → j = k := by decide
    intro i j equal
    exact distinct menu i j (layout.injective equal)

def menu (calibration : Calibration) : PairedMenu count 2 where
  defaultMenu := 0
  arms := arms layout
  demand := fun _ _ => true
  pass := fun row => if row.val = 0 then calibration.left else calibration.right

private theorem product_cross {p q w x y : QProb}
    (first : (x.mul w).Equiv p) (second : (y.mul w).Equiv q) :
    (p.mul y).Equiv (q.mul x) := by
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm first) (QProb.equiv_refl y)) ?_
  refine QProb.equiv_trans ?_ (QProb.mul_congr second (QProb.equiv_refl x))
  simp only [QProb.Equiv, QProb.mul]
  ac_rfl

/-- The scaling relation follows from the two local rows, including
when those rows are embedded in a larger shared menu. -/
theorem cross_of_products (calibration : Calibration) (factors : Fin count → FiniteProbRecord Bool)
    (products : (menu layout calibration).law.ProductEquations factors) :
    let rates := MultiplicationGate.armRate factors
    (calibration.left.val.mul (rates (right layout))).Equiv (calibration.right.val.mul (rates (left layout))) := by
  have equations := (menu layout calibration).equations_of_products factors products
  exact product_cross (equations 0) (equations 1)

/-- All native hidden DAGs of the declared projection that fit the
compiled observations satisfy the same prescribed scaling equation. -/
theorem fitted_cross (calibration : Calibration)
    {projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 2) count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 2) count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph (0 : Fin 2) count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference 0 (menu layout calibration).law).probVal event)) :
    let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities 0 native projected)
    (calibration.left.val.mul (rates (right layout))).Equiv (calibration.right.val.mul (rates (left layout))) := by
  have products := (menu layout calibration).fitted_equations native projected fit
  exact product_cross (products 0) (products 1)

/-- Equal positive pass masses copy the native rates across distinct
arms even when the candidate model uses a different hidden topology. -/
theorem fitted_copy (pass : BoundedRate) (positive : 0 < pass.val.num)
    {projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 2) count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 2) count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph (0 : Fin 2) count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference 0 (menu layout (Calibration.copy pass positive)).law).probVal event)) :
    let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities 0 native projected)
    (rates (right layout)).Equiv (rates (left layout)) :=
  FixedMeasurementArithmetic.mul_cancel_positive positive
    (fitted_cross layout (Calibration.copy pass positive) native projected fit)

/-- Positive target rates in the two-arm quota range. -/
structure Rate where
  val : QProb
  positive : 0 < val.num
  small : val.LE (EqualQuotas.passLimit false)

/-- The auxiliary rate computed from the left operand and all-pass mass. -/
def slackRate (calibration : Calibration) (x : Rate) : QProb :=
  calibration.left.val.div x.val x.positive

/-- The quota bound lets a larger factor bank install this auxiliary
rate as a Bernoulli factor. -/
theorem slack_small (calibration : Calibration) (x : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false))) :
    (slackRate calibration x).LE (EqualQuotas.passLimit false) := by
  change (calibration.left.val.num * x.val.den) * 2 ≤ 1 * (calibration.left.val.den * x.val.num)
  change calibration.left.val.num * (x.val.den * 2) ≤ (x.val.num * 1) * calibration.left.val.den at room
  simpa only [Nat.mul_assoc, Nat.one_mul, Nat.mul_one, Nat.mul_comm calibration.left.val.den x.val.num] using room

private def rateFactor (value : QProb) (small : value.LE (EqualQuotas.passLimit false)) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨value, QProb.le_trans small (by decide)⟩

private def slotFactor (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false))) (slot : Fin 3) :
    FiniteProbRecord Bool :=
  if slot.val = 0 then rateFactor x.val x.small
  else if slot.val = 1 then rateFactor y.val y.small
  else rateFactor (slackRate calibration x) (slack_small calibration x room)

/-- Install the three rate factors and retain any supplied background
factors on arms outside the layout. -/
def factors (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false)))
    (background : Fin count → FiniteProbRecord Bool) (arm : Fin count) : FiniteProbRecord Bool :=
  match layout.lookup arm with
  | none => background arm
  | some slot => slotFactor calibration x y room slot

theorem factors_outside (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false)))
    (background : Fin count → FiniteProbRecord Bool) {arm : Fin count}
    (outside : layout.lookup arm = none) :
    factors layout calibration x y room background arm = background arm := by
  simp only [factors, outside]

private theorem arm_factor (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false)))
    (background : Fin count → FiniteProbRecord Bool) (slot : Fin 3) :
    factors layout calibration x y room background (layout.index slot) = slotFactor calibration x y room slot := by
  simp only [factors, layout.lookup_index]

theorem selected_rates (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false)))
    (background : Fin count → FiniteProbRecord Bool) :
    let values := MultiplicationGate.armRate (factors layout calibration x y room background)
    values (left layout) = x.val ∧ values (right layout) = y.val ∧
      values (auxiliary layout) = slackRate calibration x := by
  constructor
  · unfold MultiplicationGate.armRate left
    rw [arm_factor]
    exact FixedMeasurementArithmetic.bernoulli_true _
  · constructor
    · unfold MultiplicationGate.armRate right
      rw [arm_factor]
      exact FixedMeasurementArithmetic.bernoulli_true _
    · unfold MultiplicationGate.armRate auxiliary
      rw [arm_factor]
      exact FixedMeasurementArithmetic.bernoulli_true _

/-- The selected rate equalities suffice to route both rows in any
shared factor bank. Other primitives can supply some of these factors. -/
theorem routable_of_rates (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false)))
    (scale : (calibration.left.val.mul y.val).Equiv (calibration.right.val.mul x.val))
    (bank : Fin count → FiniteProbRecord Bool)
    (xRate : MultiplicationGate.armRate bank (left layout) = x.val)
    (yRate : MultiplicationGate.armRate bank (right layout) = y.val)
    (wRate : MultiplicationGate.armRate bank (auxiliary layout) = slackRate calibration x) :
    (menu layout calibration).Equations bank ∧
      ∀ row slot, ((menu layout calibration).rate bank row slot).LE (EqualQuotas.passLimit false) := by
  let values := MultiplicationGate.armRate bank
  change values (left layout) = _ at xRate
  change values (right layout) = _ at yRate
  change values (auxiliary layout) = _ at wRate
  have first : (x.val.mul (slackRate calibration x)).Equiv calibration.left.val :=
    QProb.mul_div_cancel calibration.left.val x.val x.positive
  have divide : (slackRate calibration x).Equiv (calibration.right.val.div y.val y.positive) :=
    QProb.div_equiv_of_cross x.positive y.positive scale
  have second : (y.val.mul (slackRate calibration x)).Equiv calibration.right.val :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl y.val) divide)
      (QProb.mul_div_cancel calibration.right.val y.val y.positive)
  constructor
  · intro row
    have rows : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases rows row with rfl | rfl
    · change ((values (left layout)).mul (values (auxiliary layout))).Equiv calibration.left.val
      rw [xRate, wRate]
      exact first
    · change ((values (right layout)).mul (values (auxiliary layout))).Equiv calibration.right.val
      rw [yRate, wRate]
      exact second
  · intro row slot
    have rows : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases rows slot with rfl | rfl
    · rcases rows row with rfl | rfl
      · change (values (left layout)).LE _
        rw [xRate]
        exact x.small
      · change (values (right layout)).LE _
        rw [yRate]
        exact y.small
    · change (values (auxiliary layout)).LE _
      rw [wRate]
      exact slack_small calibration x room

/-- The two rows depend only on the two endpoint factors and the
private auxiliary factor. The rest of the panel can be supplied by
a different menu. -/
theorem routing_of_agree (calibration : Calibration) (source target : Fin count → FiniteProbRecord Bool)
    (agree : ∀ i, source (layout.index i) = target (layout.index i))
    (equations : (menu layout calibration).Equations source)
    (small : ∀ row slot, ((menu layout calibration).rate source row slot).LE (EqualQuotas.passLimit false)) :
    (menu layout calibration).Equations target ∧
      ∀ row slot, ((menu layout calibration).rate target row slot).LE (EqualQuotas.passLimit false) := by
  let tests := menu layout calibration
  have rates (row : Fin 2) (slot : Fin 2) :
      tests.rate source row slot = tests.rate target row slot :=
    congrArg (fun factor => factor.probVal (singletonEvent true)) (agree (rowSlot row slot))
  refine ⟨?_, ?_⟩
  · intro row
    change ((tests.rate target row 0).mul (tests.rate target row 1)).Equiv (tests.pass row).val
    rw [← rates row 0, ← rates row 1]
    exact equations row
  · intro row slot
    rw [← rates row slot]
    exact small row slot

/-- Fit both rows using the same auxiliary rate whenever the desired
rates satisfy the scaling equation and the quota condition. -/
def allocation (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false)))
    (scale : (calibration.left.val.mul y.val).Equiv (calibration.right.val.mul x.val))
    (background : Fin count → FiniteProbRecord Bool) :
    MenuAllocation (menu layout calibration).law :=
  let bank := factors layout calibration x y room background
  let assigned := selected_rates layout calibration x y room background
  let routed := routable_of_rates layout calibration x y room scale bank assigned.1 assigned.2.1 assigned.2.2
  (menu layout calibration).allocation bank routed.1 routed.2

/-- The selected native rate pair is attained at the calibrated
observed law on the declared projection. -/
def NativePair (calibration : Calibration) (x y : QProb) : Prop :=
  ∃ (projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 2) count))
    (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 2) count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph (0 : Fin 2) count).bidirected i j),
    (∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference 0 (menu layout calibration).law).probVal event)) ∧
      let rates := MultiplicationGate.armRate (MenuNative.nativeResponseParities 0 native projected)
      (rates (left layout)).Equiv x ∧ (rates (right layout)).Equiv y

/-- Within the stated quota range the attainable native rate pairs
at the fixed observed law are exactly the pairs on the scaling line. -/
theorem fit_iff (calibration : Calibration) (x y : Rate)
    (room : calibration.left.val.LE (x.val.mul (EqualQuotas.passLimit false))) :
    NativePair layout calibration x.val y.val ↔
      (calibration.left.val.mul y.val).Equiv (calibration.right.val.mul x.val) := by
  constructor
  · rintro ⟨projection, native, projected, fit, xRate, yRate⟩
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm yRate)) ?_
    exact QProb.equiv_trans (fitted_cross layout calibration native projected fit)
      (QProb.mul_congr (QProb.equiv_refl _) xRate)
  · intro scale
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let witness := allocation layout calibration x y room scale background
    refine ⟨_, MenuNative.model 0 witness, fun _ _ => rfl, MenuNative.model_fits 0 witness, ?_⟩
    have assigned (i : Fin count) (p : QProb) (rate_eq : MultiplicationGate.armRate witness.factors i = p) :
        (MultiplicationGate.armRate
          (MenuNative.nativeResponseParities 0 (MenuNative.model 0 witness) (fun _ _ => rfl)) i).Equiv p := by
      rw [← rate_eq]
      exact MenuNative.model_nativeResponseParities 0 witness i (singletonEvent true)
    have bank_eq : witness.factors = factors layout calibration x y room background := rfl
    have ⟨xRate, yRate, _⟩ := selected_rates layout calibration x y room background
    rw [← bank_eq] at xRate yRate
    exact ⟨assigned _ _ xRate, assigned _ _ yRate⟩

/-- The equal-mass specialization realizes exactly the equal rate
pairs in the stated quota range. -/
theorem copy_fit_iff (pass : BoundedRate) (positive : 0 < pass.val.num) (x y : Rate)
    (room : pass.val.LE (x.val.mul (EqualQuotas.passLimit false))) :
    NativePair layout (Calibration.copy pass positive) x.val y.val ↔ y.val.Equiv x.val := by
  refine (fit_iff layout (Calibration.copy pass positive) x y room).trans ?_
  exact ⟨FixedMeasurementArithmetic.mul_cancel_positive positive,
    fun equal => QProb.mul_congr (QProb.equiv_refl pass.val) equal⟩

end Thesis.Causality.ResponseParityMeasurement.RateScaling
