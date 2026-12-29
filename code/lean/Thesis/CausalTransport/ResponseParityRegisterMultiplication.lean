import Thesis.CausalTransport.ResponseParityArithmeticMenu
import Thesis.CausalTransport.ResponseParityRegisterProductRates

namespace Thesis.Causality.ResponseParityMeasurement.RegisterMultiplication

open Probability QualitativeTies FiniteProbRecord

/-!
# Native multiplication in the shared register encoding

One fixed menu checks both sides of the product balance. Its first
three arms are the same register values used by encoded addition.
The next eleven arms store intermediate rates. Each primitive has
separate private routing arms, while its signal arms read the
common factor bank. The observation depends only on the layout.

All fits on the declared projection must obey the balance. Conversely
the exact rate assignments and quota bounds route every row, including
when a decoded operand or result is zero.
-/

abbrev Layout (count : Nat) := TestedArms 32 count

variable {count : Nat} (layout : Layout count)

def left : Fin count := layout.index 0
def right : Fin count := layout.index 1
def result : Fin count := layout.index 2

private def place {arity : Nat} (slots : Vector (Fin 32) arity)
    (distinct : ∀ i j, slots.get i = slots.get j → i = j) : TestedArms arity count where
  index := fun i => layout.index (slots.get i)
  injective := fun {i j} eq => distinct i j (layout.injective eq)

-- The multiply row uses the two inputs and writes the unscaled product.
private def productSlots : Vector (Fin 32) 4 := ⟨#[0, 1, 14, 3], rfl⟩

private def productLayout : MultiplicationGate.Layout count :=
  place layout productSlots (by decide)

-- Scale the raw product up, the three registers down, and compare the balances.
private def scaleSlots (j : Fin 5) : Vector (Fin 32) 3 :=
  match j.val with
  | 0 => ⟨#[3, 4, 15], rfl⟩
  | 1 => ⟨#[0, 5, 16], rfl⟩
  | 2 => ⟨#[1, 6, 17], rfl⟩
  | 3 => ⟨#[2, 7, 18], rfl⟩
  | _ => ⟨#[12, 13, 19], rfl⟩

private def scaleLayout (j : Fin 5) : RateScaling.Layout count :=
  place layout (scaleSlots j)
    ((by decide : ∀ j i k, (scaleSlots j).get i = (scaleSlots j).get k → i = k) j)

-- The addition rows compute the left balance, the two right partial
-- sums, and their sum. Each has a ratio arm and two auxiliary arms.
private def addSlots (j : Fin 4) : Vector (Fin 32) 6 :=
  match j.val with
  | 0 => ⟨#[4, 8, 12, 20, 21, 22], rfl⟩
  | 1 => ⟨#[5, 6, 10, 23, 24, 25], rfl⟩
  | 2 => ⟨#[7, 9, 11, 26, 27, 28], rfl⟩
  | _ => ⟨#[10, 11, 13, 29, 30, 31], rfl⟩

private def addLayout (j : Fin 4) : AdditionGate.Layout count :=
  place layout (addSlots j)
    ((by decide : ∀ j i k, (addSlots j).get i = (addSlots j).get k → i = k) j)

private def offsetGate (j : Fin 2) : ArithmeticGate count :=
  if j.val = 0 then .constant (layout.index 8) (ProductRates.leftOffset.bounded (by decide))
  else .constant (layout.index 9) (ProductRates.rightOffset.bounded (by decide))

/-- The gate descriptions are independent of the rates being
realized. A larger arithmetic menu may reuse the boundary arms. -/
def gates (block : Fin 12) : ArithmeticGate count :=
  Fin.addCases (fun _ : Fin 1 => .multiply (productLayout layout) MultiplicationGate.fixedPass (by decide))
    (fun other =>
      Fin.addCases (fun j : Fin 5 => .scale (scaleLayout layout j) (ProductRates.calibration j))
        (fun rest => Fin.addCases (fun j : Fin 4 => .add (addLayout layout j)) (offsetGate layout) rest) other) block

/-- Every arithmetic row reads only arms in the containing layout. -/
theorem gates_within (scope : Fin count → Prop) (included : ∀ i, scope (layout.index i)) (j : Fin 12) :
    (gates layout j).Within scope := by
  refine Fin.addCases (m := 1) (n := 11) ?_ ?_ j
  · intro j
    simpa only [gates, Fin.addCases_left, ArithmeticGate.Within] using fun i => included (productSlots.get i)
  · intro other
    refine Fin.addCases (m := 5) (n := 6) ?_ ?_ other
    · intro j
      simpa only [gates, Fin.addCases_right, Fin.addCases_left, ArithmeticGate.Within] using
        fun i => included ((scaleSlots j).get i)
    · intro rest
      refine Fin.addCases (m := 4) (n := 2) ?_ ?_ rest
      · intro j
        simpa only [gates, Fin.addCases_right, Fin.addCases_left, ArithmeticGate.Within] using
          fun i => included ((addSlots j).get i)
      · intro j
        have each : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
        rcases each j with rfl | rfl
        · exact included 8
        · exact included 9

def program := ArithmeticMenu.compile (gates layout) 0

private theorem scale_relation {calibration : RateScaling.Calibration} {x y : QProb}
    (cross : (calibration.left.val.mul y).Equiv (calibration.right.val.mul x))
    (advertised : (calibration.left.val.mul (QProb.scale 4 x)).Equiv (calibration.right.val.mul x)) :
    y.Equiv (QProb.scale 4 x) :=
  FixedMeasurementArithmetic.mul_cancel_positive calibration.leftPositive
    (QProb.equiv_trans cross (QProb.equiv_symm advertised))

private theorem quarter_relation {u v : QProb}
    (cross : (ProductRates.down.left.val.mul v).Equiv (ProductRates.down.right.val.mul u)) :
    v.Equiv (RegisterRate.quarter.mul u) :=
  FixedMeasurementArithmetic.mul_cancel_positive ProductRates.down.leftPositive
    (QProb.equiv_trans cross (QProb.equiv_symm (ProductRates.down_cross u)))

/-- The placed primitive constraints imply the product balance on
the three boundary rates in every model. -/
theorem balance_of_constraints (bank : Fin count → FiniteProbRecord Bool)
    (constraints : ∀ j, (gates layout j).Constraint bank) :
    let rate := MultiplicationGate.armRate bank
    (RegisterRate.productLeft (rate (left layout)) (rate (right layout))).Equiv
      (RegisterRate.productRight (rate (left layout)) (rate (right layout)) (rate (result layout))) := by
  let rate (i : Fin 32) := MultiplicationGate.armRate bank (layout.index i)
  have raw : (rate 3).Equiv ((rate 0).mul (rate 1)) := constraints 0
  have up : (ProductRates.up.left.val.mul (rate 4)).Equiv
      (ProductRates.up.right.val.mul (rate 3)) := constraints 1
  have leftDown : (ProductRates.down.left.val.mul (rate 5)).Equiv
      (ProductRates.down.right.val.mul (rate 0)) := constraints 2
  have rightDown : (ProductRates.down.left.val.mul (rate 6)).Equiv
      (ProductRates.down.right.val.mul (rate 1)) := constraints 3
  have resultDown : (ProductRates.down.left.val.mul (rate 7)).Equiv
      (ProductRates.down.right.val.mul (rate 2)) := constraints 4
  have copied : (ProductRates.equal.left.val.mul (rate 13)).Equiv
      (ProductRates.equal.left.val.mul (rate 12)) := constraints 5
  have leftSum : (rate 12).Equiv ((rate 4).add (rate 8)) := constraints 6
  have inputSum : (rate 10).Equiv ((rate 5).add (rate 6)) := constraints 7
  have outputSum : (rate 11).Equiv ((rate 7).add (rate 9)) := constraints 8
  have rightSum : (rate 13).Equiv ((rate 10).add (rate 11)) := constraints 9
  have leftOffset : (rate 8).Equiv RegisterRate.productOffset := constraints 10
  have rightOffset : (rate 9).Equiv RegisterRate.balanceOffset := constraints 11
  have leftBalance : (rate 12).Equiv (RegisterRate.productLeft (rate 0) (rate 1)) :=
    QProb.equiv_trans leftSum
      (QProb.add_congr (QProb.equiv_trans (scale_relation up (ProductRates.up_cross _)) (QProb.scale_congr 4 raw)) leftOffset)
  have rightBalance : (rate 13).Equiv (RegisterRate.productRight (rate 0) (rate 1) (rate 2)) :=
    QProb.equiv_trans rightSum
      (QProb.add_congr
        (QProb.equiv_trans inputSum (QProb.add_congr (quarter_relation leftDown) (quarter_relation rightDown)))
        (QProb.equiv_trans outputSum (QProb.add_congr (quarter_relation resultDown) rightOffset)))
  exact QProb.equiv_trans (QProb.equiv_symm leftBalance)
    (QProb.equiv_trans
      (QProb.equiv_symm (FixedMeasurementArithmetic.mul_cancel_positive ProductRates.equal.leftPositive copied))
      rightBalance)

private def bandFactor {lo hi : Nat} (rate : ProductRates.Band lo hi) (bounded : hi ≤ 256) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli (rate.bounded bounded)

/-- Entries start with the fourteen signal factors. The remaining
entries are one multiplication auxiliary, five scaling auxiliaries,
and three private factors for each addition. Each shared signal is
assigned once even if several primitive rows read it. -/
private def factorTable (x y z : BoundedRate) : Vector (FiniteProbRecord Bool) 32 :=
  let add := ProductRates.addition x y z
  let slack (j : Fin 5) := FixedMeasurementArithmetic.bernoulli (ProductRates.scaleSlack x y z j)
  ⟨#[bandFactor (ProductRates.encoded x) (by decide),
     bandFactor (ProductRates.encoded y) (by decide),
     bandFactor (ProductRates.encoded z) (by decide),
     bandFactor (ProductRates.raw x y) (by decide),
     bandFactor (ProductRates.scaledProduct x y) (by decide),
     bandFactor (ProductRates.scaledRegister x) (by decide),
     bandFactor (ProductRates.scaledRegister y) (by decide),
     bandFactor (ProductRates.scaledRegister z) (by decide),
     bandFactor ProductRates.leftOffset (by decide),
     bandFactor ProductRates.rightOffset (by decide),
     bandFactor (ProductRates.inputSum x y) (by decide),
     bandFactor (ProductRates.outputSum z) (by decide),
     bandFactor (ProductRates.leftBalance x y) (by decide),
     bandFactor (ProductRates.rightBalance x y z) (by decide),
     FixedMeasurementArithmetic.bernoulli (MultiplicationGate.boxRate (RegisterRate.input x) (RegisterRate.input y) 2),
     slack 0, slack 1, slack 2, slack 3, slack 4,
     (add 0).slotFactor 3, (add 0).slotFactor 4, (add 0).slotFactor 5,
     (add 1).slotFactor 3, (add 1).slotFactor 4, (add 1).slotFactor 5,
     (add 2).slotFactor 3, (add 2).slotFactor 4, (add 2).slotFactor 5,
     (add 3).slotFactor 3, (add 3).slotFactor 4, (add 3).slotFactor 5], rfl⟩

def factors (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool)
    (arm : Fin count) : FiniteProbRecord Bool :=
  match layout.lookup arm with
  | some slot => (factorTable x y z).get slot
  | none => background arm

private theorem factor_at (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) (slot : Fin 32) :
    factors layout x y z background (layout.index slot) = (factorTable x y z).get slot := by
  simp only [factors, layout.lookup_index]

private theorem rate_at (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) (slot : Fin 32) :
    MultiplicationGate.armRate (factors layout x y z background) (layout.index slot) =
      ((factorTable x y z).get slot).probVal (singletonEvent true) :=
  congrArg (fun record => record.probVal (singletonEvent true)) (factor_at layout x y z background slot)

theorem boundary_rates (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) :
    let rate := MultiplicationGate.armRate (factors layout x y z background)
    rate (left layout) = RegisterRate.encode x.val ∧ rate (right layout) = RegisterRate.encode y.val ∧
      rate (result layout) = RegisterRate.encode z.val :=
  ⟨(rate_at layout x y z background 0).trans (FixedMeasurementArithmetic.bernoulli_true _),
    (rate_at layout x y z background 1).trans (FixedMeasurementArithmetic.bernoulli_true _),
    (rate_at layout x y z background 2).trans (FixedMeasurementArithmetic.bernoulli_true _)⟩

private theorem four_slots (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i

private theorem five_slots (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
  (by decide : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) i

private theorem six_slots (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
  (by decide : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) i

private theorem routed_product (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.RoutingConditions (productLayout layout) MultiplicationGate.fixedPass
      (factors layout x y z background) := by
  apply MultiplicationGate.box_routing_of_rates _ (RegisterRate.input x) (RegisterRate.input y)
  intro i
  change MultiplicationGate.armRate (factors layout x y z background) (layout.index (productSlots.get i)) = _
  rw [rate_at]
  rcases four_slots i with rfl | rfl | rfl | rfl
  all_goals exact FixedMeasurementArithmetic.bernoulli_true _

private theorem routed_scale (x y z : BoundedRate) (product : z.val.Equiv (x.val.mul y.val))
    (background : Fin count → FiniteProbRecord Bool) (j : Fin 5) :
    (ArithmeticGate.scale (scaleLayout layout j) (ProductRates.calibration j)).Routable
      (factors layout x y z background) := by
  apply RateScaling.routable_of_rates _ _ (ProductRates.scaleSource x y z j) (ProductRates.scaleTarget x y z j)
    (ProductRates.scale_room x y z j) (ProductRates.scale_cross x y z product j)
  · change MultiplicationGate.armRate (factors layout x y z background) (layout.index ((scaleSlots j).get 0)) = _
    rw [rate_at]
    rcases five_slots j with rfl | rfl | rfl | rfl | rfl
    all_goals exact FixedMeasurementArithmetic.bernoulli_true _
  · change MultiplicationGate.armRate (factors layout x y z background) (layout.index ((scaleSlots j).get 1)) = _
    rw [rate_at]
    rcases five_slots j with rfl | rfl | rfl | rfl | rfl
    all_goals exact FixedMeasurementArithmetic.bernoulli_true _
  · change MultiplicationGate.armRate (factors layout x y z background) (layout.index ((scaleSlots j).get 2)) = _
    rw [rate_at]
    rcases five_slots j with rfl | rfl | rfl | rfl | rfl
    all_goals exact FixedMeasurementArithmetic.bernoulli_true _

private theorem routed_add (x y z : BoundedRate) (background : Fin count → FiniteProbRecord Bool) (j : Fin 4) :
    AdditionGate.RoutingConditions (addLayout layout j) (factors layout x y z background) := by
  apply AdditionGate.quota_routing_of_factors _ (ProductRates.addition x y z j)
  intro i
  rw [AdditionGate.quotaFactors_index]
  change factors layout x y z background (layout.index ((addSlots j).get i)) = _
  rw [factor_at]
  rcases four_slots j with rfl | rfl | rfl | rfl <;>
    rcases six_slots i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- All rows can be routed simultaneously whenever the decoded
triple satisfies multiplication. -/
theorem routed (x y z : BoundedRate) (product : z.val.Equiv (x.val.mul y.val))
    (background : Fin count → FiniteProbRecord Bool) (block : Fin 12) :
    (gates layout block).Routable (factors layout x y z background) := by
  refine Fin.addCases (m := 1) (n := 11) ?_ ?_ block
  · intro j
    simpa only [gates, Fin.addCases_left, ArithmeticGate.Routable] using routed_product layout x y z background
  · intro other
    refine Fin.addCases (m := 5) (n := 6) ?_ ?_ other
    · intro j
      simpa only [gates, Fin.addCases_right, Fin.addCases_left] using routed_scale layout x y z product background j
    · intro rest
      refine Fin.addCases (m := 4) (n := 2) ?_ ?_ rest
      · intro j
        simpa only [gates, Fin.addCases_right, Fin.addCases_left, ArithmeticGate.Routable] using
          routed_add layout x y z background j
      · intro j
        have each : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
        rcases each j with rfl | rfl
        · change (MultiplicationGate.armRate (factors layout x y z background) (layout.index 8)).Equiv _
          rw [rate_at, show ((factorTable x y z).get 8).probVal (singletonEvent true) = RegisterRate.productOffset
            from FixedMeasurementArithmetic.bernoulli_true _]
          exact QProb.equiv_refl _
        · change (MultiplicationGate.armRate (factors layout x y z background) (layout.index 9)).Equiv _
          rw [rate_at, show ((factorTable x y z).get 9).probVal (singletonEvent true) = RegisterRate.balanceOffset
            from FixedMeasurementArithmetic.bernoulli_true _]
          exact QProb.equiv_refl _

/-- An encoded triple is attained if a native model on the declared
projection fits the full observational law and realizes its three
boundary rates. The hidden topology and alphabet sizes may vary. -/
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

/-- At the one observed law, the encoded unit triples attainable
by native fits are exactly the graph of decoded multiplication. -/
theorem fit_iff (x y z : BoundedRate) :
    NativeTriple layout x y z ↔ z.val.Equiv (x.val.mul y.val) := by
  constructor
  · rintro ⟨projection, native, projected, fit, first, second, resultRate⟩
    have balance := balance_of_constraints layout _ ((program layout).fitted_constraints native projected fit)
    have leftEq := QProb.add_congr (QProb.scale_congr 4 (QProb.mul_congr first second)) (QProb.equiv_refl RegisterRate.productOffset)
    have rightEq :=
      let pad := QProb.equiv_refl RegisterRate.quarter
      QProb.add_congr (QProb.add_congr (QProb.mul_congr pad first) (QProb.mul_congr pad second))
        (QProb.add_congr (QProb.mul_congr pad resultRate) (QProb.equiv_refl RegisterRate.balanceOffset))
    exact (RegisterRate.product_balance_iff x.val y.val z.val).mp
      (QProb.equiv_trans (QProb.equiv_symm leftEq) (QProb.equiv_trans balance rightEq))
  · intro product
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let bank := factors layout x y z background
    let witness := (program layout).allocation bank (routed layout x y z product background)
    let native := MenuNative.model (program layout).defaultMenu witness
    refine ⟨_, native, fun _ _ => rfl, MenuNative.model_fits _ witness, ?_⟩
    have assigned (i : Fin count) (value : QProb) (exactRate : MultiplicationGate.armRate bank i = value) :
        (MultiplicationGate.armRate
          (MenuNative.nativeResponseParities (program layout).defaultMenu native (fun _ _ => rfl)) i).Equiv value := by
      have actual := MenuNative.model_nativeResponseParities (program layout).defaultMenu witness i (singletonEvent true)
      exact QProb.equiv_trans actual (exactRate ▸ QProb.equiv_refl _)
    obtain ⟨first, second, third⟩ := boundary_rates layout x y z background
    exact ⟨assigned _ _ first, assigned _ _ second, assigned _ _ third⟩

end Thesis.Causality.ResponseParityMeasurement.RegisterMultiplication
