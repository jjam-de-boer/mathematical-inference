import Thesis.Causality.BoundedMonomialEquations
import Thesis.Probability.FiniteProductResponse

namespace Thesis.Causality.FixedMeasurementArithmetic

open Probability FiniteProbRecord QualitativeTies

/-!
# Test bounded arithmetic with fixed Boolean measurements

A measurement reads two independent banks of Bernoulli bits and two
independent fair selector bits. The banks initially have separate rates.
Calibration compares corresponding bits from the two banks. A product
then uses independent draws even when its two operand indices are equal.
A fair outer selector compares two event probabilities by reading the
left event or the complement of the right event. The comparison succeeds
exactly when its observed bit is fair.

The readouts are supplied mechanisms. This construction does not infer
their truth tables from an observed graph.
-/

local infix:50 " ≈ " => QProb.Equiv
local infixl:65 " +ᵖ " => QProb.add
local infixl:70 " *ᵖ " => QProb.mul

def half : QProb := ⟨1, 2, by decide⟩

theorem half_bounded : half.LE QProb.one := by decide

/-- A Bernoulli record retains both declared labels, including zero weights. -/
def bernoulli (rate : BoundedRate) : FiniteProbRecord Bool where
  atoms := [(false, rate.val.den - rate.val.num), (true, rate.val.num)]
  den := rate.val.den
  den_pos := rate.val.den_pos
  total_mass := by
    have le : rate.val.num ≤ rate.val.den := by simpa [QProb.LE, QProb.one] using rate.property
    change rate.val.den - rate.val.num + rate.val.num = rate.val.den
    omega

theorem bernoulli_true (rate : BoundedRate) : (bernoulli rate).probVal id = rate.val := by
  obtain ⟨⟨num, den, positive⟩, bound⟩ := rate
  rfl

def fair : FiniteProbRecord Bool := bernoulli ⟨half, half_bounded⟩

abbrev Draw (n : Nat) := Fin n → Bool

/-- The rates of the two banks are free until the calibration data are imposed. -/
structure Rates (n : Nat) where
  first : Fin n → BoundedRate
  second : Fin n → BoundedRate

def bank (rates : Fin n → BoundedRate) : FiniteProbRecord (Draw n) :=
  FiniteProduct.record n (fun _ => Bool) (fun i => bernoulli (rates i))

abbrev Inputs (n : Nat) := Draw n × Draw n

def bankPrior (rates : Rates n) : FiniteProbRecord (Inputs n) :=
  (bank rates.first).product (bank rates.second)

abbrev Inner (n : Nat) := Bool × Inputs n

def innerPrior (rates : Rates n) : FiniteProbRecord (Inner n) := fair.product (bankPrior rates)

abbrev Ticket (n : Nat) := Bool × Inner n

def prior (rates : Rates n) : FiniteProbRecord (Ticket n) := fair.product (innerPrior rates)

/-- One fair selector reads either of two events on the same independent background. -/
def chooseEvent (left right : Event Ω) : Event (Bool × Ω) :=
  fun sample => if sample.1 then right sample.2 else left sample.2

theorem fair_choice (background : FiniteProbRecord Ω) (left right : Event Ω) :
    (fair.product background).probVal (chooseEvent left right) ≈
      half *ᵖ (background.probVal left +ᵖ background.probVal right) := by
  change eventMass (weightedCartesian [(false, 1), (true, 1)] background.atoms) (chooseEvent left right) * _ = _
  rw [eventMass_weightedCartesian_bind]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, chooseEvent,
    Bool.false_eq_true, if_false, if_true, Nat.one_mul, Nat.add_zero]
  let a := (background.probVal left).num
  let b := (background.probVal right).num
  let d := background.den
  change (a + b) * (2 * (d * d)) = (1 * (a * d + b * d)) * (2 * d)
  rw [Nat.one_mul, ← Nat.add_mul]
  ac_rfl

/-- Balance the two measurements using one independent fair bit. -/
def compareEvents (left right : Event Ω) : Event (Bool × Ω) :=
  chooseEvent left (fun value => !right value)

theorem comparison_fair_iff (background : FiniteProbRecord Ω) (left right : Event Ω) :
    (fair.product background).probVal (compareEvents left right) ≈ half ↔
      background.probVal left ≈ background.probVal right := by
  let massLeft := eventMass background.atoms left
  let massRight := eventMass background.atoms right
  let complement := eventMass background.atoms (fun value => !right value)
  let d := background.den
  have partition := eventMass_add_complement background.atoms right
  rw [background.total_mass] at partition
  change massRight + complement = d at partition
  have raw : (fair.product background).probVal (compareEvents left right) ≈
      ⟨massLeft + complement, 2 * d, Nat.mul_pos (by decide) background.den_pos⟩ := by
    change eventMass (weightedCartesian [(false, 1), (true, 1)] background.atoms) (compareEvents left right) *
        (2 * d) = (massLeft + complement) * (2 * d)
    rw [eventMass_weightedCartesian_bind]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, compareEvents, chooseEvent,
      Bool.false_eq_true, if_false, if_true, Nat.one_mul, Nat.add_zero, massLeft, complement]
  constructor
  · intro test
    have balanced := QProb.equiv_trans (QProb.equiv_symm raw) test
    change (massLeft + complement) * 2 = 1 * (2 * d) at balanced
    have equal : massLeft = massRight := by omega
    change massLeft * d = massRight * d
    rw [equal]
  · intro same
    change massLeft * d = massRight * d at same
    have equal := Nat.eq_of_mul_eq_mul_right background.den_pos same
    refine QProb.equiv_trans raw ?_
    change (massLeft + complement) * 2 = 1 * (2 * d)
    omega

def firstBit (i : Fin n) : Event (Inputs n) := fun x => x.1 i
def secondBit (i : Fin n) : Event (Inputs n) := fun x => x.2 i

private theorem bank_bit (rates : Fin n → BoundedRate) (i : Fin n) :
    (bank rates).probVal (fun draw => draw i) ≈ (rates i).val :=
  QProb.equiv_trans (FiniteProduct.record_coordinate_probVal n Bool (fun i => bernoulli (rates i)) i id)
    (bernoulli_true (rates i) ▸ QProb.equiv_refl _)

private theorem first_mass (rates : Rates n) (i : Fin n) :
    (bankPrior rates).probVal (firstBit i) ≈ (rates.first i).val := by
  have rect := (bank rates.first).product_probVal (bank rates.second) (fun draw => draw i) topEvent
  change (bankPrior rates).probVal (firstBit i) ≈ _
  refine QProb.equiv_trans (QProb.equiv_symm ((bankPrior rates).probVal_congr _ _
    (fun sample => Bool.and_true _))) (QProb.equiv_trans rect ?_)
  exact QProb.equiv_trans (QProb.mul_congr (bank_bit rates.first i) (bank rates.second).normalization)
    (QProb.mul_one _)

private theorem second_mass (rates : Rates n) (i : Fin n) :
    (bankPrior rates).probVal (secondBit i) ≈ (rates.second i).val :=
  QProb.equiv_trans ((bank rates.first).product_probVal_right (bank rates.second) (fun x => x i))
    (bank_bit rates.second i)

private theorem paired_mass (rates : Rates n) (i j : Fin n) :
    (bankPrior rates).probVal (fun x => firstBit i x && secondBit j x) ≈
      (rates.first i).val *ᵖ (rates.second j).val :=
  QProb.equiv_trans ((bank rates.first).product_probVal (bank rates.second) (fun x => x i) (fun x => x j))
    (QProb.mul_congr (bank_bit rates.first i) (bank_bit rates.second j))

private theorem lift_mass (rates : Rates n) (event : Event (Inputs n)) :
    (innerPrior rates).probVal (fun x => event x.2) ≈ (bankPrior rates).probVal event :=
  fair.product_probVal_right (bankPrior rates) event

private theorem fair_mass (rates : Rates n) :
    (innerPrior rates).probVal (fun x => x.1) ≈ half := by
  have rect := fair.product_probVal (bankPrior rates) id topEvent
  refine QProb.equiv_trans (QProb.equiv_symm ((innerPrior rates).probVal_congr _ _
    (fun sample => Bool.and_true _))) (QProb.equiv_trans rect ?_)
  exact QProb.equiv_trans (QProb.mul_congr (bernoulli_true ⟨half, half_bounded⟩ ▸ QProb.equiv_refl _)
    (bankPrior rates).normalization) (QProb.mul_one _)

/-- The inner selector averages two independent-bank measurements for addition. -/
def arithmeticLeft : BoundedConstraint n → Event (Inner n)
  | .equal a _ | .zero a | .one a | .half a => fun x => firstBit a x.2
  | .multiply a b _ => fun x => firstBit a x.2 && secondBit b x.2
  | .add a b _ => chooseEvent (firstBit a) (firstBit b)

def arithmeticRight : BoundedConstraint n → Event (Inner n)
  | .equal _ b => fun x => firstBit b x.2
  | .zero _ => fun _ => false
  | .one _ => topEvent
  | .half _ => fun x => x.1
  | .multiply _ _ r => fun x => firstBit r x.2
  | .add _ _ r => chooseEvent (firstBit r) (fun _ => false)

def testArithmetic (relation : BoundedConstraint n) : Event (Ticket n) :=
  compareEvents (arithmeticLeft relation) (arithmeticRight relation)

def testCalibration (i : Fin n) : Event (Ticket n) :=
  compareEvents (fun x => firstBit i x.2) (fun x => secondBit i x.2)

theorem calibration_fair_iff (rates : Rates n) (i : Fin n) :
    (prior rates).probVal (testCalibration i) ≈ half ↔ (rates.first i).val ≈ (rates.second i).val := by
  rw [testCalibration, prior, comparison_fair_iff]
  have first := QProb.equiv_trans (lift_mass rates (firstBit i)) (first_mass rates i)
  have second := QProb.equiv_trans (lift_mass rates (secondBit i)) (second_mass rates i)
  exact ⟨fun h => QProb.equiv_trans (QProb.equiv_symm first) (QProb.equiv_trans h second),
    fun h => QProb.equiv_trans first (QProb.equiv_trans h (QProb.equiv_symm second))⟩

theorem mul_cancel_positive {scale left right : QProb} (positive : 0 < scale.num)
    (same : scale *ᵖ left ≈ scale *ᵖ right) : left ≈ right := by
  change (scale.num * left.num) * (scale.den * right.den) =
    (scale.num * right.num) * (scale.den * left.den) at same
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos positive scale.den_pos)
  calc
    _ = _ := by
      change (scale.num * scale.den) * (left.num * right.den) =
        (scale.num * scale.den) * (right.num * left.den)
      calc
        _ = (scale.num * left.num) * (scale.den * right.den) := by ac_rfl
        _ = (scale.num * right.num) * (scale.den * left.den) := same
        _ = _ := by ac_rfl

private theorem arithmetic_probabilities (rates : Rates n) (calibrated : ∀ i, (rates.first i).val ≈ (rates.second i).val)
    (relation : BoundedConstraint n) :
    (innerPrior rates).probVal (arithmeticLeft relation) ≈ (innerPrior rates).probVal (arithmeticRight relation) ↔
      relation.holds (fun i => (rates.first i).val) := by
  have first (i : Fin n) := QProb.equiv_trans (lift_mass rates (firstBit i)) (first_mass rates i)
  cases relation with
  | equal a b =>
    exact ⟨fun same => QProb.equiv_trans (QProb.equiv_symm (first a)) (QProb.equiv_trans same (first b)),
      fun same => QProb.equiv_trans (first a) (QProb.equiv_trans same (QProb.equiv_symm (first b)))⟩
  | zero a =>
    have zero := (innerPrior rates).probVal_false
    exact ⟨fun same => QProb.equiv_trans (QProb.equiv_symm (first a)) (QProb.equiv_trans same zero),
      fun same => QProb.equiv_trans (first a) (QProb.equiv_trans same (QProb.equiv_symm zero))⟩
  | one a =>
    have one := (innerPrior rates).normalization
    exact ⟨fun same => QProb.equiv_trans (QProb.equiv_symm (first a)) (QProb.equiv_trans same one),
      fun same => QProb.equiv_trans (first a) (QProb.equiv_trans same (QProb.equiv_symm one))⟩
  | half a =>
    exact ⟨fun same => QProb.equiv_trans (QProb.equiv_symm (first a)) (QProb.equiv_trans same (fair_mass rates)),
      fun same => QProb.equiv_trans (first a) (QProb.equiv_trans same (QProb.equiv_symm (fair_mass rates)))⟩
  | multiply a b r =>
    have product := QProb.equiv_trans (lift_mass rates (fun x => firstBit a x && secondBit b x))
      (QProb.equiv_trans (paired_mass rates a b) (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm (calibrated b))))
    exact ⟨fun same => QProb.equiv_trans (QProb.equiv_symm product) (QProb.equiv_trans same (first r)),
      fun same => QProb.equiv_trans product (QProb.equiv_trans same (QProb.equiv_symm (first r)))⟩
  | add a b r =>
    have left := QProb.equiv_trans (fair_choice (bankPrior rates) (firstBit a) (firstBit b))
      (QProb.mul_congr (QProb.equiv_refl _) (QProb.add_congr (first_mass rates a) (first_mass rates b)))
    have right := QProb.equiv_trans (fair_choice (bankPrior rates) (firstBit r) (fun _ => false))
      (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_trans
        (QProb.add_congr (first_mass rates r) (bankPrior rates).probVal_false) (QProb.add_zero _)))
    constructor
    · intro same
      exact mul_cancel_positive (scale := half) (by decide) (QProb.equiv_trans
        (QProb.equiv_symm left) (QProb.equiv_trans same right))
    · intro same
      exact QProb.equiv_trans left (QProb.equiv_trans
        (QProb.mul_congr (QProb.equiv_refl _) same) (QProb.equiv_symm right))

/-- Once corresponding rates agree across banks, each measured bit is
fair exactly when its arithmetic constraint holds. -/
theorem arithmetic_fair_iff (rates : Rates n) (calibrated : ∀ i, (rates.first i).val ≈ (rates.second i).val)
    (relation : BoundedConstraint n) :
    (prior rates).probVal (testArithmetic relation) ≈ half ↔ relation.holds (fun i => (rates.first i).val) :=
  (comparison_fair_iff _ _ _).trans (arithmetic_probabilities rates calibrated relation)

end Thesis.Causality.FixedMeasurementArithmetic
