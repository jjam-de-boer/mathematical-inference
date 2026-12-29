import Thesis.CausalTransport.ResponseParityMenuConverse
import Thesis.Causality.ResponseParityPairQuotas

namespace Thesis.Causality.ResponseParityMeasurement.MultiplicationGate

open Probability FiniteProbRecord QualitativeTies

/-!
# A native shared-menu multiplication gate

The first row tests the two operands and a shared auxiliary arm. The
second tests the result and that same auxiliary arm. Both advertise the
same positive all-pass probability. Native fits must use one parity
rate per arm across both rows, so the common auxiliary rate cancels.
The fixed quotas construct the converse witnesses in the bounded region.
-/

/-- Slots (0,1,2,3) are the left operand, right operand, auxiliary arm
and result respectively. All four panel arms are distinct. -/
abbrev Layout (count : Nat) := TestedArms 4 count

variable {count : Nat} (layout : Layout count)

def left : Fin count := layout.index 0
def right : Fin count := layout.index 1
def auxiliary : Fin count := layout.index 2
def result : Fin count := layout.index 3

def operandArms : TestedArms 3 count where
  index := fun i => layout.index i.castSucc
  injective := fun equal => Fin.ext (congrArg (fun i : Fin 4 => i.val) (layout.injective equal))

private def pairSlot (i : Fin 2) : Fin 4 := if i.val = 0 then 3 else 2

def resultArms : TestedArms 2 count where
  index := fun i => layout.index (pairSlot i)
  injective := by
    have separate : ∀ i j : Fin 2, pairSlot i = pairSlot j → i = j := by decide
    intro i j equal
    exact separate i j (layout.injective equal)

private theorem operand_product (rates : Fin count → QProb) :
    (FiniteProduct.qProduct 3 (fun i => rates ((operandArms layout).index i))).Equiv
      ((rates (auxiliary layout)).mul ((rates (left layout)).mul (rates (right layout)))) := by
  simp only [FiniteProduct.qProduct, operandArms, left, right, auxiliary, QProb.Equiv,
    QProb.mul, QProb.one, Nat.mul_one]
  change ((rates (layout.index 2)).num * ((rates (layout.index 1)).num * (rates (layout.index 0)).num)) *
      ((rates (layout.index 2)).den * ((rates (layout.index 0)).den * (rates (layout.index 1)).den)) =
    ((rates (layout.index 2)).num * ((rates (layout.index 0)).num * (rates (layout.index 1)).num)) *
      ((rates (layout.index 2)).den * ((rates (layout.index 1)).den * (rates (layout.index 0)).den))
  ac_rfl

private theorem result_product (rates : Fin count → QProb) :
    (FiniteProduct.qProduct 2 (fun i => rates ((resultArms layout).index i))).Equiv
      ((rates (auxiliary layout)).mul (rates (result layout))) := by
  simp only [FiniteProduct.qProduct, resultArms, result, auxiliary, QProb.Equiv, QProb.mul, QProb.one, Nat.mul_one]
  rfl

/-- Both rows use the same advertised pass mass and a fixed split of
the failure mass. All-false and all-true settings support both levels
of each tested arm. -/
def law (pass : BoundedRate) : MenuLaw count 2 where
  selector := ⟨[(0, 1), (1, 1)], 2, by decide, rfl⟩
  settings := ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩
  active := fun menu => if menu.val = 0 then (operandArms layout).active else (resultArms layout).active
  demand := fun _ _ => true
  reports := fun menu =>
    if menu.val = 0 then (EqualQuotas.report true pass).map (operandArms layout).reportRoute
    else (EqualQuotas.pairReport pass).map (resultArms layout).reportRoute

private theorem relabel_admitted {arity : Nat} (arms : TestedArms arity count)
    (reports : FiniteProbRecord (Route arity)) :
    (((reports.map arms.reportRoute).probVal (fun route => !route.admitted arms.active)).num = 0) := by
  have asLocal := reports.map_probVal arms.reportRoute (fun route => !route.admitted arms.active)
  apply (QProb.equiv_num_zero_iff asLocal).mpr
  change eventMass reports.atoms (fun route => !(arms.reportRoute route).admitted arms.active) = 0
  have checked (route : Route arity) : (!((arms.reportRoute route).admitted arms.active)) = false := by
    cases route with
    | none => rfl
    | some i =>
      simp only [TestedArms.reportRoute, Option.map_some, Route.admitted, TestedArms.active, arms.lookup_index i,
        Option.isSome_some, Bool.not_true]
  rw [eventMass_congr _ _ (fun _ => false) checked, eventMass_false]

theorem admissible (pass : BoundedRate) : (law layout pass).Admissible where
  menuPositive := by
    have positive : ∀ menu : Fin 2,
        (show FiniteProbRecord (Fin 2) from ⟨[(0, 1), (1, 1)], 2, by decide, rfl⟩).EventPositive
          (singletonEvent menu) := by decide +kernel
    exact positive
  levels := by
    intro _ i _ bit
    cases bit <;> change 0 < 1 <;> decide
  reportsAdmitted := by
    intro menu
    by_cases first : menu.val = 0
    · simpa only [law, if_pos first] using relabel_admitted (operandArms layout) (EqualQuotas.report true pass)
    · simpa only [law, if_neg first] using relabel_admitted (resultArms layout) (EqualQuotas.pairReport pass)

private theorem relabel_all_pass {arity : Nat} (arms : TestedArms arity count)
    (reports : FiniteProbRecord (Route arity)) :
    (((reports.map arms.reportRoute).probVal Option.isNone)).Equiv (reports.probVal Option.isNone) := by
  refine QProb.equiv_trans (reports.map_probVal arms.reportRoute Option.isNone) ?_
  exact reports.probVal_congr _ _ (fun route => by cases route <;> rfl)

theorem advertised_all_pass (pass : BoundedRate) (menu : Fin 2) :
    (((law layout pass).reports menu).probVal Option.isNone).Equiv pass.val := by
  by_cases first : menu.val = 0
  · simp only [law, if_pos first]
    exact QProb.equiv_trans (relabel_all_pass (operandArms layout) _) (EqualQuotas.report_all_pass true pass)
  · simp only [law, if_neg first]
    exact QProb.equiv_trans (relabel_all_pass (resultArms layout) _) (EqualQuotas.pairReport_all_pass pass)

/-- The rate represented by a factor is its probability of parity true. -/
def armRate (factors : Fin count → FiniteProbRecord Bool) (arm : Fin count) : QProb :=
  (factors arm).probVal (singletonEvent true)

/-- Every fitting native DAG with the declared menu projection forces
the multiplication equation on the three extracted rates. The fitting
model itself can have any finite hidden topology with that projection. -/
theorem fitted_multiplication (pass : BoundedRate) (positive : 0 < pass.val.num)
    {projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 2) count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 2) count) projection)
    (projected : ∀ a b, projection.observedGraph.bidirected a b = (MenuNative.graph (0 : Fin 2) count).bidirected a b)
    (fit : ∀ event, (native.observationalValue event).Equiv ((MenuNative.reference 0 (law layout pass)).probVal event)) :
    let rates := armRate (MenuNative.nativeResponseParities 0 native projected)
    (rates (result layout)).Equiv ((rates (left layout)).mul (rates (right layout))) := by
  let rates := armRate (MenuNative.nativeResponseParities 0 native projected)
  have products := MenuNative.fitted_menu_products 0 native projected (admissible layout pass) fit
  have first : pass.val.Equiv ((rates (auxiliary layout)).mul ((rates (left layout)).mul (rates (right layout)))) := by
    refine QProb.equiv_trans (QProb.equiv_symm (advertised_all_pass layout pass 0)) ?_
    refine QProb.equiv_trans (products 0) ?_
    exact QProb.equiv_trans ((operandArms layout).qProduct_tested rates) (operand_product layout rates)
  have second : pass.val.Equiv ((rates (auxiliary layout)).mul (rates (result layout))) := by
    refine QProb.equiv_trans (QProb.equiv_symm (advertised_all_pass layout pass 1)) ?_
    refine QProb.equiv_trans (products 1) ?_
    exact QProb.equiv_trans ((resultArms layout).qProduct_tested rates) (result_product layout rates)
  have live := (QProb.equiv_num_pos_iff second).mp positive
  have auxiliaryPositive : 0 < (rates (auxiliary layout)).num := Nat.pos_of_mul_pos_right live
  exact FixedMeasurementArithmetic.mul_cancel_positive auxiliaryPositive
    (QProb.equiv_trans (QProb.equiv_symm second) first)

/-- Local obligations on a shared factor bank. Other panel arms are
free. The small-rate conditions certify that the fixed failure quotas
can be met as well as the two all-pass masses. -/
structure RoutingConditions (pass : BoundedRate) (factors : Fin count → FiniteProbRecord Bool) : Prop where
  leftSmall : (armRate factors (left layout)).LE (EqualQuotas.passLimit true)
  rightSmall : (armRate factors (right layout)).LE (EqualQuotas.passLimit true)
  auxiliarySmall : (armRate factors (auxiliary layout)).LE (EqualQuotas.passLimit true)
  resultSmall : (armRate factors (result layout)).LE (EqualQuotas.passLimit false)
  operandsPass : ((armRate factors (auxiliary layout)).mul
    ((armRate factors (left layout)).mul (armRate factors (right layout)))).Equiv pass.val
  resultPass : ((armRate factors (auxiliary layout)).mul (armRate factors (result layout))).Equiv pass.val

/-- Either test can be used as a local row in a larger arithmetic menu
with the same supplied factor bank. -/
def localRow (pass : BoundedRate) (factors : Fin count → FiniteProbRecord Bool)
    (wellRouted : RoutingConditions layout pass factors) (menu : Fin 2) :
    LocalMenuRouting factors ((law layout pass).active menu) ((law layout pass).demand menu)
      ((law layout pass).reports menu) := by
  by_cases first : menu.val = 0
  · simp only [law, if_pos first]
    apply LocalMenuRouting.ofThreeArmCuts factors (operandArms layout) (fun _ => true) (EqualQuotas.report true pass)
    refine EqualQuotas.three_cuts _ _ pass ?_ ?_
    · exact QProb.equiv_trans (operand_product layout (armRate factors)) wellRouted.operandsPass
    · intro i
      have casesIndex : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases casesIndex i with rfl | rfl | rfl
      · exact wellRouted.leftSmall
      · exact wellRouted.rightSmall
      · exact wellRouted.auxiliarySmall
  · simp only [law, if_neg first]
    apply LocalMenuRouting.ofPairQuotas factors (resultArms layout) (fun _ => true) pass
    · exact QProb.equiv_trans (result_product layout (armRate factors)) wellRouted.resultPass
    · intro i
      have casesIndex : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases casesIndex i with rfl | rfl
      · exact wellRouted.resultSmall
      · exact QProb.le_trans wellRouted.auxiliarySmall (by decide)

def allocation (pass : BoundedRate) (factors : Fin count → FiniteProbRecord Bool)
    (wellRouted : RoutingConditions layout pass factors) : MenuAllocation (law layout pass) :=
  MenuAllocation.ofLocalRows factors (localRow layout pass factors wellRouted)

theorem allocation_fits (pass : BoundedRate) (factors : Fin count → FiniteProbRecord Bool)
    (wellRouted : RoutingConditions layout pass factors)
    (event : Event (MenuNative.signature (0 : Fin 2) count).Assignment) :
    ((MenuNative.model 0 (allocation layout pass factors wellRouted)).observationalValue event).Equiv
      ((MenuNative.reference 0 (law layout pass)).probVal event) :=
  MenuNative.model_fits 0 (allocation layout pass factors wellRouted) event

/-!
## A fixed positive report law for an entire input box

The observed menu below is independent of the two operands. For any
operands in `[1/16, 1/8]`, the result is in `[1/256, 1/64]`. With
advertised all-pass probability `1/4096`, choosing the auxiliary rate
as that probability divided by the result gives a positive rate at
most `1/16`. Both quota theorems therefore apply uniformly.
-/

def lowerBound : QProb := ⟨1, 16, by decide⟩
def upperBound : QProb := ⟨1, 8, by decide⟩
def fixedPass : BoundedRate := ⟨⟨1, 4096, by decide⟩, by decide⟩

structure InputRate where
  val : QProb
  lower : lowerBound.LE val
  upper : val.LE upperBound

private theorem mul_mono {a b c d : QProb} (first : a.LE c) (second : b.LE d) :
    (a.mul b).LE (c.mul d) := by
  change (a.num * b.num) * (c.den * d.den) ≤ (c.num * d.num) * (a.den * b.den)
  calc
    _ = (a.num * c.den) * (b.num * d.den) := by ac_rfl
    _ ≤ (c.num * a.den) * (d.num * b.den) := Nat.mul_le_mul first second
    _ = _ := by ac_rfl

private theorem input_positive (input : InputRate) : 0 < input.val.num := by
  have lower := input.lower
  change 1 * input.val.den ≤ input.val.num * 16 at lower
  exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one input.val.den_pos) lower)

private def outputRate (a b : InputRate) : QProb := a.val.mul b.val

private theorem output_positive (a b : InputRate) : 0 < (outputRate a b).num :=
  Nat.mul_pos (input_positive a) (input_positive b)

private def auxiliaryRate (a b : InputRate) : QProb :=
  fixedPass.val.div (outputRate a b) (output_positive a b)

private theorem auxiliary_bound (a b : InputRate) : (auxiliaryRate a b).LE lowerBound := by
  have lower := mul_mono a.lower b.lower
  change 1 * (outputRate a b).den ≤ (outputRate a b).num * 256 at lower
  change (1 * (outputRate a b).den) * 16 ≤ 1 * (4096 * (outputRate a b).num)
  rw [Nat.one_mul, Nat.one_mul] at *
  omega

private theorem output_bound (a b : InputRate) : (outputRate a b).LE (EqualQuotas.passLimit false) :=
  QProb.le_trans (mul_mono a.upper b.upper) (by decide)

private def boxRate (a b : InputRate) (slot : Fin 4) : BoundedRate :=
  if slot.val = 0 then ⟨a.val, QProb.le_trans a.upper (by decide)⟩
  else if slot.val = 1 then ⟨b.val, QProb.le_trans b.upper (by decide)⟩
  else if slot.val = 2 then ⟨auxiliaryRate a b, QProb.le_trans (auxiliary_bound a b) (by decide)⟩
  else ⟨outputRate a b, QProb.le_trans (output_bound a b) (by decide)⟩

/-- Assign the gate's factors, keeping arbitrary prescribed factors at
the remaining panel arms. -/
def boxFactors (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) (arm : Fin count) :
    FiniteProbRecord Bool :=
  match layout.lookup arm with
  | none => background arm
  | some slot => FixedMeasurementArithmetic.bernoulli (boxRate a b slot)

theorem boxFactors_outside (a b : InputRate) (background : Fin count → FiniteProbRecord Bool)
    {arm : Fin count} (untested : layout.lookup arm = none) :
    boxFactors layout a b background arm = background arm := by
  simp only [boxFactors, untested]

private theorem box_factor_rate (a b : InputRate) (background : Fin count → FiniteProbRecord Bool)
    (slot : Fin 4) :
    armRate (boxFactors layout a b background) (layout.index slot) = (boxRate a b slot).val := by
  rw [armRate, boxFactors, layout.lookup_index]
  exact FixedMeasurementArithmetic.bernoulli_true _

theorem box_input_result_rates (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    let rates := armRate (boxFactors layout a b background)
    rates (left layout) = a.val ∧ rates (right layout) = b.val ∧ rates (result layout) = a.val.mul b.val :=
  ⟨box_factor_rate layout a b background 0, box_factor_rate layout a b background 1,
    box_factor_rate layout a b background 3⟩

/-- Every pair in the declared input box has a routed witness for the
same fixed observational law, with its product at the result slot. -/
theorem box_routing (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    RoutingConditions layout fixedPass (boxFactors layout a b background) := by
  have leftRate : armRate (boxFactors layout a b background) (left layout) = a.val :=
    box_factor_rate layout a b background 0
  have rightRate : armRate (boxFactors layout a b background) (right layout) = b.val :=
    box_factor_rate layout a b background 1
  have auxiliaryRate_eq : armRate (boxFactors layout a b background) (auxiliary layout) = auxiliaryRate a b :=
    box_factor_rate layout a b background 2
  have resultRate_eq : armRate (boxFactors layout a b background) (result layout) = outputRate a b :=
    box_factor_rate layout a b background 3
  have pass : ((auxiliaryRate a b).mul (outputRate a b)).Equiv fixedPass.val :=
    QProb.equiv_trans (QProb.mul_comm _ _) (QProb.mul_div_cancel fixedPass.val _ (output_positive a b))
  constructor
  · rw [leftRate]
    exact QProb.le_trans a.upper (by decide)
  · rw [rightRate]
    exact QProb.le_trans b.upper (by decide)
  · rw [auxiliaryRate_eq]
    exact QProb.le_trans (auxiliary_bound a b) (by decide)
  · rw [resultRate_eq]
    exact output_bound a b
  · rw [leftRate, rightRate, auxiliaryRate_eq]
    exact pass
  · rw [resultRate_eq, auxiliaryRate_eq]
    exact pass

/-- The box witness uses the same fixed report law for every pair of
operands and every choice of untouched background factors. -/
def boxAllocation (a b : InputRate) (background : Fin count → FiniteProbRecord Bool) :
    MenuAllocation (law layout fixedPass) :=
  allocation layout fixedPass (boxFactors layout a b background) (box_routing layout a b background)

theorem box_fits (a b : InputRate) (background : Fin count → FiniteProbRecord Bool)
    (event : Event (MenuNative.signature (0 : Fin 2) count).Assignment) :
    ((MenuNative.model 0 (boxAllocation layout a b background)).observationalValue event).Equiv
      ((MenuNative.reference 0 (law layout fixedPass)).probVal event) :=
  MenuNative.model_fits 0 (boxAllocation layout a b background) event

/-- At fixed observations, the attainable native rate triples with
operands in the declared input box are exactly the graph of
multiplication. The fitting direction admits every finite hidden DAG
with the menu projection. The realization direction constructs one. -/
theorem box_fit_iff (a b : InputRate) (z : QProb) :
    (∃ (projection : FiniteLatentProjection (MenuNative.signature (0 : Fin 2) count))
      (native : FiniteHiddenDAGSCM (MenuNative.signature (0 : Fin 2) count) projection)
      (projected : ∀ i j, projection.observedGraph.bidirected i j = (MenuNative.graph (0 : Fin 2) count).bidirected i j),
      (∀ event, (native.observationalValue event).Equiv ((MenuNative.reference 0 (law layout fixedPass)).probVal event)) ∧
        let rates := armRate (MenuNative.nativeResponseParities 0 native projected)
        (rates (left layout)).Equiv a.val ∧ (rates (right layout)).Equiv b.val ∧
          (rates (result layout)).Equiv z) ↔ z.Equiv (a.val.mul b.val) := by
  constructor
  · rintro ⟨projection, native, projected, fit, aRate, bRate, zRate⟩
    refine QProb.equiv_trans (QProb.equiv_symm zRate) ?_
    exact QProb.equiv_trans (fitted_multiplication layout fixedPass (by decide) native projected fit)
      (QProb.mul_congr aRate bRate)
  · intro equal
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let witness := boxAllocation layout a b background
    refine ⟨_, MenuNative.model 0 witness, fun _ _ => rfl, box_fits layout a b background, ?_⟩
    have assigned (i : Fin count) (p : QProb) (rate_eq : armRate witness.factors i = p) :
        (armRate (MenuNative.nativeResponseParities 0 (MenuNative.model 0 witness) (fun _ _ => rfl)) i).Equiv p := by
      rw [← rate_eq]
      exact MenuNative.model_nativeResponseParities 0 witness i (singletonEvent true)
    obtain ⟨aRate, bRate, zRate⟩ := box_input_result_rates layout a b background
    exact ⟨assigned _ _ aRate, assigned _ _ bRate,
      QProb.equiv_trans (assigned _ _ zRate) (QProb.equiv_symm equal)⟩

end Thesis.Causality.ResponseParityMeasurement.MultiplicationGate
