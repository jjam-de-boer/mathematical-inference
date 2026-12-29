import Thesis.CausalTransport.ResponseParityMenuAssembly
import Thesis.CausalTransport.ResponseParityRateConstant
import Thesis.Probability.RationalNorm

namespace Thesis.Causality.ResponseParityMeasurement.IntervalGate

open Probability FiniteProbRecord QualitativeTies

/-!
# Calibrate a closed interval with one shared report row

For endpoints `L ≤ U < 1`, put `V = (1-U)/(1-L)`. The main row
advertises all-pass mass `L*V` and gives the two tested arms failure
quotas `1-U` and `U-L*V`. A third, calibrated arm has rate one and
zero quota, so the existing routing cuts apply.

Honesty bounds each rate by the probability of avoiding its failure
label. The resulting caps are `U` and `V`. Independence fixes the
product at `L*V`, which forces the first rate to lie in the interval.
Conversely a chosen rate in the interval admits an auxiliary rate
and an honest routing. When the chosen rate vanishes, the all-pass
mass vanishes too and no division is needed.
-/

/-- A common count presentation of rational endpoints, including
singletons and intervals that start at zero. -/
structure Bounds where
  lower : Nat
  upper : Nat
  den : Nat
  ordered : lower ≤ upper
  proper : upper < den

namespace Bounds

variable (b : Bounds)

def low : QProb := ⟨b.lower, b.den, Nat.zero_lt_of_lt b.proper⟩
def high : QProb := ⟨b.upper, b.den, Nat.zero_lt_of_lt b.proper⟩

/-- Put arbitrary rational endpoints over one denominator. -/
def ofRational (low high : QProb) (ordered : low.LE high) (proper : high.num < high.den) : Bounds where
  lower := low.num * high.den
  upper := high.num * low.den
  den := high.den * low.den
  ordered := ordered
  proper := Nat.mul_lt_mul_of_pos_right proper low.den_pos

theorem ofRational_low (low high : QProb) (ordered : low.LE high) (proper : high.num < high.den) :
    (ofRational low high ordered proper).low.Equiv low := by
  change (low.num * high.den) * low.den = low.num * (high.den * low.den)
  exact Nat.mul_assoc _ _ _

theorem ofRational_high (low high : QProb) (ordered : low.LE high) (proper : high.num < high.den) :
    (ofRational low high ordered proper).high.Equiv high := by
  change (high.num * low.den) * high.den = high.num * (high.den * low.den)
  ac_rfl

private def remaining : Nat := b.den - b.lower
private def gap : Nat := b.den - b.upper

private theorem remaining_positive : 0 < b.remaining :=
  Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt b.ordered b.proper)

private theorem gap_positive : 0 < b.gap := Nat.sub_pos_of_lt b.proper

def auxiliaryCap : QProb := ⟨b.gap, b.remaining, b.remaining_positive⟩
def allPass : QProb := b.low.mul b.auxiliaryCap

private def firstQuota : Nat := b.gap * b.remaining
private def secondQuota : Nat := b.den * (b.upper - b.lower)

private theorem pass_add_first :
    b.lower * b.gap + b.firstQuota = b.den * b.gap := by
  unfold firstQuota remaining
  rw [Nat.mul_comm b.gap, ← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_le_of_lt b.ordered b.proper))]

private theorem counts_total :
    b.lower * b.gap + (b.firstQuota + b.secondQuota + 0) = b.den * b.remaining := by
  rw [Nat.add_zero, ← Nat.add_assoc, b.pass_add_first]
  unfold secondQuota
  rw [← Nat.mul_add]
  have split : b.gap + (b.upper - b.lower) = b.remaining := by
    have := b.ordered
    have := b.proper
    unfold gap remaining
    omega
  rw [split]

private theorem pass_add_second :
    b.lower * b.gap + b.secondQuota = b.upper * b.remaining := by
  apply Nat.add_right_cancel (m := b.firstQuota)
  have joined : b.lower * b.gap + b.secondQuota + b.firstQuota = b.den * b.remaining := by
    rw [Nat.add_right_comm, Nat.add_assoc]
    simpa only [Nat.add_zero] using b.counts_total
  rw [joined]
  unfold firstQuota gap
  rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt b.proper)]

/-- The advertised report is fixed by the endpoints alone. -/
def report : FiniteProbRecord (Route 3) where
  atoms := [(none, b.lower * b.gap), (some 0, b.firstQuota), (some 1, b.secondQuota), (some 2, 0)]
  den := b.den * b.remaining
  den_pos := Nat.mul_pos b.low.den_pos b.remaining_positive
  total_mass := by
    change b.lower * b.gap + (b.firstQuota + (b.secondQuota + (0 + 0))) = b.den * b.remaining
    simpa only [Nat.add_zero, Nat.add_assoc] using b.counts_total

theorem report_pass : (b.report.probVal Option.isNone).Equiv b.allPass := by
  apply QProb.equiv_refl

theorem report_third_zero : (b.report.probVal (singletonEvent (some 2))).num = 0 := rfl

theorem report_first_cap :
    (b.report.probVal (fun route => !(singletonEvent (some 0) route))).Equiv b.high := by
  change (b.lower * b.gap + (b.secondQuota + 0)) * b.den = b.upper * (b.den * b.remaining)
  rw [Nat.add_zero, b.pass_add_second]
  ac_rfl

theorem report_second_cap :
    (b.report.probVal (fun route => !(singletonEvent (some 1) route))).Equiv b.auxiliaryCap := by
  change (b.lower * b.gap + (b.firstQuota + 0)) * b.remaining = b.gap * (b.den * b.remaining)
  rw [Nat.add_zero, b.pass_add_first]
  ac_rfl

private theorem auxiliary_bounded : b.auxiliaryCap.LE QProb.one := by
  change b.gap * 1 ≤ 1 * b.remaining
  simpa only [Nat.mul_one, Nat.one_mul] using Nat.sub_le_sub_left b.ordered b.den

/-- Cancel the strictly positive auxiliary cap in the lower-bound
proof. The auxiliary rate itself is allowed to be zero. -/
theorem lower_of_product {x w : QProb} (product : (x.mul w).Equiv b.allPass)
    (room : w.LE b.auxiliaryCap) : b.low.LE x := by
  have maxProduct := QProb.mul_le_mul (QProb.le_refl x) room
  have ordered := QProb.le_congr product (QProb.equiv_refl _) maxProduct
  change (b.lower * b.gap) * (x.den * b.remaining) ≤
    (x.num * b.gap) * (b.den * b.remaining) at ordered
  have cancel : (b.lower * x.den) * (b.gap * b.remaining) ≤
      (x.num * b.den) * (b.gap * b.remaining) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using ordered
  exact Nat.le_of_mul_le_mul_right cancel (Nat.mul_pos b.gap_positive b.remaining_positive)

private def auxiliary (x : QProb) : QProb :=
  if positive : 0 < x.num then b.allPass.div x positive else QProb.zero

private theorem auxiliary_spec (x : QProb) (lower : b.low.LE x) :
    (x.mul (b.auxiliary x)).Equiv b.allPass ∧ (b.auxiliary x).LE b.auxiliaryCap := by
  unfold auxiliary
  split
  · rename_i positive
    refine ⟨?_, ?_⟩
    · simp only [QProb.Equiv, QProb.div, QProb.mul]
      ac_rfl
    · have h := QProb.mul_le_mul lower (QProb.le_refl b.auxiliaryCap)
      simpa only [allPass, QProb.LE, QProb.div, QProb.mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  · rename_i notPositive
    have zero := Nat.eq_zero_of_not_pos notPositive
    have lowZero : b.lower = 0 := by
      change b.lower * x.den ≤ x.num * b.den at lower
      rw [zero, Nat.zero_mul] at lower
      apply Nat.eq_zero_of_not_pos
      intro positive
      exact Nat.not_lt_of_ge lower (Nat.mul_pos positive x.den_pos)
    constructor
    · change (x.num * 0) * (b.den * b.remaining) = (b.lower * b.gap) * (x.den * 1)
      simp only [lowZero, Nat.mul_zero, Nat.zero_mul]
    · change 0 * b.remaining ≤ b.gap * 1
      rw [Nat.zero_mul]
      exact Nat.zero_le _

end Bounds

variable {count : Nat} (arms : TestedArms 3 count) (b : Bounds)

def selected : Fin count := arms.index 0

def test : MenuLaw count 1 where
  selector := MenuLaw.uniformSelector 0
  settings := MenuLaw.endpointSettings count
  active := fun _ => arms.active
  demand := fun _ _ => true
  reports := fun _ => b.report.map arms.reportRoute

theorem test_admissible : (test arms b).Admissible where
  menuPositive := MenuLaw.uniformSelector_positive 0
  levels := fun _ i _ bit => MenuLaw.endpointSettings_positive i bit
  reportsAdmitted := fun _ => arms.relabel_admitted b.report

private def certain : BoundedRate := ⟨QProb.one, by decide⟩

/-- The second row calibrates the padding arm. Each source row occurs
once and reads the same independent panel. -/
def program : MenuAssembly count 2 2 where
  defaultMenu := 0
  width := fun _ => 1
  source := fun i => if i.val = 0 then test arms b else RateConstant.law (arms.index 2) certain
  admissible := fun i => by
    by_cases first : i.val = 0
    · rw [if_pos first]
      exact test_admissible arms b
    · rw [if_neg first]
      exact RateConstant.admissible (arms.index 2) certain
  rowAt := fun i => ⟨i, 0⟩
  covers := by
    intro i row
    have only : ∀ j : Fin 1, j = 0 := by decide
    exact ⟨i, (only row).symm ▸ rfl⟩

private theorem tested_product (factors : Fin count → FiniteProbRecord Bool)
    (pin : (MultiplicationGate.armRate factors (arms.index 2)).Equiv QProb.one) :
    (FiniteProduct.qProduct 3 (fun i => MultiplicationGate.armRate factors (arms.index i))).Equiv
      ((MultiplicationGate.armRate factors (selected arms)).mul
        (MultiplicationGate.armRate factors (arms.index 1))) := by
  let rate := MultiplicationGate.armRate factors ∘ arms.index
  have unfoldProduct : (FiniteProduct.qProduct 3 rate).Equiv
      ((rate 2).mul ((rate 1).mul (rate 0))) := by
    change ((rate 2).mul ((rate 1).mul ((rate 0).mul QProb.one))).Equiv _
    exact QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _))
  exact QProb.equiv_trans unfoldProduct
    (QProb.equiv_trans (QProb.mul_congr pin (QProb.mul_comm _ _)) (QProb.one_mul _))

/-- Necessary and sufficient row conditions for an interval gate on
an already supplied factor bank. In a larger menu the target factor
may come from another gate. This condition keeps that factor intact. -/
structure Routable (factors : Fin count → FiniteProbRecord Bool) : Prop where
  pin : (MultiplicationGate.armRate factors (arms.index 2)).Equiv QProb.one
  product : ((MultiplicationGate.armRate factors (selected arms)).mul
    (MultiplicationGate.armRate factors (arms.index 1))).Equiv b.allPass
  targetCap : (MultiplicationGate.armRate factors (selected arms)).LE b.high
  auxiliaryCap : (MultiplicationGate.armRate factors (arms.index 1)).LE b.auxiliaryCap

/-- Recover exactly the interval row conditions from the advertised
products and the failure capacities of the two placed rows. -/
theorem routable_of_rows (factors : Fin count → FiniteProbRecord Bool)
    (products : (program arms b).law.ProductEquations factors)
    (caps : (program arms b).law.PassCaps factors) :
    Routable arms b factors := by
  let rate := MultiplicationGate.armRate factors
  have equations := ((program arms b).products_iff factors).mp products
  have pin : (rate (arms.index 2)).Equiv QProb.one :=
    RateConstant.eq_of_products (arms.index 2) certain factors (equations 1)
  have row : (test arms b).ProductEquations factors := equations 0
  have calibrated := QProb.equiv_trans (row 0)
    (QProb.equiv_trans (arms.qProduct_tested rate) (tested_product arms factors pin))
  have advertised : (((test arms b).reports 0).probVal Option.isNone).Equiv b.allPass :=
    QProb.equiv_trans (arms.relabel_all_pass b.report) b.report_pass
  have cap (i : Fin 3) : (rate (arms.index i)).LE
      (b.report.probVal (fun route => !(singletonEvent (some i) route))) :=
    QProb.le_congr (QProb.equiv_refl _) (arms.relabel_avoids b.report i) (caps 0 (arms.index i))
  refine ⟨pin, QProb.equiv_trans (QProb.equiv_symm calibrated) advertised, ?_, ?_⟩
  · exact QProb.le_congr (QProb.equiv_refl _) b.report_first_cap (cap 0)
  · exact QProb.le_congr (QProb.equiv_refl _) b.report_second_cap (cap 1)

theorem bounds_of_routable (factors : Fin count → FiniteProbRecord Bool)
    (route : Routable arms b factors) :
    let rate := MultiplicationGate.armRate factors (selected arms)
    b.low.LE rate ∧ rate.LE b.high :=
  ⟨b.lower_of_product route.product route.auxiliaryCap, route.targetCap⟩

/-- Route either row against the common factor bank. The first row
uses the padded two-arm capacity theorem. The second realizes the
unit-rate calibration in the very same bank. -/
def localRow (factors : Fin count → FiniteProbRecord Bool)
    (route : Routable arms b factors) (row : Fin 2) :
    LocalMenuRouting factors ((program arms b).law.active row)
      ((program arms b).law.demand row) ((program arms b).law.reports row) := by
  by_cases first : row.val = 0
  · simp only [MenuAssembly.law, program, if_pos first]
    apply LocalMenuRouting.ofThreeArmCuts factors arms (fun _ => true) b.report
    have product := QProb.equiv_trans (tested_product arms factors route.pin)
      (QProb.equiv_trans route.product (QProb.equiv_symm b.report_pass))
    have firstCap := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm b.report_first_cap) route.targetCap
    have secondCap := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm b.report_second_cap) route.auxiliaryCap
    exact ThreeArmProduct.padded_cuts_of_avoids _ _ _ product b.report_third_zero route.pin firstCap secondCap
  · simp only [MenuAssembly.law, program, if_neg first]
    exact RateConstant.localRow (arms.index 2) certain factors route.pin 0

/-- Both interval inequalities hold in every native fit. The lower
bound uses the capacity bound on the auxiliary arm, not an assumed
positive rate on the target arm. -/
theorem fitted_bounds
    {projection : FiniteLatentProjection (MenuNative.signature (program arms b).defaultMenu count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature (program arms b).defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph (program arms b).defaultMenu count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference (program arms b).defaultMenu (program arms b).law).probVal event)) :
    let rate := MultiplicationGate.armRate
      (MenuNative.nativeResponseParities (program arms b).defaultMenu native projected) (selected arms)
    b.low.LE rate ∧ rate.LE b.high := by
  let assembled := program arms b
  let witness := MenuNative.nativeAllocation assembled.defaultMenu native projected assembled.law_admissible fit
  have products := MenuNative.fitted_menu_products assembled.defaultMenu native projected assembled.law_admissible fit
  exact bounds_of_routable arms b witness.factors (routable_of_rows arms b witness.factors products witness.pass_le_avoids)

private theorem high_bounded : b.high.LE QProb.one := by
  change b.upper * 1 ≤ 1 * b.den
  simpa only [Nat.mul_one, Nat.one_mul] using Nat.le_of_lt b.proper

/-- Assign the selected rate, the computed auxiliary rate, and the
unit-rate padding factor, preserving the surrounding panel. -/
def factors (x : QProb) (lower : b.low.LE x) (upper : x.LE b.high)
    (background : Fin count → FiniteProbRecord Bool) (arm : Fin count) : FiniteProbRecord Bool :=
  let values (i : Fin 3) : BoundedRate :=
    if i.val = 0 then ⟨x, QProb.le_trans upper (high_bounded b)⟩
    else if i.val = 1 then ⟨b.auxiliary x,
      QProb.le_trans (b.auxiliary_spec x lower).2 b.auxiliary_bounded⟩
    else certain
  match arms.lookup arm with
  | none => background arm
  | some i => FixedMeasurementArithmetic.bernoulli (values i)

theorem factors_rate (x : QProb) (lower : b.low.LE x) (upper : x.LE b.high)
    (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (factors arms b x lower upper background) (selected arms) = x := by
  simp only [factors, selected, arms.lookup_index, MultiplicationGate.armRate]
  exact FixedMeasurementArithmetic.bernoulli_true _

/-- A supplied rate anywhere in the interval gives the local routing
certificate, including the zero endpoint. -/
theorem factors_routable (x : QProb) (lower : b.low.LE x) (upper : x.LE b.high)
    (background : Fin count → FiniteProbRecord Bool) :
    Routable arms b (factors arms b x lower upper background) := by
  let bank := factors arms b x lower upper background
  have aux := b.auxiliary_spec x lower
  have first : MultiplicationGate.armRate bank (selected arms) = x := factors_rate arms b x lower upper background
  have second : MultiplicationGate.armRate bank (arms.index 1) = b.auxiliary x := by
    change MultiplicationGate.armRate (factors arms b x lower upper background) (arms.index 1) = _
    simp only [factors, arms.lookup_index, MultiplicationGate.armRate]
    exact FixedMeasurementArithmetic.bernoulli_true _
  have last : MultiplicationGate.armRate bank (arms.index 2) = QProb.one := by
    change MultiplicationGate.armRate (factors arms b x lower upper background) (arms.index 2) = _
    simp only [factors, arms.lookup_index, MultiplicationGate.armRate]
    exact FixedMeasurementArithmetic.bernoulli_true _
  exact ⟨by rw [last]; exact QProb.equiv_refl _, by rw [first, second]; exact aux.1,
    by rw [first]; exact upper, by rw [second]; exact aux.2⟩

/-- Realize a chosen target rate with the exact two advertised rows.
Other panel factors can be supplied independently. -/
def allocation (x : QProb) (lower : b.low.LE x) (upper : x.LE b.high)
    (background : Fin count → FiniteProbRecord Bool) :
    MenuAllocation (program arms b).law :=
  MenuAllocation.ofLocalRows _ (localRow arms b _ (factors_routable arms b x lower upper background))

theorem allocation_rate (x : QProb) (lower : b.low.LE x) (upper : x.LE b.high)
    (background : Fin count → FiniteProbRecord Bool) :
    MultiplicationGate.armRate (allocation arms b x lower upper background).factors (selected arms) = x :=
  factors_rate arms b x lower upper background

/-- A rate is attainable when some finite full hidden DAG with the
advertised projection fits the compiled observational law and realizes it. -/
def Attainable (x : QProb) : Prop :=
  ∃ (projection : FiniteLatentProjection (MenuNative.signature (program arms b).defaultMenu count))
    (native : FiniteHiddenDAGSCM (MenuNative.signature (program arms b).defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph (program arms b).defaultMenu count).bidirected i j),
    (∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference (program arms b).defaultMenu (program arms b).law).probVal event)) ∧
    (MultiplicationGate.armRate
      (MenuNative.nativeResponseParities (program arms b).defaultMenu native projected) (selected arms)).Equiv x

/-- The selected native rate has exactly the declared closed rational
interval as its attainable set at this one observed law. -/
theorem attainable_iff (x : QProb) : Attainable arms b x ↔ b.low.LE x ∧ x.LE b.high := by
  constructor
  · rintro ⟨projection, native, projected, fit, value⟩
    have bounds := fitted_bounds arms b native projected fit
    exact ⟨QProb.le_congr (QProb.equiv_refl _) value bounds.1,
      QProb.le_congr value (QProb.equiv_refl _) bounds.2⟩
  · rintro ⟨lower, upper⟩
    let background : Fin count → FiniteProbRecord Bool := fun _ => ⟨[(false, 1)], 1, by decide, rfl⟩
    let witness := allocation arms b x lower upper background
    refine ⟨_, MenuNative.model (program arms b).defaultMenu witness, fun _ _ => rfl,
      MenuNative.model_fits _ witness, ?_⟩
    have actual := MenuNative.model_nativeResponseParities (program arms b).defaultMenu witness
      (selected arms) (singletonEvent true)
    have rate : MultiplicationGate.armRate witness.factors (selected arms) = x :=
      allocation_rate arms b x lower upper background
    exact QProb.equiv_trans actual (rate ▸ QProb.equiv_refl _)

end Thesis.Causality.ResponseParityMeasurement.IntervalGate
