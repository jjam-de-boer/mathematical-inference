import Thesis.CausalTransport.ResponseParityAddition
import Thesis.CausalTransport.ResponseParityRateScaling
import Thesis.CausalTransport.ResponseParityInterval

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord QualitativeTies

/-!
## Arithmetic gates on the shared panel

Each gate keeps its advertised rows and constructive routing
conditions. Multiplication, addition, scaling and constants follow
from the row products. Interval gates also read the failure label
capacities. All derived constraints refer to one shared factor bank.
A bank that routes every gate constructs a full native fit.
-/

inductive ArithmeticGate (count : Nat)
  | multiply (layout : MultiplicationGate.Layout count) (pass : BoundedRate) (positive : 0 < pass.val.num)
  | add (layout : AdditionGate.Layout count)
  | scale (layout : RateScaling.Layout count) (calibration : RateScaling.Calibration)
  | constant (arm : Fin count) (pass : BoundedRate)
  | interval (arms : TestedArms 3 count) (bounds : IntervalGate.Bounds)

namespace ArithmeticGate

variable {count : Nat}

def width : ArithmeticGate count → Nat
  | .multiply .. | .scale .. | .interval .. => 2
  | .add .. => 4
  | .constant .. => 1

theorem width_positive (gate : ArithmeticGate count) : 0 < gate.width := by
  cases gate <;> simp only [width] <;> decide

def law (gate : ArithmeticGate count) : MenuLaw count gate.width :=
  match gate with
  | .multiply layout pass _ => MultiplicationGate.law layout pass
  | .add layout => AdditionGate.law layout
  | .scale layout calibration => (RateScaling.menu layout calibration).law
  | .constant arm pass => RateConstant.law arm pass
  | .interval arms bounds => (IntervalGate.program arms bounds).law

theorem admissible (gate : ArithmeticGate count) : gate.law.Admissible := by
  cases gate with
  | multiply layout pass _ => exact MultiplicationGate.admissible layout pass
  | add layout => exact AdditionGate.admissible layout
  | scale layout calibration => exact (RateScaling.menu layout calibration).admissible
  | constant arm pass => exact RateConstant.admissible arm pass
  | interval arms bounds => exact (IntervalGate.program arms bounds).law_admissible

/-- The arithmetic relation enforced at the gates' shared arm rates. -/
def Constraint (gate : ArithmeticGate count) (factors : Fin count → FiniteProbRecord Bool) : Prop :=
  let rates := MultiplicationGate.armRate factors
  match gate with
  | .multiply layout .. =>
    (rates (MultiplicationGate.result layout)).Equiv
      ((rates (MultiplicationGate.left layout)).mul (rates (MultiplicationGate.right layout)))
  | .add layout =>
    (rates (AdditionGate.result layout)).Equiv
      ((rates (AdditionGate.operand layout false)).add (rates (AdditionGate.operand layout true)))
  | .scale layout calibration =>
    (calibration.left.val.mul (rates (RateScaling.right layout))).Equiv
      (calibration.right.val.mul (rates (RateScaling.left layout)))
  | .constant arm pass => (rates arm).Equiv pass.val
  | .interval arms bounds =>
    let rate := rates (IntervalGate.selected arms)
    bounds.low.LE rate ∧ rate.LE bounds.high

/-- Product equations and the allowed report labels constrain the
same arm rates even when a gate is placed inside a larger menu. -/
theorem constraint_of_rows (gate : ArithmeticGate count) (factors : Fin count → FiniteProbRecord Bool)
    (products : gate.law.ProductEquations factors) (caps : gate.law.PassCaps factors) :
    gate.Constraint factors := by
  cases gate with
  | multiply layout pass positive => exact MultiplicationGate.multiplication_of_products layout pass positive factors products
  | add layout => exact AdditionGate.addition_of_products layout factors products
  | scale layout calibration => exact RateScaling.cross_of_products layout calibration factors products
  | constant arm pass => exact RateConstant.eq_of_products arm pass factors products
  | interval arms bounds =>
    exact IntervalGate.bounds_of_routable arms bounds factors
      (IntervalGate.routable_of_rows arms bounds factors products caps)

/-- Sufficient local conditions for constructing witnesses. They
include the bounds needed by the fixed report quotas. -/
def Routable (gate : ArithmeticGate count) (factors : Fin count → FiniteProbRecord Bool) : Prop :=
  match gate with
  | .multiply layout pass _ => MultiplicationGate.RoutingConditions layout pass factors
  | .add layout => AdditionGate.RoutingConditions layout factors
  | .scale layout calibration =>
    let rows := RateScaling.menu layout calibration
    rows.Equations factors ∧
      ∀ row slot, (rows.rate factors row slot).LE (EqualQuotas.passLimit false)
  | .constant arm pass => (MultiplicationGate.armRate factors arm).Equiv pass.val
  | .interval arms bounds => IntervalGate.Routable arms bounds factors

/-- Every arm used by the gate lies in the supplied part of the panel.
For the structured gates this includes their private auxiliary arms. -/
def Within (scope : Fin count → Prop) : ArithmeticGate count → Prop
  | .multiply layout .. => ∀ i, scope (layout.index i)
  | .add layout => ∀ i, scope (layout.index i)
  | .scale layout _ => ∀ i, scope (layout.index i)
  | .constant arm _ => scope arm
  | .interval layout _ => ∀ i, scope (layout.index i)

/-- Reuse an existing routing certificate when the larger factor bank
agrees on the gate's arms. The rows can be lifted against the new
background without changing any local routing probabilities. -/
theorem routable_of_agree (gate : ArithmeticGate count) (scope : Fin count → Prop)
    (inside : gate.Within scope) (source target : Fin count → FiniteProbRecord Bool)
    (same : ∀ arm, scope arm → source arm = target arm) (routed : gate.Routable source) :
    gate.Routable target := by
  have rate (arm : Fin count) (hin : scope arm) : MultiplicationGate.armRate source arm = MultiplicationGate.armRate target arm :=
    congrArg (fun factor => factor.probVal (singletonEvent true)) (same arm hin)
  cases gate with
  | multiply layout p positive =>
    have r : MultiplicationGate.RoutingConditions layout p source := routed
    have left := rate (MultiplicationGate.left layout) (inside 0)
    have right := rate (MultiplicationGate.right layout) (inside 1)
    have aux := rate (MultiplicationGate.auxiliary layout) (inside 2)
    have result := rate (MultiplicationGate.result layout) (inside 3)
    exact ⟨left ▸ r.leftSmall, right ▸ r.rightSmall, aux ▸ r.auxiliarySmall, result ▸ r.resultSmall,
      by rw [← left, ← right, ← aux]; exact r.operandsPass,
      by rw [← result, ← aux]; exact r.resultPass⟩
  | add layout =>
    have r : AdditionGate.RoutingConditions layout source := routed
    have operand (side : Bool) : MultiplicationGate.armRate source (AdditionGate.operand layout side) =
        MultiplicationGate.armRate target (AdditionGate.operand layout side) := rate _ (inside (AdditionGate.operandSlot side))
    have aux (side : Bool) : MultiplicationGate.armRate source (AdditionGate.auxiliary layout side) =
        MultiplicationGate.armRate target (AdditionGate.auxiliary layout side) := rate _ (inside (AdditionGate.auxiliarySlot side))
    have result : MultiplicationGate.armRate source (AdditionGate.result layout) = MultiplicationGate.armRate target (AdditionGate.result layout) :=
      rate _ (inside 2)
    have ratio (side : Bool) : AdditionGate.ratioRate layout source side = AdditionGate.ratioRate layout target side :=
      congrArg (fun factor => factor.probVal (singletonEvent (!side))) (same _ (inside 3))
    exact ⟨fun side => operand side ▸ r.operandSmall side, result ▸ r.resultSmall,
      fun side => ratio side ▸ r.ratioBound side, fun side => aux side ▸ r.auxiliarySmall side,
      fun side => by rw [← aux side, ← result, ← ratio side]; exact r.triplePass side,
      fun side => by rw [← aux side, ← operand side]; exact r.pairPass side⟩
  | scale layout calibration =>
    exact RateScaling.routing_of_agree layout calibration source target (fun i => same _ (inside i))
      routed.1 routed.2
  | constant arm p =>
    change (MultiplicationGate.armRate target arm).Equiv p.val
    rw [← rate arm inside]
    exact routed
  | interval layout bounds =>
    have r : IntervalGate.Routable layout bounds source := routed
    have left : MultiplicationGate.armRate source (IntervalGate.selected layout) = MultiplicationGate.armRate target (IntervalGate.selected layout) :=
      rate _ (inside 0)
    have aux := rate _ (inside 1)
    have pin := rate _ (inside 2)
    exact ⟨pin ▸ r.pin, by rw [← left, ← aux]; exact r.product,
      left ▸ r.targetCap, aux ▸ r.auxiliaryCap⟩

def localRow (gate : ArithmeticGate count) (factors : Fin count → FiniteProbRecord Bool)
    (routed : gate.Routable factors) (row : Fin gate.width) :
    LocalMenuRouting factors (gate.law.active row) (gate.law.demand row) (gate.law.reports row) := by
  cases gate with
  | multiply layout pass _ => exact MultiplicationGate.localRow layout pass factors routed row
  | add layout => exact AdditionGate.localRow layout factors routed row
  | scale layout calibration =>
    let rows := RateScaling.menu layout calibration
    have certificates : rows.Equations factors ∧
        ∀ row slot, (rows.rate factors row slot).LE (EqualQuotas.passLimit false) := routed
    exact rows.localRow factors row (certificates.1 row) (certificates.2 row)
  | constant arm pass => exact RateConstant.localRow arm pass factors routed row
  | interval arms bounds => exact IntervalGate.localRow arms bounds factors routed row

end ArithmeticGate

/-- A finite family of gates, each sharing the same panel, with a
supplied placement of all of its rows in one observed menu. -/
structure ArithmeticMenu (count blocks menus : Nat) where
  defaultMenu : Fin menus
  gates : Fin blocks → ArithmeticGate count
  rowAt : Fin menus → (Σ block, Fin (gates block).width)
  covers : ∀ block row, ∃ i, rowAt i = ⟨block, row⟩

namespace ArithmeticMenu

variable {count blocks : Nat}

private def entries (gates : Fin blocks → ArithmeticGate count) :
    List (Σ block, Fin (gates block).width) :=
  (List.finRange blocks).flatMap (fun block =>
    (List.finRange (gates block).width).map (fun row => ⟨block, row⟩))

private theorem entry_complete (gates : Fin blocks → ArithmeticGate count)
    (block : Fin blocks) (row : Fin (gates block).width) :
    (⟨block, row⟩ : Σ block, Fin (gates block).width) ∈ entries gates :=
  List.mem_flatMap.mpr ⟨block, List.mem_finRange block, List.mem_map.mpr ⟨row, List.mem_finRange row, rfl⟩⟩

/-- The compiler uses one global selector entry for each declared
gate row. The count depends on the gate arities, not on model rates. -/
def rowCount (gates : Fin blocks → ArithmeticGate count) : Nat := (entries gates).length

private theorem rowCount_positive (gates : Fin blocks → ArithmeticGate count) (firstBlock : Fin blocks) :
    0 < rowCount gates := by
  obtain ⟨i, _⟩ := List.mem_iff_get.mp
    (entry_complete gates firstBlock ⟨0, (gates firstBlock).width_positive⟩)
  exact Nat.zero_lt_of_lt i.isLt

/-- Enumerate every row of the declared nonempty gate family in order. -/
def compile (gates : Fin blocks → ArithmeticGate count) (firstBlock : Fin blocks) :
    ArithmeticMenu count blocks (rowCount gates) where
  defaultMenu := ⟨0, rowCount_positive gates firstBlock⟩
  gates := gates
  rowAt := (entries gates).get
  covers := fun block row => List.mem_iff_get.mp (entry_complete gates block row)

variable {menus : Nat} (program : ArithmeticMenu count blocks menus)

private def assembly : MenuAssembly count blocks menus where
  defaultMenu := program.defaultMenu
  width := fun block => (program.gates block).width
  source := fun block => (program.gates block).law
  admissible := fun block => (program.gates block).admissible
  rowAt := program.rowAt
  covers := program.covers

def law : MenuLaw count menus := program.assembly.law

/-- The gate constraints use only the compiled rows and the common
factor bank. Extra menu rows may coexist with these constraints. -/
theorem constraints_of_rows (factors : Fin count → FiniteProbRecord Bool)
    (products : program.law.ProductEquations factors) (caps : program.law.PassCaps factors) :
    ∀ block, (program.gates block).Constraint factors := fun block =>
  (program.gates block).constraint_of_rows factors
    ((program.assembly.products_iff factors).mp products block)
    (program.assembly.source_pass_caps_of_caps factors caps block)

/-- The compiled menu has supported endpoint settings and admissible reports. -/
theorem law_admissible : program.law.Admissible :=
  program.assembly.law_admissible

/-- Every fitting full finite hidden DAG on the compiled projection
satisfies all gate relations simultaneously at its recovered rates. -/
theorem fitted_constraints
    {projection : FiniteLatentProjection (MenuNative.signature program.defaultMenu count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature program.defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph program.defaultMenu count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference program.defaultMenu program.law).probVal event)) :
    ∀ block, (program.gates block).Constraint
      (MenuNative.nativeResponseParities program.defaultMenu native projected) := by
  let allocation := MenuNative.nativeAllocation program.defaultMenu native projected
    program.assembly.law_admissible fit
  intro block
  exact (program.gates block).constraint_of_rows allocation.factors
    (program.assembly.fitted_products native projected fit block)
    (program.assembly.source_pass_caps allocation block)

/-- Build a complete fit from a factor bank satisfying all the local
quota conditions. The work is done once per compiled row. -/
def allocation (factors : Fin count → FiniteProbRecord Bool)
    (routed : ∀ block, (program.gates block).Routable factors) : MenuAllocation program.law :=
  program.assembly.allocate factors (fun block row => (program.gates block).localRow factors (routed block) row)

theorem allocation_fits (factors : Fin count → FiniteProbRecord Bool)
    (routed : ∀ block, (program.gates block).Routable factors)
    (event : Event (MenuNative.signature program.defaultMenu count).Assignment) :
    ((MenuNative.model program.defaultMenu (program.allocation factors routed)).observationalValue event).Equiv
      ((MenuNative.reference program.defaultMenu program.law).probVal event) :=
  MenuNative.model_fits program.defaultMenu (program.allocation factors routed) event

end ArithmeticMenu
end Thesis.Causality.ResponseParityMeasurement
