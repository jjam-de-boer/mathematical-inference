import Thesis.CausalTransport.ResponseParityAddition
import Thesis.CausalTransport.ResponseParityRateScaling
import Thesis.CausalTransport.ResponseParityRateConstant

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord QualitativeTies

/-!
# Put separately specified rows in one observed menu

The supplied table locates each source row in the combined selector
alphabet. A source may have a different number of rows from its
neighbours. Reordering or repeating rows is harmless as long as
every source row occurs. The combined experiment supports every row
and both input levels, and retains each selected row's advertised
reports and tests.
-/

structure MenuAssembly (count blocks menus : Nat) where
  defaultMenu : Fin menus
  width : Fin blocks → Nat
  source : (block : Fin blocks) → MenuLaw count (width block)
  admissible : ∀ block, (source block).Admissible
  rowAt : Fin menus → (Σ block, Fin (width block))
  covers : ∀ block row, ∃ i, rowAt i = ⟨block, row⟩

namespace MenuAssembly

variable {count blocks menus : Nat} (assembly : MenuAssembly count blocks menus)

def law : MenuLaw count menus where
  selector := MenuLaw.uniformSelector assembly.defaultMenu
  settings := MenuLaw.endpointSettings count
  active := fun i => (assembly.source (assembly.rowAt i).1).active (assembly.rowAt i).2
  demand := fun i => (assembly.source (assembly.rowAt i).1).demand (assembly.rowAt i).2
  reports := fun i => (assembly.source (assembly.rowAt i).1).reports (assembly.rowAt i).2

theorem law_admissible : assembly.law.Admissible where
  menuPositive := MenuLaw.uniformSelector_positive assembly.defaultMenu
  levels := fun _ arm _ bit => MenuLaw.endpointSettings_positive arm bit
  reportsAdmitted := fun i => (assembly.admissible (assembly.rowAt i).1).reportsAdmitted (assembly.rowAt i).2

/-- All source blocks retain their product equations, with one and
the same factor bank. -/
theorem products_iff (factors : Fin count → FiniteProbRecord Bool) :
    assembly.law.ProductEquations factors ↔
      ∀ block, (assembly.source block).ProductEquations factors := by
  constructor
  · intro rows block row
    obtain ⟨i, placed⟩ := assembly.covers block row
    let equation := fun place : (Σ block, Fin (assembly.width block)) =>
      let source := assembly.source place.1
      ((source.reports place.2).probVal Option.isNone).Equiv
        (FiniteProduct.qProduct count (fun arm =>
          if source.active place.2 arm then (factors arm).probVal (singletonEvent (source.demand place.2 arm))
          else QProb.one))
    have holds : equation (assembly.rowAt i) := rows i
    change equation ⟨block, row⟩
    exact placed ▸ holds
  · intro rows i
    exact rows (assembly.rowAt i).1 (assembly.rowAt i).2

theorem fitted_products
    {projection : FiniteLatentProjection (MenuNative.signature assembly.defaultMenu count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature assembly.defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph assembly.defaultMenu count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference assembly.defaultMenu assembly.law).probVal event)) :
    ∀ block, (assembly.source block).ProductEquations
      (MenuNative.nativeResponseParities assembly.defaultMenu native projected) :=
  (assembly.products_iff _).mp
    (MenuNative.fitted_menu_products assembly.defaultMenu native projected assembly.law_admissible fit)

/-- Local routing witnesses over a common bank assemble without
changing any factor, even at an arm used by several blocks. -/
def allocate (factors : Fin count → FiniteProbRecord Bool)
    (rows : ∀ block (row : Fin (assembly.width block)),
      LocalMenuRouting factors ((assembly.source block).active row)
        ((assembly.source block).demand row) ((assembly.source block).reports row)) :
    MenuAllocation assembly.law :=
  MenuAllocation.ofLocalRows factors (fun i => rows (assembly.rowAt i).1 (assembly.rowAt i).2)

end MenuAssembly

/-!
## Arithmetic gates on the shared panel

Every primitive keeps its existing necessary equation and its
constructive routing conditions. The compiler joins their finite
report menus. Thus any fitted full hidden DAG must satisfy all gate
equations simultaneously, and one shared bank of routable factors
constructs a full fit.
-/

inductive ArithmeticGate (count : Nat)
  | multiply (layout : MultiplicationGate.Layout count) (pass : BoundedRate) (positive : 0 < pass.val.num)
  | add (layout : AdditionGate.Layout count)
  | scale (layout : RateScaling.Layout count) (calibration : RateScaling.Calibration)
  | constant (arm : Fin count) (pass : BoundedRate)

namespace ArithmeticGate

variable {count : Nat}

def width : ArithmeticGate count → Nat
  | .multiply .. | .scale .. => 2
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

theorem admissible (gate : ArithmeticGate count) : gate.law.Admissible := by
  cases gate with
  | multiply layout pass _ => exact MultiplicationGate.admissible layout pass
  | add layout => exact AdditionGate.admissible layout
  | scale layout calibration => exact (RateScaling.menu layout calibration).admissible
  | constant arm pass => exact RateConstant.admissible arm pass

/-- The arithmetic equation enforced at the gates' shared arm rates. -/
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

theorem constraint_of_products (gate : ArithmeticGate count) (factors : Fin count → FiniteProbRecord Bool)
    (products : gate.law.ProductEquations factors) : gate.Constraint factors := by
  cases gate with
  | multiply layout pass positive => exact MultiplicationGate.multiplication_of_products layout pass positive factors products
  | add layout => exact AdditionGate.addition_of_products layout factors products
  | scale layout calibration => exact RateScaling.cross_of_products layout calibration factors products
  | constant arm pass => exact RateConstant.eq_of_products arm pass factors products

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
      (MenuNative.nativeResponseParities program.defaultMenu native projected) :=
  fun block => (program.gates block).constraint_of_products _
    (program.assembly.fitted_products native projected fit block)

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
