import Thesis.CausalTransport.ResponseParityMenuConverse
import Thesis.Causality.ResponseParityMaskedRouting
import Thesis.Probability.FiniteProductSupportLaw

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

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

/-- Each arm's passing probability is at most the advertised
probability of a report that avoids its failure label. These
inequalities depend only on the demand and report laws of each row. -/
def MenuLaw.PassCaps {count menus : Nat} (law : MenuLaw count menus)
    (factors : Fin count → FiniteProbRecord Bool) : Prop :=
  ∀ menu arm, ((factors arm).probVal (singletonEvent (law.demand menu arm))).LE
      ((law.reports menu).probVal (fun route => !(singletonEvent (some arm) route)))

/-- The complete native reference support depends on the context,
the deterministic row readout, and each row's report support. -/
theorem MenuNative.reference_eventPositive_iff_of_support
    {count menus : Nat} (defaultMenu : Fin menus) (left right : MenuLaw count menus)
    (contexts : left.context = right.context)
    (active : left.active = right.active) (demand : left.demand = right.demand)
    (reports : ∀ i, (left.reports i).support = (right.reports i).support)
    (event : Event (MenuNative.signature defaultMenu count).Assignment) :
    (MenuNative.reference defaultMenu left).EventPositive event ↔
      (MenuNative.reference defaultMenu right).EventPositive event := by
  have readSame : left.referenceRead = right.referenceRead := by
    funext context
    unfold MenuLaw.referenceRead
    rw [active, demand]
  letI : DecidableEq (MenuContext count menus) := contextDecidableEq _ _
  letI : DecidableEq (Word count) := (wordWitness _).decidableEq
  letI : DecidableEq (Fin menus → Route count) :=
    FiniteProduct.assignmentDecidableEq _ _ (fun _ => inferInstance)
  have tables : left.reportTable.support = right.reportTable.support :=
    FiniteProduct.record_support_eq_of_factor_support_eq _ _ reports
  let signs := fairSigns count
  have samples : (left.context.product (left.reportTable.product signs)).support =
      (right.context.product (right.reportTable.product signs)).support :=
    product_support_eq (congrArg support contexts)
      (product_support_eq tables (show signs.support = signs.support from rfl))
  unfold MenuNative.reference
  simp only [MenuLaw.reference, map_eventPositive_iff, readSame]
  exact eventPositive_iff_of_support_eq samples _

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

/-- Honest allocations of the combined menu enforce the failure
capacities of every source row on the original shared factor bank.
Reordering or repeating a row cannot change these capacities. -/
theorem source_pass_caps_of_caps (factors : Fin count → FiniteProbRecord Bool)
    (caps : assembly.law.PassCaps factors) (block : Fin blocks) :
    (assembly.source block).PassCaps factors := by
  intro row arm
  obtain ⟨index, placed⟩ := assembly.covers block row
  let cap := fun place : (Σ block, Fin (assembly.width block)) =>
    let source := assembly.source place.1
    ((factors arm).probVal (singletonEvent (source.demand place.2 arm))).LE
      ((source.reports place.2).probVal (fun route => !(singletonEvent (some arm) route)))
  have holds : cap (assembly.rowAt index) := caps index arm
  change cap ⟨block, row⟩
  exact placed ▸ holds

theorem source_pass_caps (allocation : MenuAllocation assembly.law) (block : Fin blocks) :
    (assembly.source block).PassCaps allocation.factors :=
  assembly.source_pass_caps_of_caps allocation.factors allocation.pass_le_avoids block

/-- Local routing witnesses over a common bank assemble without
changing any factor, even at an arm used by several blocks. -/
def allocate (factors : Fin count → FiniteProbRecord Bool)
    (rows : ∀ block (row : Fin (assembly.width block)),
      LocalMenuRouting factors ((assembly.source block).active row)
        ((assembly.source block).demand row) ((assembly.source block).reports row)) :
    MenuAllocation assembly.law :=
  MenuAllocation.ofLocalRows factors (fun i => rows (assembly.rowAt i).1 (assembly.rowAt i).2)

end MenuAssembly

end Thesis.Causality.ResponseParityMeasurement
