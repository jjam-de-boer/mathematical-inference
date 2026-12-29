import Thesis.CausalTransport.ResponseParityMenuConverse
import Thesis.Causality.ResponseParityPairQuotas

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord QualitativeTies

/-!
# A finite menu of pair-product constraints

Every row tests an ordered pair of distinct arms. Different rows can
test different arms and use different demand bits. The observed law
is compiled from the declared all-pass masses, with fixed equal
failure quotas. Its native fits must satisfy every product constraint
using a single bank of response rates. A supplied bank in the quota
range that satisfies the constraints constructs a complete native fit.
-/

structure PairedMenu (count menus : Nat) where
  defaultMenu : Fin menus
  arms : Fin menus → TestedArms 2 count
  demand : Fin menus → Word count
  pass : Fin menus → BoundedRate

namespace PairedMenu

variable {count menus : Nat} (tests : PairedMenu count menus)

private theorem unit_total {A : Type} (values : List A) :
    totalMass (values.map (fun v => (v, 1))) = values.length := by
  induction values with
  | nil => rfl
  | cons _ rest ih => simp only [List.map_cons, List.length_cons, totalMass, ih, Nat.add_comm]

private def selector : FiniteProbRecord (Fin menus) where
  atoms := (List.finRange menus).map (fun menu => (menu, 1))
  den := menus
  den_pos := Nat.zero_lt_of_lt tests.defaultMenu.isLt
  total_mass := (unit_total (List.finRange menus)).trans List.length_finRange

/-- All menu rows and both levels of every tested input are supported.
Only two joint settings are needed, all false and all true. -/
def law : MenuLaw count menus where
  selector := tests.selector
  settings := ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩
  active := fun menu => (tests.arms menu).active
  demand := tests.demand
  reports := fun menu => (EqualQuotas.pairReport (tests.pass menu)).map (tests.arms menu).reportRoute

theorem admissible : tests.law.Admissible where
  menuPositive := by
    intro menu
    apply (eventMass_pos_iff_exists_atom _ _).mpr
    exact ⟨(menu, 1), List.mem_map.mpr ⟨menu, List.mem_finRange menu, rfl⟩, Nat.zero_lt_one,
      decide_eq_true rfl⟩
  levels := by
    intro menu arm _ bit
    cases bit <;> change 0 < 1 <;> decide
  reportsAdmitted := fun menu => (tests.arms menu).relabel_admitted (EqualQuotas.pairReport (tests.pass menu))

theorem advertised_all_pass (menu : Fin menus) :
    ((tests.law.reports menu).probVal Option.isNone).Equiv (tests.pass menu).val :=
  QProb.equiv_trans ((tests.arms menu).relabel_all_pass _) (EqualQuotas.pairReport_all_pass (tests.pass menu))

/-- The probability that the specified arm passes this row's test. -/
def rate (factors : Fin count → FiniteProbRecord Bool) (menu : Fin menus) (slot : Fin 2) : QProb :=
  let arm := (tests.arms menu).index slot
  (factors arm).probVal (singletonEvent (tests.demand menu arm))

/-- All row-local equations refer to the same bank of factors. -/
def Equations (factors : Fin count → FiniteProbRecord Bool) : Prop :=
  ∀ menu, ((tests.rate factors menu 0).mul (tests.rate factors menu 1)).Equiv (tests.pass menu).val

private theorem product_eq (factors : Fin count → FiniteProbRecord Bool) (menu : Fin menus) :
    (FiniteProduct.qProduct 2 (tests.rate factors menu)).Equiv
      ((tests.rate factors menu 0).mul (tests.rate factors menu 1)) := by
  change ((tests.rate factors menu 1).mul ((tests.rate factors menu 0).mul QProb.one)).Equiv _
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _)) (QProb.mul_comm _ _)

/-- The necessary equations apply to every fitting full hidden DAG
having the declared menu projection. -/
theorem fitted_equations
    {projection : FiniteLatentProjection (MenuNative.signature tests.defaultMenu count)}
    (native : FiniteHiddenDAGSCM (MenuNative.signature tests.defaultMenu count) projection)
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (MenuNative.graph tests.defaultMenu count).bidirected i j)
    (fit : ∀ event, (native.observationalValue event).Equiv
      ((MenuNative.reference tests.defaultMenu tests.law).probVal event)) :
    tests.Equations (MenuNative.nativeResponseParities tests.defaultMenu native projected) := by
  intro menu
  let factors := MenuNative.nativeResponseParities tests.defaultMenu native projected
  let rates := fun arm => (factors arm).probVal (singletonEvent (tests.demand menu arm))
  have products := MenuNative.fitted_menu_products tests.defaultMenu native projected tests.admissible fit menu
  apply QProb.equiv_symm
  exact QProb.equiv_trans (QProb.equiv_symm (tests.advertised_all_pass menu))
    (QProb.equiv_trans products
      (QProb.equiv_trans ((tests.arms menu).qProduct_tested rates) (tests.product_eq factors menu)))

/-- Construct the witness for one row of a larger shared menu. -/
def localRow (factors : Fin count → FiniteProbRecord Bool) (menu : Fin menus)
    (equation : ((tests.rate factors menu 0).mul (tests.rate factors menu 1)).Equiv (tests.pass menu).val)
    (small : ∀ slot, (tests.rate factors menu slot).LE (EqualQuotas.passLimit false)) :
    LocalMenuRouting factors (tests.law.active menu) (tests.law.demand menu) (tests.law.reports menu) :=
  LocalMenuRouting.ofPairQuotas factors (tests.arms menu) (tests.demand menu) (tests.pass menu)
    (QProb.equiv_trans (tests.product_eq factors menu) equation) small

/-- One complete allocation works for all rows, with every factor shared. -/
def allocation (factors : Fin count → FiniteProbRecord Bool) (equations : tests.Equations factors)
    (small : ∀ menu slot, (tests.rate factors menu slot).LE (EqualQuotas.passLimit false)) :
    MenuAllocation tests.law :=
  MenuAllocation.ofLocalRows factors (fun menu => tests.localRow factors menu (equations menu) (small menu))

end PairedMenu
end Thesis.Causality.ResponseParityMeasurement
