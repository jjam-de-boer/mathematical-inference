import Thesis.Causality.ResponseParityReplay
import Thesis.Probability.FiniteConditionalTable
import Thesis.Probability.FiniteProductReindex

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

variable {count menus : Nat}

/-!
# Replay a shared menu using independent response rates

Each measurement can route the same parity profile differently. One
private noise source contains conditional routing tables for the whole
menu, while parity and sign sources are shared across the menu. Thus
selecting another measurement changes the reporter's readout without
changing the response mechanisms or their rates.
-/

def wordWitness (count : Nat) : FiniteWitness (Word count) := by
  letI : DecidableEq (Word count) := FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)
  let words := FiniteProduct.enumeration count (fun _ => Bool) (fun _ => [false, true])
  have complete : ∀ value : Bool, value ∈ [false, true] := by decide
  exact FiniteWitness.ofList (deduplicate words)
    (fun word => (mem_deduplicate _ _).mpr (FiniteProduct.enumeration_complete _ _ _ (fun _ => complete) word))
    (deduplicate_nodup words)

def routeWitness (count : Nat) : FiniteWitness (Route count) := by
  let values : List (Route count) := none :: (List.finRange count).map some
  have complete (route : Route count) : route ∈ values := by
    cases route with
    | none => exact List.mem_cons_self
    | some i => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  exact FiniteWitness.ofList (deduplicate values)
    (fun value => (mem_deduplicate _ _).mpr (complete value)) (deduplicate_nodup values)

/-- Public law of each advertised measurement. The menu and individual
input settings are sampled independently of this report table. -/
structure MenuLaw (count menus : Nat) where
  selector : FiniteProbRecord (Fin menus)
  settings : FiniteProbRecord (Word count)
  active : Fin menus → Word count
  demand : Fin menus → Word count
  reports : Fin menus → FiniteProbRecord (Route count)

/-- Private allocations for one shared bank of independent response
parities. Each allocation recovers the same parity marginal, even if
its routing correlations and zero cells differ. -/
structure MenuAllocation (law : MenuLaw count menus) where
  factors : Fin count → FiniteProbRecord Bool
  routing : Fin menus → FiniteProbRecord (Word count × Route count)
  parityMarginal : ∀ menu event,
    ((FiniteProduct.record count (fun _ => Bool) factors).probVal event).Equiv
      (((routing menu).map Prod.fst).probVal event)
  reportMarginal : ∀ menu event, (((routing menu).map Prod.snd).probVal event).Equiv
    ((law.reports menu).probVal event)
  honest : ∀ menu atom, atom ∈ (routing menu).atoms → 0 < atom.2 → atom.1.2.HonestOn (law.active menu) (law.demand menu) atom.1.1

abbrev RoutingTable (count : Nat) := FiniteFunctionTable.Table (wordWitness count) (Route count)
abbrev MenuNoise (count menus : Nat) := Fin menus → RoutingTable count
abbrev MenuObservation (count menus : Nat) := (Fin menus × Word count) × Observation count

abbrev MenuContext (count menus : Nat) := Fin menus × Word count

def contextDecidableEq (count menus : Nat) : DecidableEq (MenuContext count menus) := by
  letI : DecidableEq (Word count) := (wordWitness count).decidableEq
  infer_instance

/-- An event restricted to a single public context evaluates one fixed
row against the independent source record. No conditioning or positivity
is needed for the unnormalized joint identity. -/
theorem product_probVal_at_context [DecidableEq Context]
    (contexts : FiniteProbRecord Context) (unit : FiniteProbRecord Ω)
    (read : Context → Ω → Ω') (selected : Context) (event : Event Ω') :
    ((contexts.product unit).probVal
      (fun pair => singletonEvent selected pair.1 && event (read pair.1 pair.2))).Equiv
      (QProb.mul (contexts.probVal (singletonEvent selected)) (unit.probVal (fun value => event (read selected value)))) := by
  refine QProb.equiv_trans ((contexts.product unit).probVal_congr _
    (fun pair => singletonEvent selected pair.1 && event (read selected pair.2)) (fun pair => ?_)) ?_
  · change (singletonEvent selected pair.1 && event (read pair.1 pair.2)) =
      (singletonEvent selected pair.1 && event (read selected pair.2))
    by_cases inside : pair.1 = selected
    · rw [inside]
    · have off : singletonEvent selected pair.1 = false := decide_eq_false inside
      rw [off, Bool.false_and, Bool.false_and]
  · exact contexts.product_probVal unit (singletonEvent selected) (fun value => event (read selected value))

namespace MenuLaw

def context (law : MenuLaw count menus) : FiniteProbRecord (Fin menus × Word count) :=
  law.selector.product law.settings

def reportTable (law : MenuLaw count menus) : FiniteProbRecord (Fin menus → Route count) :=
  FiniteProduct.record menus (fun _ => Route count) law.reports

def referenceRead (law : MenuLaw count menus)
    (unit : (Fin menus × Word count) × ((Fin menus → Route count) × Word count)) : MenuObservation count menus :=
  let menu := unit.1.1
  let setting := unit.1.2
  (unit.1, referenceViewOn (law.active menu) (law.demand menu) setting (unit.2.1 menu, unit.2.2))

/-- The complete compiled law includes the observed menu choice,
the settings, every response and the reporter's certificate. -/
def reference (law : MenuLaw count menus) : FiniteProbRecord (MenuObservation count menus) :=
  (law.context.product (law.reportTable.product (fairSigns count))).map law.referenceRead

/-- The conditions on the compiled law used by the converse. Each
selected coordinate must occur at both input levels, but the settings
may be correlated and some complete setting words may be null. -/
structure Admissible (law : MenuLaw count menus) : Prop where
  menuPositive : ∀ menu, law.selector.EventPositive (singletonEvent menu)
  levels : ∀ menu i, law.active menu i = true → ∀ value,
    law.settings.EventPositive (fun setting => setting i == value)
  reportsAdmitted : ∀ menu,
    ((law.reports menu).probVal (fun route => !route.admitted (law.active menu))).num = 0

/-- All row-local all-pass equations over one common factor bank.
This relation can be transported between menus that share the same rows. -/
def ProductEquations (law : MenuLaw count menus) (factors : Fin count → FiniteProbRecord Bool) : Prop :=
  ∀ menu, ((law.reports menu).probVal Option.isNone).Equiv
    (FiniteProduct.qProduct count (fun i =>
      if law.active menu i then (factors i).probVal (singletonEvent (law.demand menu i)) else QProb.one))

/-- The uniform selector uses one ticket per declared row. -/
def uniformSelector (defaultMenu : Fin menus) : FiniteProbRecord (Fin menus) where
  atoms := (List.finRange menus).map (fun menu => (menu, 1))
  den := menus
  den_pos := Nat.zero_lt_of_lt defaultMenu.isLt
  total_mass := by
    have unit_total (values : List (Fin menus)) :
        totalMass (values.map (fun v => (v, 1))) = values.length := by
      induction values with
      | nil => rfl
      | cons _ rest ih => simp only [List.map_cons, List.length_cons, totalMass, ih, Nat.add_comm]
    exact (unit_total (List.finRange menus)).trans List.length_finRange

theorem uniformSelector_positive (defaultMenu menu : Fin menus) :
    (uniformSelector defaultMenu).EventPositive (singletonEvent menu) := by
  apply (eventMass_pos_iff_exists_atom _ _).mpr
  exact ⟨(menu, 1), List.mem_map.mpr ⟨menu, List.mem_finRange menu, rfl⟩, Nat.zero_lt_one,
    decide_eq_true rfl⟩

/-- Two joint settings support both levels of every arm. -/
def endpointSettings (count : Nat) : FiniteProbRecord (Word count) :=
  ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩

theorem endpointSettings_positive (arm : Fin count) (bit : Bool) :
    (endpointSettings count).EventPositive (fun setting => setting arm == bit) := by
  cases bit <;> change 0 < 1 <;> decide

def row (law : MenuLaw count menus) (selected : MenuContext count menus) : FiniteProbRecord (Observation count) :=
  referenceRowOn (law.reports selected.1) (law.active selected.1) (law.demand selected.1) selected.2

theorem reference_slice (law : MenuLaw count menus) (selected : MenuContext count menus)
    (event : Event (Observation count)) :
    letI := contextDecidableEq count menus
    (law.reference.probVal (fun view => singletonEvent selected view.1 && event view.2)).Equiv
      (QProb.mul (law.context.probVal (singletonEvent selected)) ((law.row selected).probVal event)) := by
  letI := contextDecidableEq count menus
  let inner := law.reportTable.product (fairSigns count)
  let read := fun (context : MenuContext count menus) (value : (Fin menus → Route count) × Word count) =>
    (law.referenceRead (context, value)).2
  refine QProb.equiv_trans ((law.context.product inner).map_probVal law.referenceRead _) ?_
  refine QProb.equiv_trans (product_probVal_at_context law.context inner read selected event) ?_
  apply QProb.mul_congr (QProb.equiv_refl _)
  let view := referenceViewOn (law.active selected.1) (law.demand selected.1) selected.2
  refine QProb.equiv_trans ?_ (QProb.equiv_symm
    (((law.reports selected.1).product (fairSigns count)).map_probVal view event))
  refine QProb.equiv_trans (law.reportTable.product_swap_probVal (fairSigns count) _) ?_
  refine QProb.equiv_trans ((fairSigns count).product_probVal_equiv_of_slices law.reportTable
    (law.reports selected.1) (fun pair => event (view (pair.2 selected.1, pair.1)))
    (fun pair => event (view (pair.2, pair.1))) (fun signs => ?_)) ?_
  · exact FiniteProduct.record_coordinate_probVal menus (Route count) law.reports selected.1
      (fun label => event (view (label, signs)))
  · exact QProb.equiv_symm ((law.reports selected.1).product_swap_probVal (fairSigns count) _)

end MenuLaw

namespace MenuAllocation

variable {law : MenuLaw count menus} (allocation : MenuAllocation law)

def parityPrior : FiniteProbRecord (Word count) :=
  FiniteProduct.record count (fun _ => Bool) allocation.factors

def rowNoise (menu : Fin menus) : FiniteProbRecord (RoutingTable count) := by
  letI : DecidableEq (Word count) := (wordWitness count).decidableEq
  exact FiniteConditionalTable.noise (wordWitness count)
    (FiniteConditionalTable.conditionalRow (allocation.routing menu) none)

def noise : FiniteProbRecord (MenuNoise count menus) :=
  FiniteProduct.record menus (fun _ => RoutingTable count) allocation.rowNoise

def select (menu : Fin menus) (table : MenuNoise count menus) (parity : Word count) : Route count :=
  FiniteFunctionTable.lookup (wordWitness count) (table menu) parity

/-- Reading one row of the independent private noise gives exactly
the desired allocation on parity profiles and report labels. -/
theorem routed_probVal (menu : Fin menus) (event : Event (Word count × Route count)) :
    ((allocation.parityPrior.product allocation.noise).probVal
        (fun unit => event (unit.1, select menu unit.2 unit.1))).Equiv
      ((allocation.routing menu).probVal event) := by
  letI : DecidableEq (Word count) := (wordWitness count).decidableEq
  letI : DecidableEq (Route count) := (routeWitness count).decidableEq
  refine QProb.equiv_trans (allocation.parityPrior.product_probVal_equiv_of_slices
    allocation.noise (allocation.rowNoise menu) _
    (fun unit => event (unit.1, FiniteFunctionTable.lookup (wordWitness count) unit.2 unit.1)) ?_) ?_
  · intro parity
    exact FiniteProduct.record_coordinate_probVal menus (RoutingTable count) allocation.rowNoise menu
      (fun row => event (parity, FiniteFunctionTable.lookup (wordWitness count) row parity))
  · exact FiniteConditionalTable.realize (wordWitness count) (routeWitness count) (allocation.routing menu)
      allocation.parityPrior none (allocation.parityMarginal menu) event

def read (active : Fin menus → Word count)
    (unit : (Fin menus × Word count) × ((Word count × MenuNoise count menus) × Word count)) :
    MenuObservation count menus :=
  let menu := unit.1.1
  let setting := unit.1.2
  let parity := unit.2.1.1
  let signs := unit.2.2
  (unit.1, routedView (active menu) setting ((parity, select menu unit.2.1.2 parity), signs))

/-- The native-order readout for supplied independent settings and
parities. This is the joint source law later used by the SCM model. -/
def record : FiniteProbRecord (MenuObservation count menus) :=
  (law.context.product ((allocation.parityPrior.product allocation.noise).product (fairSigns count))).map (read law.active)

private theorem product_left_slices
    (left : FiniteProbRecord X) (right : FiniteProbRecord Y) (common : FiniteProbRecord A)
    (leftEvent : Event (X × A)) (rightEvent : Event (Y × A))
    (slices : ∀ unit, (left.probVal (fun value => leftEvent (value, unit))).Equiv
      (right.probVal (fun value => rightEvent (value, unit)))) :
    ((left.product common).probVal leftEvent).Equiv ((right.product common).probVal rightEvent) :=
  QProb.equiv_trans (left.product_swap_probVal common leftEvent)
    (QProb.equiv_trans (common.product_probVal_equiv_of_slices left right
      (fun pair => leftEvent (pair.2, pair.1)) (fun pair => rightEvent (pair.2, pair.1)) slices)
      (QProb.equiv_symm (right.product_swap_probVal common rightEvent)))

/-- Both models of the reporting mechanism replay the same law at
every finite menu, including correlations among all recorded fields. -/
theorem replay (event : Event (MenuObservation count menus)) :
    (allocation.record.probVal event).Equiv (law.reference.probVal event) := by
  let actual := law.context.product ((allocation.parityPrior.product allocation.noise).product (fairSigns count))
  let advertised := law.context.product (law.reportTable.product (fairSigns count))
  refine QProb.equiv_trans (actual.map_probVal (read law.active) event) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (advertised.map_probVal law.referenceRead event))
  apply law.context.product_probVal_equiv_of_slices
  intro context
  let test : Event (Observation count) := fun viewed => event (context, viewed)
  let menu := context.1
  let setting := context.2
  have route := product_left_slices (allocation.parityPrior.product allocation.noise) (allocation.routing menu)
    (fairSigns count) (fun unit => event (read law.active (context, unit)))
    (fun unit => test (routedView (law.active menu) setting unit))
    (fun signs => allocation.routed_probVal menu (fun routed =>
      test (routedView (law.active menu) setting (routed, signs))))
  refine QProb.equiv_trans route (QProb.equiv_trans
    (routedView_replay (allocation.routing menu) (law.active menu) (law.demand menu) setting (allocation.honest menu) test) ?_)
  let viewed := referenceViewOn (law.active menu) (law.demand menu) setting
  refine QProb.equiv_trans (((allocation.routing menu).map Prod.snd).product (fairSigns count) |>.map_probVal viewed test) ?_
  apply product_left_slices
  intro signs
  refine QProb.equiv_trans (allocation.reportMarginal menu (fun label => test (viewed (label, signs)))) ?_
  exact QProb.equiv_symm (FiniteProduct.record_coordinate_probVal menus (Route count) law.reports menu
    (fun label => test (viewed (label, signs))))

end MenuAllocation
end Thesis.Causality.ResponseParityMeasurement
