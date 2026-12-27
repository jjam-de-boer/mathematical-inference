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
