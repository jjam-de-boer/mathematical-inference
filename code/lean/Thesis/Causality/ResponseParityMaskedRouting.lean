import Thesis.Causality.ResponseParityMenu
import Thesis.Causality.ResponseParityCommonScale
import Thesis.Probability.FiniteProductResponse
import Thesis.Probability.FiniteProductSplicing

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

/-!
# Realize a local routing in a larger independent panel

Each local arm is assigned a distinct panel arm. An honest local joint
law can therefore determine the tested parities and report label without
altering the product law of the whole panel. The remaining parities
come from an independent background draw. The same constructor handles
different tested subsets and arities for different menu entries.
-/

/-- A row's ordered list of distinct tested arms. -/
structure TestedArms (arity count : Nat) where
  index : Fin arity → Fin count
  injective : ∀ {i j}, index i = index j → i = j

namespace TestedArms

variable {arity count : Nat} (arms : TestedArms arity count)

/-- Find a panel arm's local coordinate, if it is tested in this row. -/
def lookup (arm : Fin count) : Option (Fin arity) :=
  (List.finRange arity).find? (fun i => decide (arms.index i = arm))

theorem lookup_sound {arm : Fin count} {i : Fin arity} (hit : arms.lookup arm = some i) :
    arms.index i = arm :=
  of_decide_eq_true (List.find?_some (p := fun j => decide (arms.index j = arm)) hit)

theorem lookup_index (i : Fin arity) : arms.lookup (arms.index i) = some i := by
  cases found : arms.lookup (arms.index i) with
  | none => exact False.elim ((List.find?_eq_none.mp found) i (List.mem_finRange i) (decide_eq_true rfl))
  | some selected => exact congrArg some (arms.injective (arms.lookup_sound found))

/-- The mask that the full menu uses when it checks this row. -/
def active (arm : Fin count) : Bool := (arms.lookup arm).isSome

/-- Read the tested arms in their declared local order. -/
def read (word : Word count) : Word arity := fun i => word (arms.index i)

/-- Use the local draw at tested arms and the background at every other arm. -/
def write (background : Word count) (tested : Word arity) : Word count :=
  fun arm => match arms.lookup arm with
    | none => background arm
    | some i => tested i

theorem write_index (background : Word count) (tested : Word arity) (i : Fin arity) :
    arms.write background tested (arms.index i) = tested i := by
  simp only [write, arms.lookup_index i]

private theorem write_read (background source : Word count) :
    arms.write background (arms.read source) =
      FiniteProduct.splice arms.active source background := by
  funext arm
  cases found : arms.lookup arm with
  | none => simp only [write, FiniteProduct.splice, active, found, Option.isSome_none, Bool.false_eq_true, if_false]
  | some i =>
    simp only [write, FiniteProduct.splice, active, found, Option.isSome_some, if_true, read, arms.lookup_sound found]

private def localTest (tests : Fin arity → Event Bool) (arm : Fin count) : Event Bool :=
  match arms.lookup arm with
  | none => topEvent
  | some i => tests i

private theorem read_rectangle (tests : Fin arity → Event Bool) (word : Word count) :
    FiniteProduct.rectangularEvent arity (fun _ => Bool) tests (arms.read word) =
      FiniteProduct.rectangularEvent count (fun _ => Bool) (arms.localTest tests) word := by
  apply Bool.eq_iff_iff.mpr
  rw [FiniteProduct.rectangularEvent_eq_true_iff, FiniteProduct.rectangularEvent_eq_true_iff]
  constructor
  · intro test arm
    cases found : arms.lookup arm with
    | none => simp only [localTest, found, topEvent]
    | some i => simpa only [localTest, found, read, arms.lookup_sound found] using test i
  · intro test i
    simpa only [localTest, arms.lookup_index i, read] using test (arms.index i)

/-- The product of the selected panel rates is the product over the row's
local order. Untested arms contribute the multiplicative identity. -/
theorem qProduct_tested (rates : Fin count → QProb) :
    (FiniteProduct.qProduct count (fun arm => if arms.active arm then rates arm else QProb.one)).Equiv
      (FiniteProduct.qProduct arity (fun i => rates (arms.index i))) := by
  let value := fun i => rates (arms.index i)
  let entry := fun arm i => if arm = arms.index i then value i else QProb.one
  have row (arm : Fin count) :
      (if arms.active arm then rates arm else QProb.one).Equiv (FiniteProduct.qProduct arity (entry arm)) := by
    cases found : arms.lookup arm with
    | none =>
      have entries : entry arm = fun _ => QProb.one := by
        funext i
        have absent : arm ≠ arms.index i := by
          intro equal
          rw [equal, arms.lookup_index i] at found
          cases found
        exact if_neg absent
      rw [entries]
      simpa only [active, found, Option.isSome_none, Bool.false_eq_true, if_false] using
        QProb.equiv_symm (FiniteProduct.qProduct_one arity)
    | some i =>
      have selected := arms.lookup_sound found
      have entries : entry arm = fun j => if j = i then value i else QProb.one := by
        funext j
        by_cases equal : j = i
        · subst j
          simp only [entry, selected, if_true]
        · have apart : arm ≠ arms.index j := by
            intro same
            exact equal (arms.injective (same.symm.trans selected.symm))
          simp only [entry, apart, equal, if_false]
      rw [entries]
      simpa only [active, found, Option.isSome_some, if_true, value, selected] using
        QProb.equiv_symm (FiniteProduct.qProduct_singleton arity i (value i))
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr count row) ?_
  refine QProb.equiv_trans (FiniteProduct.qProduct_exchange count arity entry) ?_
  exact FiniteProduct.qProduct_congr arity (fun i => FiniteProduct.qProduct_singleton count (arms.index i) (value i))

private theorem qProduct_localTest (factors : Fin count → FiniteProbRecord Bool) (tests : Fin arity → Event Bool) :
    (FiniteProduct.qProduct count (fun arm => (factors arm).probVal (arms.localTest tests arm))).Equiv
      (FiniteProduct.qProduct arity (fun i => (factors (arms.index i)).probVal (tests i))) := by
  let rates := fun arm => (factors arm).probVal (arms.localTest tests arm)
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr count (right := fun arm =>
    if arms.active arm then rates arm else QProb.one) (fun arm => ?_)) ?_
  · cases found : arms.lookup arm with
    | none => simpa only [localTest, active, found, Option.isSome_none, Bool.false_eq_true, if_false] using
        (factors arm).normalization
    | some i => simp only [active, found, Option.isSome_some, if_true, rates]; exact QProb.equiv_refl _
  · refine QProb.equiv_trans (arms.qProduct_tested rates) (FiniteProduct.qProduct_congr arity (fun i => ?_))
    simp only [rates, localTest, arms.lookup_index i]
    exact QProb.equiv_refl _

private def panel (factors : Fin count → FiniteProbRecord Bool) : FiniteProbRecord (Word count) :=
  FiniteProduct.record count (fun _ => Bool) factors

private theorem bool_complete (value : Bool) : value ∈ [false, true] := by cases value <;> decide

/-- The selected coordinates of a full independent draw have their
actual product law, in the order of the supplied embedding. -/
theorem read_probVal (factors : Fin count → FiniteProbRecord Bool) (event : Event (Word arity)) :
    (((FiniteProduct.record count (fun _ => Bool) factors).map arms.read).probVal event).Equiv
      ((FiniteProduct.record arity (fun _ => Bool) (fun i => factors (arms.index i))).probVal event) := by
  apply FiniteProduct.probVal_extensional_of_rectangles _ _ (fun _ => [false, true])
    (fun _ => bool_complete) (fun _ => inferInstance) _ event
  intro tests
  refine QProb.equiv_trans ((panel factors).map_probVal arms.read _) ?_
  refine QProb.equiv_trans ((panel factors).probVal_congr _ _ (arms.read_rectangle tests)) ?_
  refine QProb.equiv_trans (FiniteProduct.record_rectangular_probVal count (fun _ => Bool) factors _) ?_
  refine QProb.equiv_trans (arms.qProduct_localTest factors tests) ?_
  exact QProb.equiv_symm (FiniteProduct.record_rectangular_probVal arity (fun _ => Bool)
    (fun i => factors (arms.index i)) tests)

/-- Translate a local failure label to its panel arm. An all-pass
label has no arm to translate. -/
def reportRoute (route : Route arity) : Route count := route.map arms.index

/-- The transported failure labels are always active in the panel. -/
theorem relabel_admitted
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

/-- Relabelling cannot change the all-pass probability. -/
theorem relabel_all_pass
    (reports : FiniteProbRecord (Route arity)) :
    (((reports.map arms.reportRoute).probVal Option.isNone)).Equiv (reports.probVal Option.isNone) := by
  refine QProb.equiv_trans (reports.map_probVal arms.reportRoute Option.isNone) ?_
  exact reports.probVal_congr _ _ (fun route => by cases route <;> rfl)

/-- Relabelling preserves the event that the report avoids a designated
local failure label. Distinct local arms map to distinct panel arms. -/
theorem relabel_avoids (reports : FiniteProbRecord (Route arity)) (i : Fin arity) :
    (((reports.map arms.reportRoute).probVal (fun route => !(singletonEvent (some (arms.index i)) route)))).Equiv
      (reports.probVal (fun route => !(singletonEvent (some i) route))) := by
  refine QProb.equiv_trans (reports.map_probVal arms.reportRoute _) ?_
  apply reports.probVal_congr
  intro route
  congr 1
  cases route with
  | none => rfl
  | some j =>
    apply Bool.eq_iff_iff.mpr
    simp only [TestedArms.reportRoute, Option.map_some, singletonEvent, decide_eq_true_eq, Option.some.injEq]
    exact ⟨arms.injective, congrArg arms.index⟩

private def liftRead (pair : Word count × (Word arity × Route arity)) : Word count × Route count :=
  (arms.write pair.1 pair.2.1, arms.reportRoute pair.2.2)

/-- Replace the tested parities of an independent background by the
local routed profile and translate the local report label. -/
def lift (factors : Fin count → FiniteProbRecord Bool) (routing : FiniteProbRecord (Word arity × Route arity)) :
    FiniteProbRecord (Word count × Route count) :=
  ((panel factors).product routing).map arms.liftRead

theorem lift_parity (factors : Fin count → FiniteProbRecord Bool)
    (routing : FiniteProbRecord (Word arity × Route arity))
    (parityMatches : ∀ event, ((routing.map Prod.fst).probVal event).Equiv
      ((FiniteProduct.record arity (fun _ => Bool) (fun i => factors (arms.index i))).probVal event))
    (event : Event (Word count)) :
    (((arms.lift factors routing).map Prod.fst).probVal event).Equiv
      ((FiniteProduct.record count (fun _ => Bool) factors).probVal event) := by
  let full := panel factors
  let test : Event (Word count × Word arity) := fun pair => event (arms.write pair.1 pair.2)
  unfold lift
  rw [map_comp]
  refine QProb.equiv_trans ((full.product routing).map_probVal _ event) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (full.product_map_right_probVal routing Prod.fst test)) ?_
  refine QProb.equiv_trans (full.product_probVal_equiv_of_slices (routing.map Prod.fst)
    (full.map arms.read) test test (fun background => ?_)) ?_
  · exact QProb.equiv_trans (parityMatches _) (QProb.equiv_symm (arms.read_probVal factors _))
  · refine QProb.equiv_trans (full.product_map_right_probVal full arms.read test) ?_
    refine QProb.equiv_trans (full.product_swap_probVal full _) ?_
    refine QProb.equiv_trans ((full.product full).probVal_congr _
      (fun pair => event (FiniteProduct.splice arms.active pair.1 pair.2))
      (fun pair => congrArg event (arms.write_read pair.2 pair.1))) ?_
    refine QProb.equiv_trans (QProb.equiv_symm ((full.product full).map_probVal _ event)) ?_
    exact FiniteProduct.splicedRecord_probVal full factors
      (FiniteProduct.record_rectangular_probVal count (fun _ => Bool) factors)
      (fun _ => [false, true]) (fun _ => bool_complete) (fun _ => inferInstance) arms.active event

theorem lift_report (factors : Fin count → FiniteProbRecord Bool)
    (routing : FiniteProbRecord (Word arity × Route arity)) (event : Event (Route count)) :
    (((arms.lift factors routing).map Prod.snd).probVal event).Equiv
      ((routing.map (fun pair => arms.reportRoute pair.2)).probVal event) := by
  let full := panel factors
  let reportEvent : Event (Word arity × Route arity) := fun pair => event (arms.reportRoute pair.2)
  unfold lift
  rw [map_comp]
  refine QProb.equiv_trans ((full.product routing).map_probVal _ event) ?_
  refine QProb.equiv_trans (full.product_probVal routing topEvent reportEvent) ?_
  refine QProb.equiv_trans (QProb.mul_congr full.normalization (QProb.equiv_refl _)) ?_
  exact QProb.equiv_trans (QProb.one_mul _) (QProb.equiv_symm (routing.map_probVal _ event))

private theorem write_honest (demand background : Word count) (profile : Word arity) (route : Route arity)
    (honest : route.HonestOn (fun _ => true) (arms.read demand) profile) :
    (arms.reportRoute route).HonestOn arms.active demand (arms.write background profile) := by
  cases route with
  | none =>
    intro arm enabled
    cases found : arms.lookup arm with
    | none =>
      change (arms.lookup arm).isSome = true at enabled
      rw [found] at enabled
      cases enabled
    | some i =>
      have named := arms.lookup_sound found
      rw [← named, arms.write_index]
      exact honest i rfl
  | some i =>
    change arms.active (arms.index i) = true ∧
      arms.write background profile (arms.index i) = !demand (arms.index i)
    simp only [active, arms.lookup_index, Option.isSome_some, arms.write_index, true_and]
    exact honest.2

theorem lift_honest (factors : Fin count → FiniteProbRecord Bool) (demand : Word count)
    (routing : FiniteProbRecord (Word arity × Route arity))
    (honest : ∀ atom, atom ∈ routing.atoms → 0 < atom.2 →
      atom.1.2.HonestOn (fun _ => true) (arms.read demand) atom.1.1)
    (atom : (Word count × Route count) × Nat) (listed : atom ∈ (arms.lift factors routing).atoms)
    (positive : 0 < atom.2) : atom.1.2.HonestOn arms.active demand atom.1.1 := by
  obtain ⟨paired, pairListed, rfl⟩ := List.mem_map.mp listed
  change paired ∈ weightedCartesian (panel factors).atoms routing.atoms at pairListed
  obtain ⟨background, _, contribution⟩ := List.mem_flatMap.mp pairListed
  obtain ⟨localAtom, localListed, rfl⟩ := List.mem_map.mp contribution
  exact arms.write_honest demand background.1 localAtom.1.1 localAtom.1.2
    (honest localAtom localListed (Nat.pos_of_mul_pos_left positive))

end TestedArms

/-- A row can use any finite selection of tested arms. Its local
routing must implement the advertised law after report-label transport. -/
structure LocalMenuRouting {count : Nat} (factors : Fin count → FiniteProbRecord Bool)
    (active demand : Word count) (reports : FiniteProbRecord (Route count)) where
  arity : Nat
  arms : TestedArms arity count
  mask_eq : arms.active = active
  routing : FiniteProbRecord (Word arity × Route arity)
  parity : ∀ event, ((routing.map Prod.fst).probVal event).Equiv
    ((FiniteProduct.record arity (fun _ => Bool) (fun i => factors (arms.index i))).probVal event)
  report : ∀ event, ((routing.map (fun pair => arms.reportRoute pair.2)).probVal event).Equiv
    (reports.probVal event)
  honest : ∀ atom, atom ∈ routing.atoms → 0 < atom.2 →
    atom.1.2.HonestOn (fun _ => true) (arms.read demand) atom.1.1

/-- Package a local joint law with its two marginal proofs and the
honesty proof. Both the advertised labels and the witness labels are
transported by the same arm embedding. -/
def LocalMenuRouting.ofRoutedLaw {arity count : Nat} (factors : Fin count → FiniteProbRecord Bool)
    (arms : TestedArms arity count) (demand : Word count) (reports : FiniteProbRecord (Route arity))
    (routing : FiniteProbRecord (Word arity × Route arity))
    (parity : ∀ event, ((routing.map Prod.fst).probVal event).Equiv
      ((FiniteProduct.record arity (fun _ => Bool) (fun i => factors (arms.index i))).probVal event))
    (report : ∀ event, ((routing.map Prod.snd).probVal event).Equiv (reports.probVal event))
    (honest : ∀ atom, atom ∈ routing.atoms → 0 < atom.2 →
      atom.1.2.HonestOn (fun _ => true) (arms.read demand) atom.1.1) :
    LocalMenuRouting factors arms.active demand (reports.map arms.reportRoute) where
  arity := arity
  arms := arms
  mask_eq := rfl
  routing := routing
  parity := parity
  report := by
    intro event
    rw [← map_comp]
    refine QProb.equiv_trans ((routing.map Prod.snd).map_probVal arms.reportRoute event) ?_
    refine QProb.equiv_trans (report _) ?_
    exact QProb.equiv_symm (reports.map_probVal arms.reportRoute event)
  honest := honest

/-- Use a common-scale three-arm routing as a local row with an
arbitrary embedding into the panel. -/
def LocalMenuRouting.ofThreeArmCuts {count : Nat} (factors : Fin count → FiniteProbRecord Bool)
    (arms : TestedArms 3 count) (demand : Word count) (reports : FiniteProbRecord (Route 3))
    (cuts : ThreeFailureCuts
      (ThreeArmProduct.commonFailureCells (fun i => factors (arms.index i)) (arms.read demand) reports)
      (ThreeArmProduct.commonFailureLabels (fun i => factors (arms.index i)) reports)) :
    LocalMenuRouting factors arms.active demand (reports.map arms.reportRoute) :=
  LocalMenuRouting.ofRoutedLaw factors arms demand reports
    (ThreeArmProduct.allocateReport (fun i => factors (arms.index i)) (arms.read demand) reports cuts)
    (ThreeArmProduct.allocateReport_parity _ _ reports cuts)
    (ThreeArmProduct.allocateReport_report _ _ reports cuts)
    (fun atom listed _ => ThreeArmProduct.allocateReport_honest _ _ reports cuts atom listed)

/-- Independently lift each local row against the same panel factors.
The row arities and tested subsets can vary across the menu. -/
def MenuAllocation.ofLocalRows {count menus : Nat} {law : MenuLaw count menus}
    (factors : Fin count → FiniteProbRecord Bool)
    (rows : ∀ menu, LocalMenuRouting factors (law.active menu) (law.demand menu) (law.reports menu)) :
    MenuAllocation law where
  factors := factors
  routing := fun menu => (rows menu).arms.lift factors (rows menu).routing
  parityMarginal := fun menu event =>
    QProb.equiv_symm ((rows menu).arms.lift_parity factors (rows menu).routing (rows menu).parity event)
  reportMarginal := fun menu event =>
    QProb.equiv_trans ((rows menu).arms.lift_report factors (rows menu).routing event) ((rows menu).report event)
  honest := fun menu atom listed positive =>
    (rows menu).mask_eq ▸ (rows menu).arms.lift_honest factors (law.demand menu)
      (rows menu).routing (rows menu).honest atom listed positive

/-- An active passing arm cannot be named by an honest failure report.
Thus the advertised probability of avoiding its failure label bounds
that arm's pass rate. Zero-weight atoms impose no restriction. -/
theorem MenuAllocation.pass_le_avoids {menus count : Nat} {law : MenuLaw count menus}
    (allocation : MenuAllocation law) (menu : Fin menus) (arm : Fin count) :
    ((allocation.factors arm).probVal (singletonEvent (law.demand menu arm))).LE
      ((law.reports menu).probVal (fun route => !(singletonEvent (some arm) route))) := by
  let row := allocation.routing menu
  let passing : Event (Word count) := fun word => singletonEvent (law.demand menu arm) (word arm)
  let avoids : Event (Route count) := fun route => !(singletonEvent (some arm) route)
  have both : (row.probVal (fun pair => passing pair.1)).Equiv
      (row.probVal (fun pair => passing pair.1 && avoids pair.2)) := by
    apply probVal_congr_on_atoms
    intro pair weight listed positive
    cases checked : passing pair.1
    · simp only [Bool.false_and]
    · have kept : avoids pair.2 = true := by
        cases selected : singletonEvent (some arm) pair.2 with
        | false => simp only [avoids, selected, Bool.not_false]
        | true =>
          have named : pair.2 = some arm := of_decide_eq_true selected
          have valid := allocation.honest menu (pair, weight) listed positive
          change pair.2.HonestOn _ _ pair.1 at valid
          rw [named] at valid
          have pass : pair.1 arm = law.demand menu arm := of_decide_eq_true checked
          have fail : pair.1 arm = !(law.demand menu arm) := valid.2
          have incompatible := pass.symm.trans fail
          have different (bit : Bool) : bit ≠ !bit := by cases bit <;> decide
          exact False.elim (different _ incompatible)
      simp only [kept, Bool.true_and]
  have bounded : (row.probVal (fun pair => passing pair.1 && avoids pair.2)).LE
      (row.probVal (fun pair => avoids pair.2)) := by
    apply Nat.mul_le_mul_right
    exact eventMass_mono _ _ _ (fun pair selected => (Bool.and_eq_true_iff.mp selected).2)
  have product := QProb.equiv_trans
    (QProb.equiv_symm (FiniteProduct.record_coordinate_probVal count Bool allocation.factors arm _))
    (QProb.equiv_trans (allocation.parityMarginal menu passing) (row.map_probVal Prod.fst passing))
  have report := QProb.equiv_trans (QProb.equiv_symm (row.map_probVal Prod.snd avoids))
    (allocation.reportMarginal menu avoids)
  exact QProb.le_congr (QProb.equiv_symm (QProb.equiv_trans product both)) report bounded

end Thesis.Causality.ResponseParityMeasurement
