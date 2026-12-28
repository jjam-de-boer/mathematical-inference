import Thesis.Causality.ResponseParityRouting
import Thesis.Causality.ResponseParityMeasurement
import Thesis.Probability.FiniteProductExtensional
import Thesis.Probability.FiniteRecordSlicing

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

/-!
# Realize three-coordinate routing counts as a finite record

Each pattern uses the bits of a code between zero and seven to mark
its failed coordinates. Only the all-pass code may use the all-pass
label. The other rows list precisely the failed coordinates. The
resulting probability record preserves both complete marginals.
-/

namespace ThreeFailureAllocation

private def codes : List (Fin 8) := List.finRange 8
private def arms : List (Fin 3) := List.finRange 3

private theorem codes_list : codes = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
private theorem code_cases (mask : Fin 8) :
    mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3 ∨ mask = 4 ∨ mask = 5 ∨ mask = 6 ∨ mask = 7 := by
  have exhaustive : ∀ mask : Fin 8,
      mask = 0 ∨ mask = 1 ∨ mask = 2 ∨ mask = 3 ∨ mask = 4 ∨ mask = 5 ∨ mask = 6 ∨ mask = 7 := by decide
  exact exhaustive mask

/-- Recover a parity profile from the demand and the mask of failed arms. -/
def profileOfMask (demand : Word 3) (mask : Fin 8) : Word 3 :=
  fun i => Bool.xor (demand i) (mask.val.testBit i.val)

private def tags (mask : Fin 8) : List (Route 3) :=
  if mask.val = 0 then [none] else
    (arms.filter (fun i => mask.val.testBit i.val)).map some

-- Computing these closed rows once keeps the subsequent mass proofs arithmetic.
private theorem tags_zero : tags 0 = [none] := by decide
private theorem tags_one : tags 1 = [some 0] := by decide
private theorem tags_two : tags 2 = [some 1] := by decide
private theorem tags_three : tags 3 = [some 0, some 1] := by decide
private theorem tags_four : tags 4 = [some 2] := by decide
private theorem tags_five : tags 5 = [some 0, some 2] := by decide
private theorem tags_six : tags 6 = [some 1, some 2] := by decide
private theorem tags_seven : tags 7 = [some 0, some 1, some 2] := by decide

private def profileWeight (cells : ThreeFailureMasses) (allPass : Nat) (mask : Fin 8) : Nat :=
  match mask.val with
  | 0 => allPass
  | 1 => cells.onlyFirst
  | 2 => cells.onlySecond
  | 3 => cells.firstSecond
  | 4 => cells.onlyThird
  | 5 => cells.firstThird
  | 6 => cells.secondThird
  | _ => cells.allThree

variable {cells : ThreeFailureMasses} {labels : ThreeFailureLabels}

private def flow (allocation : ThreeFailureAllocation cells labels) (allPass : Nat)
    (mask : Fin 8) (route : Route 3) : Nat :=
  match mask.val, route with
  | 0, none => allPass
  | 1, some _ => cells.onlyFirst
  | 2, some _ => cells.onlySecond
  | 3, some i => if i.val = 0 then allocation.firstFromFirstSecond
      else cells.firstSecond - allocation.firstFromFirstSecond
  | 4, some _ => cells.onlyThird
  | 5, some i => if i.val = 0 then allocation.firstFromFirstThird else cells.firstThird - allocation.firstFromFirstThird
  | 6, some i => if i.val = 1 then allocation.secondFromSecondThird
      else cells.secondThird - allocation.secondFromSecondThird
  | 7, some i => if i.val = 0 then allocation.firstFromAll
      else if i.val = 1 then allocation.secondFromAll else allocation.thirdFromAll
  | _, _ => 0

private def rowAtoms (allocation : ThreeFailureAllocation cells labels) (allPass : Nat)
    (mask : Fin 8) : List (Route 3 × Nat) :=
  (tags mask).map (fun route => (route, flow allocation allPass mask route))

private def atoms (allocation : ThreeFailureAllocation cells labels)
    (demand : Word 3) (allPass : Nat) : List ((Word 3 × Route 3) × Nat) :=
  codes.flatMap (fun mask => (allocation.rowAtoms allPass mask).map
    (fun entry => ((profileOfMask demand mask, entry.1), entry.2)))

private theorem row_total (allocation : ThreeFailureAllocation cells labels) (allPass : Nat) (mask : Fin 8) :
    totalMass (allocation.rowAtoms allPass mask) = profileWeight cells allPass mask := by
  have first := allocation.firstPairBound
  have second := allocation.secondPairBound
  have third := allocation.thirdPairBound
  have all := allocation.allSplit
  rcases code_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [rowAtoms, tags_zero, tags_one, tags_two, tags_three, tags_four, tags_five,
      tags_six, tags_seven, flow, profileWeight, totalMass] <;> omega

private def parityAtoms (cells : ThreeFailureMasses) (demand : Word 3) (allPass : Nat) :
    List (Word 3 × Nat) := codes.map (fun mask => (profileOfMask demand mask, profileWeight cells allPass mask))

private def labelAtoms (labels : ThreeFailureLabels) (allPass : Nat) : List (Route 3 × Nat) :=
  [(none, allPass), (some 0, labels.first), (some 1, labels.second), (some 2, labels.third)]

private theorem const_mass (row : List (Route 3 × Nat)) (value : Bool) :
    eventMass row (fun _ => value) = if value then totalMass row else 0 := by
  cases value
  · exact eventMass_false _
  · exact eventMass_top _

private theorem parity_mass (allocation : ThreeFailureAllocation cells labels)
    (demand : Word 3) (allPass : Nat) (event : Event (Word 3)) :
    eventMass (allocation.atoms demand allPass) (fun pair => event pair.1) =
      eventMass (parityAtoms cells demand allPass) event := by
  unfold atoms parityAtoms
  generalize codes = indices
  induction indices with
  | nil => rfl
  | cons mask rest inductionHypothesis =>
    simp only [List.flatMap_cons, eventMass_append, eventMass_map_labels, List.map_cons]
    rw [const_mass, allocation.row_total, inductionHypothesis]
    cases holds : event (profileOfMask demand mask) <;> simp [eventMass, holds]

private theorem report_mass (allocation : ThreeFailureAllocation cells labels)
    (demand : Word 3) (allPass : Nat) (event : Event (Route 3)) :
    eventMass (allocation.atoms demand allPass) (fun pair => event pair.2) =
      eventMass (labelAtoms labels allPass) event := by
  have first := allocation.firstTotal
  have second := allocation.secondTotal
  have third := allocation.thirdTotal
  simp only [atoms, codes_list, List.flatMap_cons, List.flatMap_nil, eventMass_append, eventMass_map_labels]
  cases pass : event none <;> cases left : event (some 0) <;> cases middle : event (some 1) <;>
    cases right : event (some 2) <;>
    simp [rowAtoms, tags_zero, tags_one, tags_two, tags_three, tags_four, tags_five,
      tags_six, tags_seven, flow, labelAtoms, eventMass, pass, left, middle, right] <;> omega

private theorem honest_tag (demand : Word 3) (mask : Fin 8) (route : Route 3) (listed : route ∈ tags mask) :
    route.HonestOn (fun _ => true) demand (profileOfMask demand mask) := by
  by_cases pass : mask.val = 0
  · have all : route = none := by simpa only [tags, if_pos pass, List.mem_singleton] using listed
    subst route
    intro i _
    change Bool.xor (demand i) (mask.val.testBit i.val) = demand i
    rw [pass]
    simp
  · rw [tags, if_neg pass] at listed
    obtain ⟨i, hit, rfl⟩ := List.mem_map.mp listed
    have failed := (List.mem_filter.mp hit).2
    refine ⟨rfl, ?_⟩
    change Bool.xor (demand i) (mask.val.testBit i.val) = !demand i
    rw [failed]
    cases demand i <;> rfl

private theorem parity_total (cells : ThreeFailureMasses) (demand : Word 3) (allPass : Nat) :
    totalMass (parityAtoms cells demand allPass) = allPass + cells.total := by
  simp [parityAtoms, codes_list, totalMass, profileWeight, ThreeFailureMasses.total]
  omega

/-- The expected distribution of parity profiles on the supplied scale. -/
def parityRecord (cells : ThreeFailureMasses) (demand : Word 3) (allPass : Nat)
    (positive : 0 < allPass + cells.total) : FiniteProbRecord (Word 3) :=
  ⟨parityAtoms cells demand allPass, allPass + cells.total, positive, parity_total cells demand allPass⟩

/-- The advertised report frequencies on that same scale. -/
def reportRecord (labels : ThreeFailureLabels) (allPass : Nat)
    (positive : 0 < allPass + (labels.first + labels.second + labels.third)) : FiniteProbRecord (Route 3) :=
  ⟨labelAtoms labels allPass, allPass + (labels.first + labels.second + labels.third), positive, by
    simp [labelAtoms, totalMass, Nat.add_assoc]⟩

/-- The normalized rational allocation that can be used as a menu row. -/
def record (allocation : ThreeFailureAllocation cells labels) (demand : Word 3) (allPass : Nat)
    (positive : 0 < allPass + cells.total) : FiniteProbRecord (Word 3 × Route 3) where
  atoms := allocation.atoms demand allPass
  den := allPass + cells.total
  den_pos := positive
  total_mass := by
    have mass := allocation.parity_mass demand allPass topEvent
    simpa only [topEvent, eventMass_top, parity_total] using mass

theorem parity_marginal (allocation : ThreeFailureAllocation cells labels) (demand : Word 3) (allPass : Nat)
    (positive : 0 < allPass + cells.total) (event : Event (Word 3)) :
    (((allocation.record demand allPass positive).map Prod.fst).probVal event).Equiv
      ((parityRecord cells demand allPass positive).probVal event) := by
  refine QProb.equiv_trans ((allocation.record demand allPass positive).map_probVal Prod.fst event) ?_
  simp only [QProb.Equiv, probVal, record, parityRecord]
  rw [allocation.parity_mass demand allPass event]

theorem report_marginal (allocation : ThreeFailureAllocation cells labels) (demand : Word 3) (allPass : Nat)
    (positive : 0 < allPass + cells.total) (labelPositive : 0 < allPass + (labels.first + labels.second + labels.third))
    (event : Event (Route 3)) :
    (((allocation.record demand allPass positive).map Prod.snd).probVal event).Equiv
      ((reportRecord labels allPass labelPositive).probVal event) := by
  refine QProb.equiv_trans ((allocation.record demand allPass positive).map_probVal Prod.snd event) ?_
  simp only [QProb.Equiv, probVal, record, reportRecord]
  rw [allocation.report_mass demand allPass event, allocation.cuts.total]

theorem honest (allocation : ThreeFailureAllocation cells labels) (demand : Word 3) (allPass : Nat)
    (positive : 0 < allPass + cells.total) (atom : (Word 3 × Route 3) × Nat)
    (listed : atom ∈ (allocation.record demand allPass positive).atoms) :
    atom.1.2.HonestOn (fun _ => true) demand atom.1.1 := by
  change atom ∈ allocation.atoms demand allPass at listed
  obtain ⟨mask, _, outgoing⟩ := List.mem_flatMap.mp listed
  obtain ⟨⟨route, count⟩, row, rfl⟩ := List.mem_map.mp outgoing
  obtain ⟨tag, admitted, same⟩ := List.mem_map.mp row
  have route_eq : tag = route := congrArg Prod.fst same
  exact honest_tag demand mask route (route_eq ▸ admitted)

end ThreeFailureAllocation

namespace ThreeFailureMasses

/-- Move every failure cell to a common multiple of its count scale. -/
def scale (cells : ThreeFailureMasses) (factor : Nat) : ThreeFailureMasses where
  onlyFirst := factor * cells.onlyFirst
  onlySecond := factor * cells.onlySecond
  onlyThird := factor * cells.onlyThird
  firstSecond := factor * cells.firstSecond
  firstThird := factor * cells.firstThird
  secondThird := factor * cells.secondThird
  allThree := factor * cells.allThree

/-- All failing cells in which the named coordinate still passes. -/
def failuresWhilePassing (cells : ThreeFailureMasses) (arm : Fin 3) : Nat :=
  match arm.val with
  | 0 => cells.onlySecond + cells.onlyThird + cells.secondThird
  | 1 => cells.onlyFirst + cells.onlyThird + cells.firstThird
  | _ => cells.onlyFirst + cells.onlySecond + cells.firstSecond

theorem failuresWhilePassing_scale (cells : ThreeFailureMasses) (factor : Nat) (arm : Fin 3) :
    (cells.scale factor).failuresWhilePassing arm = factor * cells.failuresWhilePassing arm := by
  have armCases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases armCases arm with rfl | rfl | rfl <;>
    simp only [scale, failuresWhilePassing, Nat.mul_add]

theorem scale_total (cells : ThreeFailureMasses) (factor : Nat) :
    (cells.scale factor).total = factor * cells.total := by
  simp only [scale, total, Nat.mul_add]

end ThreeFailureMasses

namespace ThreeFailureAllocation

/-- Scaling the seven failure cells and the all-pass cell together
preserves the full parity law. Counts are multiplied without expanding
them into individual tickets. -/
theorem parityRecord_scale (cells : ThreeFailureMasses) (demand : Word 3) (allPass factor : Nat)
    (positive : 0 < allPass + cells.total)
    (scaledPositive : 0 < factor * allPass + (cells.scale factor).total)
    (event : Event (Word 3)) :
    ((parityRecord (cells.scale factor) demand (factor * allPass) scaledPositive).probVal event).Equiv
      ((parityRecord cells demand allPass positive).probVal event) := by
  have weight (mask : Fin 8) :
      profileWeight (cells.scale factor) (factor * allPass) mask =
        factor * profileWeight cells allPass mask := by
    rcases code_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have atomsScaled :
      parityAtoms (cells.scale factor) demand (factor * allPass) =
        (parityAtoms cells demand allPass).map (fun atom => (id atom.1, factor * atom.2)) := by
    simp only [parityAtoms, List.map_map, Function.comp_def, weight, id]
  simp only [QProb.Equiv, probVal, parityRecord, atomsScaled, ThreeFailureMasses.scale_total, ← Nat.mul_add]
  rw [eventMass_map_weight (parityAtoms cells demand allPass) id factor event]
  ac_rfl

end ThreeFailureAllocation

/-!
## Count the cells of a product parity law

The product denominator is a common scale for all eight patterns. The
demand can vary across coordinates. A code marks precisely the positions
at which the product outcome disagrees with that demand.
-/

namespace ThreeArmProduct

open ThreeFailureAllocation

private local instance : DecidableEq (Word 3) :=
  FiniteProduct.assignmentDecidableEq 3 (fun _ => Bool) (fun _ => inferInstance)

private theorem profile_injective (demand : Word 3) {left right : Fin 8}
    (equal : profileOfMask demand left = profileOfMask demand right) : left = right := by
  have distinguishes : ∀ a b : Fin 8,
      (∀ i : Fin 3, a.val.testBit i.val = b.val.testBit i.val) → a = b := by decide
  apply distinguishes
  intro i
  have point := congrFun equal i
  change Bool.xor (demand i) (left.val.testBit i.val) =
    Bool.xor (demand i) (right.val.testBit i.val) at point
  cases bit : demand i <;> simpa [bit] using point

private theorem profile_complete (demand word : Word 3) : ∃ mask, profileOfMask demand mask = word := by
  have encode : ∀ a b c : Bool, ∃ mask : Fin 8,
      mask.val.testBit 0 = a ∧ mask.val.testBit 1 = b ∧ mask.val.testBit 2 = c := by decide
  obtain ⟨mask, first, second, third⟩ :=
    encode (Bool.xor (demand 0) (word 0)) (Bool.xor (demand 1) (word 1)) (Bool.xor (demand 2) (word 2))
  refine ⟨mask, funext (fun i => ?_)⟩
  have invert (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> rfl
  have casesIndex : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases casesIndex i with rfl | rfl | rfl
  · exact (congrArg (Bool.xor (demand 0)) first).trans (invert _ _)
  · exact (congrArg (Bool.xor (demand 1)) second).trans (invert _ _)
  · exact (congrArg (Bool.xor (demand 2)) third).trans (invert _ _)

variable (factors : Fin 3 → FiniteProbRecord Bool) (demand : Word 3)

private def product : FiniteProbRecord (Word 3) := FiniteProduct.record 3 (fun _ => Bool) factors

/-- The count of the indicated profile on the product's own denominator.
Multiplying local counts avoids enumerating the product's atoms. -/
def profileCount (mask : Fin 8) : Nat :=
  FiniteProduct.natProduct 3 (fun i =>
    ((factors i).probVal (singletonEvent (profileOfMask demand mask i))).num)

/-- The computed count is the actual singleton mass in the full product. -/
theorem profileCount_eq_mass (mask : Fin 8) :
    profileCount factors demand mask =
      eventMass (FiniteProduct.record 3 (fun _ => Bool) factors).atoms
        (singletonEvent (profileOfMask demand mask)) := by
  unfold profileCount
  rw [← FiniteProduct.rectangularEvent_assignment_singleton (fun _ => inferInstance)]
  exact (FiniteProduct.eventMass_atoms 3 (fun _ => Bool) factors _).symm

/-- The count of the profile in which all three parities meet the demand. -/
def allPassCount : Nat := profileCount factors demand 0

/-- Each failure cell has the product law's count at its unique profile. -/
def failureCells : ThreeFailureMasses where
  onlyFirst := profileCount factors demand 1
  onlySecond := profileCount factors demand 2
  firstSecond := profileCount factors demand 3
  onlyThird := profileCount factors demand 4
  firstThird := profileCount factors demand 5
  secondThird := profileCount factors demand 6
  allThree := profileCount factors demand 7

private theorem profileWeight_eq (mask : Fin 8) :
    profileWeight (failureCells factors demand) (allPassCount factors demand) mask =
      profileCount factors demand mask := by
  rcases code_cases mask with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem wordPartition (event : Event (Word 3)) :
    eventMass (product factors).atoms event =
      eventMass (parityAtoms (failureCells factors demand) demand (allPassCount factors demand)) event := by
  let words := codes.map (profileOfMask demand)
  have noRepeat : words.Nodup :=
    List.Pairwise.map _ (fun _ _ apart same => apart (profile_injective demand same)) (finRange_nodup 8)
  have complete (word : Word 3) : word ∈ words := by
    obtain ⟨mask, equal⟩ := profile_complete demand word
    exact List.mem_map.mpr ⟨mask, List.mem_finRange mask, equal⟩
  rw [(product factors).eventMass_eq_listSum_fibres id event words noRepeat complete]
  simp only [words, parityAtoms, List.map_map, Function.comp_def, profileWeight_eq]
  generalize codes = indices
  induction indices with
  | nil => rfl
  | cons mask rest inductionHypothesis =>
    simp only [List.map_cons, List.sum_cons, eventMass]
    rw [inductionHypothesis]
    by_cases included : event (profileOfMask demand mask) = true
    · have same : fibreEvent id event (profileOfMask demand mask) = singletonEvent (profileOfMask demand mask) := by
        funext word
        by_cases equal : word = profileOfMask demand mask
        · subst word
          simp [fibreEvent, singletonEvent, included]
        · simp [fibreEvent, singletonEvent, equal]
      rw [same, if_pos included, profileCount_eq_mass]
      rfl
    · have empty : fibreEvent id event (profileOfMask demand mask) = fun _ => false := by
        funext word
        by_cases equal : word = profileOfMask demand mask
        · subst word
          simp [fibreEvent, included]
        · simp [fibreEvent, equal]
      rw [empty, eventMass_false, if_neg included, Nat.zero_add]

/-- The all-pass cell and the failing cells that spare a chosen
coordinate partition the event that the coordinate passes. -/
theorem passing_count (arm : Fin 3) :
    allPassCount factors demand + (failureCells factors demand).failuresWhilePassing arm =
      eventMass (FiniteProduct.record 3 (fun _ => Bool) factors).atoms (fun word => word arm == demand arm) := by
  have testMask (mask : Fin 8) :
      (profileOfMask demand mask arm == demand arm) = !mask.val.testBit arm.val := by
    change (Bool.xor (demand arm) (mask.val.testBit arm.val) == demand arm) = _
    cases demand arm <;> cases mask.val.testBit arm.val <;> rfl
  change _ = eventMass (product factors).atoms _
  rw [wordPartition factors demand (fun word => word arm == demand arm)]
  simp only [parityAtoms, codes_list, List.map_cons, List.map_nil, eventMass, testMask]
  have armCases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  generalize allPassCount factors demand = allPass
  generalize failureCells factors demand = cells
  rcases armCases arm with rfl | rfl | rfl
  · change allPass + (cells.onlySecond + cells.onlyThird + cells.secondThird) =
      allPass + (cells.onlySecond + (cells.onlyThird + (cells.secondThird + 0)))
    omega
  · change allPass + (cells.onlyFirst + cells.onlyThird + cells.firstThird) =
      allPass + (cells.onlyFirst + (cells.onlyThird + (cells.firstThird + 0)))
    omega
  · change allPass + (cells.onlyFirst + cells.onlySecond + cells.firstSecond) =
      allPass + (cells.onlyFirst + (cells.onlySecond + (cells.firstSecond + 0)))
    omega

/-- All eight cells together carry exactly the product denominator. -/
theorem total_count :
    allPassCount factors demand + (failureCells factors demand).total =
      (FiniteProduct.record 3 (fun _ => Bool) factors).den := by
  have mass := wordPartition factors demand topEvent
  simp only [eventMass_top, parity_total, (product factors).total_mass] at mass
  exact mass.symm

theorem positive_count : 0 < allPassCount factors demand + (failureCells factors demand).total := by
  rw [total_count]
  exact (product factors).den_pos

/-- The explicit eight-cell record agrees with the independent product on
every event, even when some factor assigns probability zero to a bit. -/
theorem parityRecord_eq_product (event : Event (Word 3)) :
    ((parityRecord (failureCells factors demand) demand (allPassCount factors demand)
      (positive_count factors demand)).probVal event).Equiv
        ((FiniteProduct.record 3 (fun _ => Bool) factors).probVal event) := by
  simp only [QProb.Equiv, probVal, parityRecord]
  rw [total_count]
  exact congrArg (· * (product factors).den) (wordPartition factors demand event).symm

/-- If the failure quotas fit this product's cells on its denominator,
the constructed joint law has exactly the original product marginal. -/
theorem routed_parity_marginal {labels : ThreeFailureLabels}
    (cuts : ThreeFailureCuts (failureCells factors demand) labels) (event : Event (Word 3)) :
    ((((allocateThreeFailures (failureCells factors demand) labels cuts).record demand
      (allPassCount factors demand) (positive_count factors demand)).map Prod.fst).probVal event).Equiv
        ((FiniteProduct.record 3 (fun _ => Bool) factors).probVal event) := by
  exact QProb.equiv_trans
    ((allocateThreeFailures (failureCells factors demand) labels cuts).parity_marginal
      demand (allPassCount factors demand) (positive_count factors demand) event)
    (parityRecord_eq_product factors demand event)

end ThreeArmProduct
end Thesis.Causality.ResponseParityMeasurement
