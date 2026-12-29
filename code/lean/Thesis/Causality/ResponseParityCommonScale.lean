import Thesis.Causality.ResponseParityThreeRouting
import Thesis.Probability.FiniteRecordCatalogue

namespace Thesis.Causality.ResponseParityMeasurement.ThreeArmProduct

open Probability FiniteProbRecord ThreeFailureAllocation

/-!
# Route a product law to an independently presented report law

The factor records and the advertised report record can use unrelated
denominators. Multiplying the two denominators gives a common count
scale. Only the eight profile counts and four report counts are rescaled.
The resulting joint record preserves the two input laws, even if they
have different presentations or contain zero-weight atoms.
-/

variable (factors : Fin 3 → FiniteProbRecord Bool) (demand : Word 3)
variable (reports : FiniteProbRecord (Route 3))

private def productDen : Nat := FiniteProduct.denominator 3 (fun _ => Bool) factors

private def reportCount (route : Route 3) : Nat := (reports.probVal (singletonEvent route)).num

private def labels : List (Route 3) := [none, some 0, some 1, some 2]

private theorem labels_nodup : labels.Nodup := by decide

private theorem labels_complete (route : Route 3) : route ∈ labels := by
  cases route with
  | none => exact List.mem_cons_self
  | some arm =>
    have covers : ∀ i : Fin 3, some i ∈ labels := by decide
    exact covers arm

private theorem report_counts_total :
    reportCount reports none +
      (reportCount reports (some 0) + reportCount reports (some 1) + reportCount reports (some 2)) =
        reports.den := by
  have partition := reports.sum_singletonMass_eq_den labels labels_nodup labels_complete
  simpa only [labels, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    reportCount, probVal, Nat.add_assoc] using partition

/-- Failure-cell counts at the product of the source and report denominators. -/
def commonFailureCells : ThreeFailureMasses := (failureCells factors demand).scale reports.den

/-- Report quotas on that same count scale. Repeated report labels are
aggregated by their singleton event on the supplied record. -/
def commonFailureLabels : ThreeFailureLabels where
  first := productDen factors * reportCount reports (some 0)
  second := productDen factors * reportCount reports (some 1)
  third := productDen factors * reportCount reports (some 2)

/-- The all-pass count on the common scale, taken from the product law. -/
def commonAllPass : Nat := reports.den * allPassCount factors demand

/-- The advertised count of the all-pass label on the same common scale. -/
def advertisedAllPass : Nat := productDen factors * reportCount reports none

private theorem common_parity_total :
    commonAllPass factors demand reports + (commonFailureCells factors demand reports).total =
      reports.den * productDen factors := by
  simp only [commonAllPass, commonFailureCells, ThreeFailureMasses.scale_total, ← Nat.mul_add]
  rw [total_count]
  rfl

private theorem common_report_total :
    advertisedAllPass factors reports +
        ((commonFailureLabels factors reports).first + (commonFailureLabels factors reports).second +
          (commonFailureLabels factors reports).third) =
      reports.den * productDen factors := by
  simp only [advertisedAllPass, commonFailureLabels, ← Nat.mul_add, report_counts_total]
  exact Nat.mul_comm _ _

/-- On the common count scale the failure totals agree exactly when the
advertised all-pass count agrees with the product all-pass count. -/
theorem common_failure_totals_iff :
    (commonFailureCells factors demand reports).total =
      (commonFailureLabels factors reports).first + (commonFailureLabels factors reports).second +
        (commonFailureLabels factors reports).third ↔
    commonAllPass factors demand reports = advertisedAllPass factors reports := by
  have productTotal := common_parity_total factors demand reports
  have reportTotal := common_report_total factors reports
  constructor
  · intro totals
    rw [totals] at productTotal
    exact Nat.add_right_cancel (productTotal.trans reportTotal.symm)
  · intro pass
    rw [pass] at productTotal
    exact Nat.add_left_cancel (productTotal.trans reportTotal.symm)

/-- All-pass agreement in count form is exactly the equality of the
advertised all-pass probability and the product of the three pass rates. -/
theorem common_all_pass_iff :
    commonAllPass factors demand reports = advertisedAllPass factors reports ↔
      (FiniteProduct.qProduct 3 (fun i => (factors i).probVal (singletonEvent (demand i)))).Equiv
        (reports.probVal Option.isNone) := by
  have zeroMask (i : Fin 3) : profileOfMask demand 0 i = demand i := by
    change Bool.xor (demand i) ((0 : Nat).testBit i.val) = demand i
    simp
  have allLabel : singletonEvent (none : Route 3) = Option.isNone := by
    funext label
    cases label <;> rfl
  simp only [commonAllPass, advertisedAllPass, reportCount, allPassCount, profileCount, zeroMask, allLabel]
  unfold QProb.Equiv
  rw [Nat.mul_comm reports.den, Nat.mul_comm (productDen factors)]
  rfl

private theorem common_parity_positive :
    0 < commonAllPass factors demand reports + (commonFailureCells factors demand reports).total := by
  rw [common_parity_total]
  exact Nat.mul_pos reports.den_pos (FiniteProduct.record 3 (fun _ => Bool) factors).den_pos

/-- The probability that an arm passes, presented at the common scale
of the product and advertised report records. -/
def commonPassing (arm : Fin 3) : QProb :=
  ⟨commonAllPass factors demand reports + (commonFailureCells factors demand reports).failuresWhilePassing arm,
    reports.den * productDen factors,
    Nat.mul_pos reports.den_pos (FiniteProduct.record 3 (fun _ => Bool) factors).den_pos⟩

theorem common_passing_eq (arm : Fin 3) :
    (commonPassing factors demand reports arm).Equiv ((factors arm).probVal (singletonEvent (demand arm))) := by
  let panel := FiniteProduct.record 3 (fun _ => Bool) factors
  let event : Event (Word 3) := fun word => word arm == demand arm
  have asProduct : (commonPassing factors demand reports arm).Equiv (panel.probVal event) := by
    simp only [QProb.Equiv, commonPassing, commonAllPass, commonFailureCells,
      ThreeFailureMasses.failuresWhilePassing_scale, ← Nat.mul_add, passing_count, probVal, productDen, panel, event]
    change (reports.den * eventMass panel.atoms event) * panel.den =
      eventMass panel.atoms event * (reports.den * panel.den)
    ac_rfl
  refine QProb.equiv_trans asProduct ?_
  have event_eq : event = fun word => singletonEvent (demand arm) (word arm) := by
    funext word
    dsimp [event, singletonEvent]
    cases word arm <;> cases demand arm <;> rfl
  rw [event_eq]
  exact FiniteProduct.record_coordinate_probVal 3 Bool factors arm (singletonEvent (demand arm))

private theorem common_label_partition (route : Route 3) :
    productDen factors * reportCount reports route +
      productDen factors * (reports.probVal (fun label => !(singletonEvent route label))).num =
        reports.den * productDen factors := by
  rw [← Nat.mul_add]
  have sums := (eventMass_add_complement reports.atoms (singletonEvent route)).trans reports.total_mass
  change reportCount reports route + (reports.probVal (fun label => !(singletonEvent route label))).num =
    reports.den at sums
  rw [sums, Nat.mul_comm]

/-- Passing-rate bounds from the two nonfailure probabilities are
sufficient to route the test when the third arm always passes and its
failure quota is zero. This permits unequal quotas and zero all-pass
mass. -/
theorem padded_cuts_of_avoids
    (same : (FiniteProduct.qProduct 3 (fun i => (factors i).probVal (singletonEvent (demand i)))).Equiv
      (reports.probVal Option.isNone))
    (thirdZero : (reports.probVal (singletonEvent (some 2))).num = 0)
    (thirdCertain : ((factors 2).probVal (singletonEvent (demand 2))).Equiv QProb.one)
    (firstBound : ((factors 0).probVal (singletonEvent (demand 0))).LE
      (reports.probVal (fun route => !(singletonEvent (some 0) route))))
    (secondBound : ((factors 1).probVal (singletonEvent (demand 1))).LE
      (reports.probVal (fun route => !(singletonEvent (some 1) route)))) :
    ThreeFailureCuts (commonFailureCells factors demand reports) (commonFailureLabels factors reports) := by
  let cells := commonFailureCells factors demand reports
  let quotas := commonFailureLabels factors reports
  let allPass := commonAllPass factors demand reports
  let scale := reports.den * productDen factors
  have total : cells.total = quotas.first + quotas.second + quotas.third :=
    (common_failure_totals_iff factors demand reports).mpr ((common_all_pass_iff factors demand reports).mpr same)
  have quotaZero : quotas.third = 0 := by
    change productDen factors * (reports.probVal (singletonEvent (some 2))).num = 0
    rw [thirdZero, Nat.mul_zero]
  have mass : allPass + cells.total = scale := common_parity_total factors demand reports
  have third := QProb.equiv_trans (common_passing_eq factors demand reports 2) thirdCertain
  have certain : allPass + (cells.onlyFirst + cells.onlySecond + cells.firstSecond) = scale := by
    simpa only [QProb.Equiv, commonPassing, QProb.one, Nat.one_mul, Nat.mul_one] using third
  have zeroCells : cells.onlyThird + cells.firstThird + cells.secondThird + cells.allThree = 0 := by
    have split : cells.total = cells.onlyFirst + cells.onlySecond + cells.onlyThird +
      cells.firstSecond + cells.firstThird + cells.secondThird + cells.allThree := rfl
    omega
  have pairTotal : cells.onlyFirst + cells.onlySecond + cells.firstSecond = quotas.first + quotas.second := by omega
  have passBound (arm : Fin 3)
      (cap : ((factors arm).probVal (singletonEvent (demand arm))).LE
        (reports.probVal (fun route => !(singletonEvent (some arm) route)))) :
      allPass + cells.failuresWhilePassing arm ≤
        productDen factors * (reports.probVal (fun route => !(singletonEvent (some arm) route))).num := by
    let reportMass := (reports.probVal (fun route => !(singletonEvent (some arm) route))).num
    let bound : QProb := ⟨productDen factors * reportMass, scale,
      Nat.mul_pos reports.den_pos (FiniteProduct.record 3 (fun _ => Bool) factors).den_pos⟩
    have equivalent : (reports.probVal (fun route => !(singletonEvent (some arm) route))).Equiv bound := by
      change reportMass * (reports.den * productDen factors) =
        (productDen factors * reportMass) * reports.den
      ac_rfl
    have compare := QProb.le_congr (QProb.equiv_symm (common_passing_eq factors demand reports arm)) equivalent cap
    exact Nat.le_of_mul_le_mul_right compare bound.den_pos
  have first := passBound 0 firstBound
  have second := passBound 1 secondBound
  have firstPartition := common_label_partition factors reports (some 0)
  have secondPartition := common_label_partition factors reports (some 1)
  change allPass + (cells.onlySecond + cells.onlyThird + cells.secondThird) ≤ _ at first
  change allPass + (cells.onlyFirst + cells.onlyThird + cells.firstThird) ≤ _ at second
  change quotas.first + _ = scale at firstPartition
  change quotas.second + _ = scale at secondPartition
  change ThreeFailureCuts cells quotas
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, total⟩

variable (cuts : ThreeFailureCuts (commonFailureCells factors demand reports) (commonFailureLabels factors reports))

private def commonAllocation :=
  allocateThreeFailures (commonFailureCells factors demand reports) (commonFailureLabels factors reports) cuts

/-- Realize a report row when the common-scale quotas satisfy the cuts.
Its two projections recover the original product and advertised report
laws. The input records need no common raw denominator. -/
def allocateReport : FiniteProbRecord (Word 3 × Route 3) :=
  (commonAllocation factors demand reports cuts).record demand (commonAllPass factors demand reports)
    (common_parity_positive factors demand reports)

theorem allocateReport_parity (event : Event (Word 3)) :
    (((allocateReport factors demand reports cuts).map Prod.fst).probVal event).Equiv
      ((FiniteProduct.record 3 (fun _ => Bool) factors).probVal event) := by
  refine QProb.equiv_trans ((commonAllocation factors demand reports cuts).parity_marginal
    demand (commonAllPass factors demand reports) (common_parity_positive factors demand reports) event) ?_
  refine QProb.equiv_trans (parityRecord_scale (failureCells factors demand) demand
    (allPassCount factors demand) reports.den (positive_count factors demand)
    (common_parity_positive factors demand reports) event) ?_
  exact parityRecord_eq_product factors demand event

theorem allocateReport_report (event : Event (Route 3)) :
    (((allocateReport factors demand reports cuts).map Prod.snd).probVal event).Equiv (reports.probVal event) := by
  have positive := common_parity_positive factors demand reports
  have labelPositive : 0 < commonAllPass factors demand reports +
      ((commonFailureLabels factors reports).first + (commonFailureLabels factors reports).second +
        (commonFailureLabels factors reports).third) := cuts.total ▸ positive
  have pass := (common_failure_totals_iff factors demand reports).mp cuts.total
  let normalized := reportRecord (commonFailureLabels factors reports)
    (commonAllPass factors demand reports) labelPositive
  refine QProb.equiv_trans ((commonAllocation factors demand reports cuts).report_marginal
    demand (commonAllPass factors demand reports) positive labelPositive event) ?_
  apply probVal_extensional_of_singletons normalized reports labels labels_nodup labels_complete _ event
  intro route
  have atomsScaled : normalized.atoms =
      FiniteRecordCatalogue.weightedAtoms labels (fun route => productDen factors * reportCount reports route) := by
    change [(none, commonAllPass factors demand reports),
      (some 0, (commonFailureLabels factors reports).first),
      (some 1, (commonFailureLabels factors reports).second),
      (some 2, (commonFailureLabels factors reports).third)] = _
    rw [pass]
    rfl
  have denominator : normalized.den = reports.den * productDen factors := by
    change commonAllPass factors demand reports +
      ((commonFailureLabels factors reports).first + (commonFailureLabels factors reports).second +
        (commonFailureLabels factors reports).third) = _
    rw [pass]
    exact common_report_total factors reports
  simp only [QProb.Equiv, probVal, atomsScaled, denominator]
  rw [FiniteRecordCatalogue.eventMass_weightedAtoms_singleton labels labels_nodup, if_pos (labels_complete route)]
  unfold reportCount
  simp only [probVal]
  ac_rfl

theorem allocateReport_honest (atom : (Word 3 × Route 3) × Nat)
    (listed : atom ∈ (allocateReport factors demand reports cuts).atoms) :
    atom.1.2.HonestOn (fun _ => true) demand atom.1.1 :=
  (commonAllocation factors demand reports cuts).honest demand (commonAllPass factors demand reports)
    (common_parity_positive factors demand reports) atom listed

end Thesis.Causality.ResponseParityMeasurement.ThreeArmProduct
