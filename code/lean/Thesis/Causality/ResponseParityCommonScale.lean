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
