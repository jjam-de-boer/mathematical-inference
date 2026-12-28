import Thesis.Causality.ResponseParityEqualQuotas
import Thesis.Causality.ResponseParityMaskedRouting
import Thesis.Probability.FiniteProductPairs

namespace Thesis.Causality.ResponseParityMeasurement.EqualQuotas

open Probability FiniteProbRecord QualitativeTies

/-!
# Remove the virtual arm from a two-arm quota witness

The three-arm routing machinery can be used for a pair by giving the
third coordinate a deterministic passing value and zero report quota.
Only the two real arms enter the resulting menu row. In particular a
positive atom cannot become all-pass by dropping a failure report about
the virtual coordinate.
-/

private def pairArms : TestedArms 2 3 where
  index := Fin.castSucc
  injective := fun equal => Fin.ext (congrArg (fun i : Fin 3 => i.val) equal)

private def eraseReport : Route 3 → Route 2
  | none => none
  | some arm => if h : arm.val < 2 then some ⟨arm.val, h⟩ else none

/-- The two-arm report with the given all-pass probability and two
equal failure quotas. The virtual failure label has zero mass. -/
def pairReport (pass : BoundedRate) : FiniteProbRecord (Route 2) :=
  (report false pass).map eraseReport

theorem pairReport_all_pass (pass : BoundedRate) :
    ((pairReport pass).probVal Option.isNone).Equiv pass.val := by
  refine QProb.equiv_trans ((report false pass).map_probVal eraseReport Option.isNone) ?_
  change (2 * pass.val.num + 0 + 0) * pass.val.den = pass.val.num * (2 * pass.val.den)
  simp only [Nat.add_zero]
  ac_rfl

variable (factors : Fin 2 → FiniteProbRecord Bool) (demand : Word 2)

private def sure : FiniteProbRecord Bool := ⟨[(true, 1)], 1, by decide, rfl⟩

private def paddedFactors : Fin 3 → FiniteProbRecord Bool := FiniteProduct.snocCases sure factors
private def paddedDemand : Word 3 := FiniteProduct.snocCases true demand

private theorem paddedRate (i : Fin 2) :
    passRate (paddedFactors factors) (paddedDemand demand) i.castSucc =
      (factors i).probVal (singletonEvent (demand i)) := by
  simp only [passRate, paddedFactors, paddedDemand, FiniteProduct.snocCases_castSucc]

private theorem paddedCertain :
    (passRate (paddedFactors factors) (paddedDemand demand) 2).Equiv QProb.one := by
  change (passRate (paddedFactors factors) (paddedDemand demand) (Fin.last 2)).Equiv _
  simp only [passRate, paddedFactors, paddedDemand, FiniteProduct.snocCases_last]
  decide

private theorem pair_cuts (pass : BoundedRate)
    (same : (FiniteProduct.qProduct 2 (fun i => (factors i).probVal (singletonEvent (demand i)))).Equiv pass.val)
    (small : ∀ i, ((factors i).probVal (singletonEvent (demand i))).LE (passLimit false)) :
    ThreeFailureCuts
      (ThreeArmProduct.commonFailureCells (paddedFactors factors) (paddedDemand demand) (report false pass))
      (ThreeArmProduct.commonFailureLabels (paddedFactors factors) (report false pass)) := by
  refine padded_pair_cuts _ _ pass ?_ ?_ ?_ (paddedCertain factors demand)
  · change ((passRate (paddedFactors factors) (paddedDemand demand) (Fin.last 2)).mul
      (FiniteProduct.qProduct 2 (fun i => passRate (paddedFactors factors) (paddedDemand demand) i.castSucc))).Equiv _
    simp only [paddedRate]
    exact QProb.equiv_trans (QProb.mul_congr (paddedCertain factors demand) same) (QProb.one_mul pass.val)
  · change (passRate (paddedFactors factors) (paddedDemand demand) ((0 : Fin 2).castSucc)).LE _
    rw [paddedRate]
    exact small 0
  · change (passRate (paddedFactors factors) (paddedDemand demand) ((1 : Fin 2).castSucc)).LE _
    rw [paddedRate]
    exact small 1

variable (pass : BoundedRate)
variable (same : (FiniteProduct.qProduct 2 (fun i => (factors i).probVal (singletonEvent (demand i)))).Equiv pass.val)
variable (small : ∀ i, ((factors i).probVal (singletonEvent (demand i))).LE (passLimit false))

private def paddedRouting : FiniteProbRecord (Word 3 × Route 3) :=
  ThreeArmProduct.allocateReport (paddedFactors factors) (paddedDemand demand) (report false pass)
    (pair_cuts factors demand pass same small)

/-- The witness on the two real coordinates, with failure labels in
their local two-arm alphabet. -/
def pairRouting : FiniteProbRecord (Word 2 × Route 2) :=
  (paddedRouting factors demand pass same small).map (fun pair => (pairArms.read pair.1, eraseReport pair.2))

theorem pairRouting_parity (event : Event (Word 2)) :
    (((pairRouting factors demand pass same small).map Prod.fst).probVal event).Equiv
      ((FiniteProduct.record 2 (fun _ => Bool) factors).probVal event) := by
  unfold pairRouting
  rw [map_comp]
  let routed := paddedRouting factors demand pass same small
  refine QProb.equiv_trans (routed.map_probVal _ event) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (routed.map_probVal Prod.fst (fun word => event (pairArms.read word)))) ?_
  refine QProb.equiv_trans (ThreeArmProduct.allocateReport_parity (paddedFactors factors)
    (paddedDemand demand) (report false pass) (pair_cuts factors demand pass same small)
    (fun word => event (pairArms.read word))) ?_
  refine QProb.equiv_trans (QProb.equiv_symm
    ((FiniteProduct.record 3 (fun _ => Bool) (paddedFactors factors)).map_probVal pairArms.read event)) ?_
  have restricted : (fun i => paddedFactors factors (pairArms.index i)) = factors := by
    funext i
    exact FiniteProduct.snocCases_castSucc (motive := fun _ => FiniteProbRecord Bool) sure factors i
  simpa only [restricted] using pairArms.read_probVal (paddedFactors factors) event

theorem pairRouting_report (event : Event (Route 2)) :
    (((pairRouting factors demand pass same small).map Prod.snd).probVal event).Equiv
      ((pairReport pass).probVal event) := by
  unfold pairRouting
  rw [map_comp]
  let routed := paddedRouting factors demand pass same small
  refine QProb.equiv_trans (routed.map_probVal _ event) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (routed.map_probVal Prod.snd (fun label => event (eraseReport label)))) ?_
  refine QProb.equiv_trans (ThreeArmProduct.allocateReport_report (paddedFactors factors)
    (paddedDemand demand) (report false pass) (pair_cuts factors demand pass same small)
    (fun label => event (eraseReport label))) ?_
  exact QProb.equiv_symm ((report false pass).map_probVal eraseReport event)

private theorem virtual_report_zero :
    (((paddedRouting factors demand pass same small).map Prod.snd).probVal (singletonEvent (some 2))).num = 0 := by
  have fit := ThreeArmProduct.allocateReport_report (paddedFactors factors)
    (paddedDemand demand) (report false pass) (pair_cuts factors demand pass same small)
    (singletonEvent (some 2))
  exact (QProb.equiv_num_zero_iff fit).mpr rfl

theorem pairRouting_honest (atom : (Word 2 × Route 2) × Nat)
    (listed : atom ∈ (pairRouting factors demand pass same small).atoms) (positive : 0 < atom.2) :
    atom.1.2.HonestOn (fun _ => true) demand atom.1.1 := by
  obtain ⟨original, present, rfl⟩ := List.mem_map.mp listed
  have valid := ThreeArmProduct.allocateReport_honest (paddedFactors factors)
    (paddedDemand demand) (report false pass) (pair_cuts factors demand pass same small) original present
  have live : 0 < original.2 := positive
  have demand_eq (i : Fin 2) : paddedDemand demand i.castSucc = demand i :=
    FiniteProduct.snocCases_castSucc (motive := fun _ => Bool) true demand i
  change (eraseReport original.1.2).HonestOn (fun _ => true) demand (pairArms.read original.1.1)
  revert valid
  cases named : original.1.2 with
  | none =>
    intro honest i _
    change original.1.1 i.castSucc = demand i
    exact (honest i.castSucc rfl).trans (demand_eq i)
  | some arm =>
    intro honest
    by_cases physical : arm.val < 2
    · let i : Fin 2 := ⟨arm.val, physical⟩
      have index_eq : i.castSucc = arm := Fin.ext rfl
      change (eraseReport (some arm)).HonestOn (fun _ => true) demand (pairArms.read original.1.1)
      simp only [eraseReport, dif_pos physical]
      refine ⟨rfl, ?_⟩
      change original.1.1 i.castSucc = !demand i
      rw [← demand_eq i, index_eq]
      exact honest.2
    · have virtual : arm = 2 := by apply Fin.ext; have bounded := arm.isLt; omega
      subst arm
      have reportListed : (original.1.2, original.2) ∈
          ((paddedRouting factors demand pass same small).map Prod.snd).atoms :=
        List.mem_map.mpr ⟨original, present, rfl⟩
      have mass := (eventMass_pos_iff_exists_atom _ (singletonEvent (some 2))).mpr
        ⟨(original.1.2, original.2), reportListed, live, by rw [named]; rfl⟩
      have zero := virtual_report_zero factors demand pass same small
      change eventMass _ _ = 0 at zero
      rw [zero] at mass
      exact False.elim (Nat.lt_irrefl 0 mass)

end Thesis.Causality.ResponseParityMeasurement.EqualQuotas

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord QualitativeTies EqualQuotas

/-- Attach the two-arm quota witness to any two distinct real panel
arms. The padding used to prove existence stays internal to the row. -/
def LocalMenuRouting.ofPairQuotas {count : Nat} (factors : Fin count → FiniteProbRecord Bool)
    (arms : TestedArms 2 count) (demand : Word count) (pass : BoundedRate)
    (same : (FiniteProduct.qProduct 2
      (fun i => (factors (arms.index i)).probVal (singletonEvent (demand (arms.index i))))).Equiv pass.val)
    (small : ∀ i, ((factors (arms.index i)).probVal (singletonEvent (demand (arms.index i)))).LE (passLimit false)) :
    LocalMenuRouting factors arms.active demand ((pairReport pass).map arms.reportRoute) :=
  LocalMenuRouting.ofRoutedLaw factors arms demand (pairReport pass)
    (pairRouting (fun i => factors (arms.index i)) (arms.read demand) pass same small)
    (pairRouting_parity _ _ pass same small) (pairRouting_report _ _ pass same small)
    (pairRouting_honest _ _ pass same small)

end Thesis.Causality.ResponseParityMeasurement
