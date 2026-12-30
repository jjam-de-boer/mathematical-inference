import Thesis.Probability.FiniteRecordSlicing
import Thesis.CausalTransport.ResponseParityMultiplication
import Thesis.Probability.BooleanNoise

namespace Thesis.Causality.ResponseParityMeasurement.RateConstant

open Probability FiniteProbRecord QualitativeTies

/-!
# Calibrate one response rate at a specified rational value

A single tested arm has exactly two honest labels. When the parity
passes, the row must report all-pass. When it fails, the row must
name that arm. Its advertised probability therefore fixes precisely
the native response rate. The construction also handles zero and one.
-/

variable {count : Nat} (arm : Fin count)

private theorem one_index (i : Fin 1) : i = 0 := by
  have complete : ∀ i : Fin 1, i = 0 := by decide
  exact complete i

private def arms : TestedArms 1 count where
  index := fun _ => arm
  injective := fun {i j} _ => (one_index i).trans (one_index j).symm

private def label (bit : Bool) : Route 1 := if bit then none else some 0

private def reports (pass : BoundedRate) : FiniteProbRecord (Route 1) :=
  (FixedMeasurementArithmetic.bernoulli pass).map label

def law (pass : BoundedRate) : MenuLaw count 1 where
  selector := MenuLaw.uniformSelector 0
  settings := MenuLaw.endpointSettings count
  active := fun _ => (arms arm).active
  demand := fun _ _ => true
  reports := fun _ => (reports pass).map (arms arm).reportRoute

theorem admissible (pass : BoundedRate) : (law arm pass).Admissible where
  menuPositive := MenuLaw.uniformSelector_positive 0
  levels := fun _ i _ bit => MenuLaw.endpointSettings_positive i bit
  reportsAdmitted := fun _ => (arms arm).relabel_admitted (reports pass)

/-- Positive success and failure weights make the advertised support
independent of the exact rational calibration. -/
theorem report_support_eq (first second : BoundedRate)
    (firstPositive : 0 < first.val.num) (firstFailure : first.val.num < first.val.den)
    (secondPositive : 0 < second.val.num) (secondFailure : second.val.num < second.val.den) :
    ((law arm first).reports 0).support = ((law arm second).reports 0).support := by
  funext route
  apply Bool.eq_iff_iff.mpr
  simp only [support, decide_eq_true_eq]
  change (((FixedMeasurementArithmetic.bernoulli first).map label).map (arms arm).reportRoute).EventPositive _ ↔
    (((FixedMeasurementArithmetic.bernoulli second).map label).map (arms arm).reportRoute).EventPositive _
  simp only [map_eventPositive_iff]
  let selected := fun bit => singletonEvent route ((arms arm).reportRoute (label bit))
  have present (rate : BoundedRate) (positive : 0 < rate.val.num) (failure : rate.val.num < rate.val.den) :
      (FixedMeasurementArithmetic.bernoulli rate).EventPositive selected ↔
        selected false = true ∨ selected true = true := by
    change 0 < eventMass [(false, rate.val.den - rate.val.num), (true, rate.val.num)] selected ↔ _
    have other := Nat.sub_pos_of_lt failure
    cases hf : selected false <;> cases ht : selected true <;> simp [eventMass, hf, ht, positive, other] <;> omega
  exact (present first firstPositive firstFailure).trans (present second secondPositive secondFailure).symm

private theorem all_pass (pass : BoundedRate) :
    (((law arm pass).reports 0).probVal Option.isNone).Equiv pass.val := by
  refine QProb.equiv_trans ((arms arm).relabel_all_pass (reports pass)) ?_
  refine QProb.equiv_trans ((FixedMeasurementArithmetic.bernoulli pass).map_probVal label Option.isNone) ?_
  refine QProb.equiv_trans ((FixedMeasurementArithmetic.bernoulli pass).probVal_congr _ id
    (fun bit => by cases bit <;> rfl)) ?_
  rw [FixedMeasurementArithmetic.bernoulli_true]
  exact QProb.equiv_refl _

/-- The selected native rate is fixed by the one-arm row, even when
it is part of a larger shared menu. -/
theorem eq_of_products (pass : BoundedRate) (factors : Fin count → FiniteProbRecord Bool)
    (products : (law arm pass).ProductEquations factors) :
    (MultiplicationGate.armRate factors arm).Equiv pass.val := by
  let rates := MultiplicationGate.armRate factors
  have product := QProb.equiv_trans (products 0) ((arms arm).qProduct_tested rates)
  exact QProb.equiv_symm (QProb.equiv_trans (QProb.equiv_symm (all_pass arm pass))
    (QProb.equiv_trans product (QProb.mul_one (rates arm))))

private theorem bool_law (left right : FiniteProbRecord Bool)
    (same : (left.probVal (singletonEvent true)).Equiv (right.probVal (singletonEvent true)))
    (event : Event Bool) : (left.probVal event).Equiv (right.probVal event) := by
  apply probVal_extensional_of_singletons left right [false, true] (by decide)
    (fun value => by cases value <;> decide) _ event
  intro value
  cases value
  · have opposite : (fun bit => !(singletonEvent true bit)) = singletonEvent false := by
      funext bit
      cases bit <;> rfl
    rw [← opposite]
    exact (left.probVal_complement_equiv_iff (singletonEvent true) right (singletonEvent true)).mpr same
  · exact same

/-- The singleton calibration has an honest witness for any factor
whose pass probability agrees with the declared value. -/
def localRow (pass : BoundedRate) (factors : Fin count → FiniteProbRecord Bool)
    (same : (MultiplicationGate.armRate factors arm).Equiv pass.val) (row : Fin 1) :
    LocalMenuRouting factors ((law arm pass).active row) ((law arm pass).demand row) ((law arm pass).reports row) := by
  let prior := FiniteProduct.record 1 (fun _ => Bool) (fun _ => factors arm)
  let routing := prior.map (fun word => (word, label (word 0)))
  refine LocalMenuRouting.ofRoutedLaw factors (arms arm) (fun _ => true) (reports pass) routing ?_ ?_ ?_
  · intro event
    change ((routing.map Prod.fst).probVal event).Equiv (prior.probVal event)
    rw [show routing.map Prod.fst = prior from by simp only [routing, map_comp]; exact map_id _]
    exact QProb.equiv_refl _
  · intro event
    change ((routing.map Prod.snd).probVal event).Equiv ((reports pass).probVal event)
    dsimp only [routing]
    rw [map_comp]
    refine QProb.equiv_trans (prior.map_probVal (fun word => label (word 0)) event) ?_
    refine QProb.equiv_trans (FiniteProduct.record_coordinate_probVal 1 Bool (fun _ => factors arm)
      0 (fun bit => event (label bit))) ?_
    have rate : ((FixedMeasurementArithmetic.bernoulli pass).probVal (singletonEvent true)) = pass.val :=
      FixedMeasurementArithmetic.bernoulli_true pass
    refine QProb.equiv_trans (bool_law (factors arm) (FixedMeasurementArithmetic.bernoulli pass) ?_ _) ?_
    · rw [rate]
      exact same
    · exact QProb.equiv_symm ((FixedMeasurementArithmetic.bernoulli pass).map_probVal label event)
  · intro atom listed _
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp listed
    change (label (original.1 0)).HonestOn (fun _ => true) (fun _ => true) original.1
    cases parity : original.1 0
    · exact ⟨rfl, parity⟩
    · intro i _
      rw [one_index i]
      exact parity

end Thesis.Causality.ResponseParityMeasurement.RateConstant
