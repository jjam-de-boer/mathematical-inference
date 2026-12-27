import Thesis.Probability.FiniteFunctionTables
import Thesis.Probability.FiniteProductResponse

namespace Thesis.Probability.FiniteConditionalTable

open FiniteProbRecord

/-!
# Realize a finite joint law with independent conditional-table noise

A row stores the conditional law of the second coordinate at a fixed
first coordinate. A null first coordinate gets a declared default.
Sample the entire row table independently of the first coordinate, then
read the selected row. This recovers the full joint law, including its
null cells. The table is finite and uses only rational weights.
-/

def fibre [DecidableEq X] (value : X) : Event (X × Y) :=
  fun pair => singletonEvent value pair.1

def conditionalRow [DecidableEq X] (joint : FiniteProbRecord (X × Y))
    (fallback : Y) (value : X) : FiniteProbRecord Y :=
  if positive : joint.EventPositive (fibre value) then
    (joint.conditionOn (fibre value) positive).map Prod.snd
  else ⟨[(fallback, 1)], 1, Nat.zero_lt_one, rfl⟩

/-- A zero-mass row can have any normalized default, because its
marginal multiplier is zero. -/
theorem marginal_mul_row [DecidableEq X] (joint : FiniteProbRecord (X × Y))
    (fallback : Y) (value : X) (event : Event Y) :
    QProb.Equiv (QProb.mul ((joint.map Prod.fst).probVal (singletonEvent value))
      ((conditionalRow joint fallback value).probVal event))
      (joint.probVal (fun pair => fibre value pair && event pair.2)) := by
  let selected : Event (X × Y) := fibre value
  have marginal : QProb.Equiv ((joint.map Prod.fst).probVal (singletonEvent value)) (joint.probVal selected) :=
    joint.map_probVal Prod.fst (singletonEvent value)
  refine QProb.equiv_trans (QProb.mul_congr marginal (QProb.equiv_refl _)) ?_
  by_cases positive : joint.EventPositive selected
  · have row := (joint.conditionOn selected positive).map_probVal Prod.snd event
    have formula := joint.conditionOn_probVal selected (fun pair => event pair.2) positive
    rw [conditionalRow, dif_pos positive]
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_trans row formula)) ?_
    exact QProb.mul_div_cancel (joint.probVal (fun pair => selected pair && event pair.2))
      (joint.probVal selected) positive
  · have zero : eventMass joint.atoms selected = 0 := by
      by_cases empty : eventMass joint.atoms selected = 0
      · exact empty
      · exact False.elim (positive (Nat.pos_of_ne_zero empty))
    have less := eventMass_mono joint.atoms (fun pair => selected pair && event pair.2) selected
      (fun _ admitted => (Bool.and_eq_true_iff.mp admitted).1)
    rw [zero] at less
    have bothZero := Nat.eq_zero_of_le_zero less
    change (eventMass joint.atoms selected * _ * joint.den) = _
    rw [zero]
    change 0 * _ * joint.den = eventMass joint.atoms (fun pair => selected pair && event pair.2) * _
    rw [bothZero, Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]

/-- Every input has a reserved independent private-noise coordinate. -/
def noise (input : FiniteWitness X) (rows : X → FiniteProbRecord Y) :
    FiniteProbRecord (FiniteFunctionTable.Table input Y) :=
  FiniteProduct.record input.card (fun _ => Y) (fun index => rows (input.decode index))

theorem lookup_probVal (input : FiniteWitness X) (rows : X → FiniteProbRecord Y)
    (value : X) (event : Event Y) :
    ((noise input rows).probVal (fun table => event (FiniteFunctionTable.lookup input table value))).Equiv
      ((rows value).probVal event) := by
  have h := FiniteProduct.record_coordinate_probVal input.card Y (fun index => rows (input.decode index))
    (input.encode value) event
  simpa only [noise, FiniteFunctionTable.lookup, input.decode_encode] using h

/-- Any base record with the prescribed first marginal can be used.
The comparison covers arbitrary joint events rather than only the
marginals or conditional rows. -/
theorem realize {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    (input : FiniteWitness X) (output : FiniteWitness Y)
    (joint : FiniteProbRecord (X × Y)) (base : FiniteProbRecord X) (fallback : Y)
    (same : ∀ event, (base.probVal event).Equiv ((joint.map Prod.fst).probVal event))
    (event : Event (X × Y)) :
    ((base.product (noise input (conditionalRow joint fallback))).probVal
        (fun unit => event (unit.1, FiniteFunctionTable.lookup input unit.2 unit.1))).Equiv
      (joint.probVal event) := by
  let decoder : X × FiniteFunctionTable.Table input Y → X × Y :=
    fun unit => (unit.1, FiniteFunctionTable.lookup input unit.2 unit.1)
  let privateNoise := noise input (conditionalRow joint fallback)
  let live := (base.product privateNoise).map decoder
  refine QProb.equiv_trans (QProb.equiv_symm ((base.product privateNoise).map_probVal decoder event)) ?_
  let support := (input.product output).enumeration
  let points := deduplicate support
  apply live.probVal_extensional_of_singletons joint points (deduplicate_nodup support)
    (fun value => (mem_deduplicate _ _).mpr ((input.product output).enumeration_complete value)) _ event
  rintro ⟨value, result⟩
  let firstEvent := singletonEvent value
  let rowEvent := singletonEvent result
  have cell (a : X) (b : Y) : singletonEvent (value, result) (a, b) = (firstEvent a && rowEvent b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq, firstEvent, rowEvent, Bool.and_eq_true_iff, Prod.mk.injEq]
  let read := fun table => rowEvent (FiniteFunctionTable.lookup input table value)
  have readCell (sample : X × FiniteFunctionTable.Table input Y) :
      singletonEvent (value, result) (decoder sample) = (firstEvent sample.1 && read sample.2) := by
    unfold decoder
    rw [cell]
    by_cases equality : sample.1 = value
    · simp [read, equality]
    · have off : firstEvent sample.1 = false := decide_eq_false equality
      rw [off, Bool.false_and, Bool.false_and]
  refine QProb.equiv_trans ((base.product privateNoise).map_probVal decoder _) ?_
  refine QProb.equiv_trans ((base.product privateNoise).probVal_congr _ _ readCell) ?_
  refine QProb.equiv_trans (base.product_probVal privateNoise firstEvent read) ?_
  refine QProb.equiv_trans (QProb.mul_congr (same firstEvent)
    (lookup_probVal input (conditionalRow joint fallback) value rowEvent)) ?_
  refine QProb.equiv_trans (marginal_mul_row joint fallback value rowEvent) ?_
  exact joint.probVal_congr _ _ (fun sample => (cell sample.1 sample.2).symm)

end Thesis.Probability.FiniteConditionalTable
