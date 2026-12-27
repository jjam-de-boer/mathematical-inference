import Thesis.Probability.FiniteProductExtensional
import Thesis.Probability.FiniteProductResponse

namespace Thesis.Probability.FiniteProduct

open FiniteProbRecord

/-!
# Reindex independent paired coordinates

Two independent coordinate banks can be stored as one paired value per
coordinate. This preserves arbitrary mixed events. The final-coordinate
decomposition then exposes the other independent inputs of the native
model without assuming that the event is rectangular.
-/

@[simp] theorem snocCases_last {n : Nat} {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (initial : (i : Fin n) → motive i.castSucc) :
    snocCases last initial (Fin.last n) = last := by
  unfold snocCases
  have absent : ¬ (Fin.last n).val < n := Nat.lt_irrefl n
  rw [dif_neg absent]

@[simp] theorem snocCases_castSucc {n : Nat} {motive : Fin (n + 1) → Sort u}
    (last : motive (Fin.last n)) (initial : (i : Fin n) → motive i.castSucc) (i : Fin n) :
    snocCases last initial i.castSucc = initial i := by
  unfold snocCases
  have below : i.castSucc.val < n := i.isLt
  rw [dif_pos below]
  let earlier : Fin n := ⟨i.val, i.isLt⟩
  have same : earlier = i := Fin.ext rfl
  cases same
  rfl

theorem record_succ_probVal (count : Nat) (Value : Fin (count + 1) → Type u)
    (factors : (i : Fin (count + 1)) → FiniteProbRecord (Value i))
    (event : Event (Assignment (count + 1) Value)) :
    ((record (count + 1) Value factors).probVal event).Equiv
      (((factors (Fin.last count)).product (record count (fun i => Value i.castSucc)
        (fun i => factors i.castSucc))).probVal (fun pair => event (extend pair.1 pair.2))) := by
  let prior := (factors (Fin.last count)).product (record count (fun i => Value i.castSucc) (fun i => factors i.castSucc))
  change QProb.Equiv ((prior.map (fun pair => extend pair.1 pair.2)).probVal event) _
  exact prior.map_probVal (fun pair => extend pair.1 pair.2) event

/-- Mapping each coordinate before making the product gives the same
law as relabelling the entire product afterwards. -/
theorem record_map_coordinates_probVal (count : Nat) (Source Target : Fin count → Type u)
    (factors : (i : Fin count) → FiniteProbRecord (Source i))
    (encode : (i : Fin count) → Source i → Target i)
    (values : (i : Fin count) → List (Target i)) (complete : ∀ i value, value ∈ values i)
    (eq : (i : Fin count) → DecidableEq (Target i))
    (event : Event (Assignment count Target)) :
    ((record count Target (fun i => (factors i).map (encode i))).probVal event).Equiv
      ((record count Source factors).probVal (fun unit => event (fun i => encode i (unit i)))) := by
  let prior := record count Source factors
  let reindex := fun (unit : Assignment count Source) i => encode i (unit i)
  let mapped := prior.map reindex
  refine QProb.equiv_trans ?_ (prior.map_probVal reindex event)
  apply probVal_extensional_of_rectangles _ _ values complete eq _ event
  intro tests
  refine QProb.equiv_trans (record_rectangular_probVal count _ _ tests) ?_
  refine QProb.equiv_trans (qProduct_congr count (fun i => (factors i).map_probVal (encode i) (tests i))) ?_
  have event_eq (unit : Assignment count Source) :
      rectangularEvent count Target tests (reindex unit) =
        rectangularEvent count Source (fun i value => tests i (encode i value)) unit := by
    apply Bool.eq_iff_iff.mpr
    simp only [rectangularEvent_eq_true_iff, reindex]
  exact QProb.equiv_symm (QProb.equiv_trans (prior.map_probVal reindex _)
    (QProb.equiv_trans (prior.probVal_congr _ _ event_eq) (record_rectangular_probVal count _ _ _)))

theorem record_splitPairs_probVal (count : Nat) {X Y : Type u}
    [DecidableEq X] [DecidableEq Y]
    (left : Fin count → FiniteProbRecord X) (right : Fin count → FiniteProbRecord Y)
    (leftValues : List X) (rightValues : List Y)
    (leftComplete : ∀ value, value ∈ leftValues) (rightComplete : ∀ value, value ∈ rightValues)
    (event : Event (Assignment count (fun _ => X × Y))) :
    (((record count (fun _ => X) left).product (record count (fun _ => Y) right)).probVal
        (fun pair => event (fun i => (pair.1 i, pair.2 i)))).Equiv
      ((record count (fun _ => X × Y) (fun i => (left i).product (right i))).probVal event) := by
  let first := record count (fun _ => X) left
  let second := record count (fun _ => Y) right
  let join := fun pair : (Fin count → X) × (Fin count → Y) => fun i => (pair.1 i, pair.2 i)
  let splitView := (first.product second).map join
  let together := record count (fun _ => X × Y) (fun i => (left i).product (right i))
  letI : DecidableEq (Assignment count (fun _ => X × Y)) :=
    assignmentDecidableEq count (fun _ => X × Y) (fun _ => inferInstance)
  let points := deduplicate (enumeration count (fun _ => X × Y)
    (fun _ => leftValues.flatMap (fun x => rightValues.map (fun y => (x, y)))))
  have complete (value : Assignment count (fun _ => X × Y)) : value ∈ points := by
    apply (mem_deduplicate _ _).mpr
    apply enumeration_complete
    intro _ pair
    exact List.mem_flatMap_of_mem (leftComplete pair.1)
      (List.mem_map.mpr ⟨pair.2, rightComplete pair.2, rfl⟩)
  refine QProb.equiv_trans (QProb.equiv_symm ((first.product second).map_probVal join event)) ?_
  apply splitView.probVal_extensional_of_singletons together points (deduplicate_nodup _) complete _ event
  intro point
  rw [← rectangularEvent_assignment_singleton (fun _ => (inferInstance : DecidableEq (X × Y))) point]
  let firstTest := rectangularEvent count (fun _ => X) (fun i => singletonEvent (point i).1)
  let secondTest := rectangularEvent count (fun _ => Y) (fun i => singletonEvent (point i).2)
  have both {A B : Type u} [DecidableEq A] [DecidableEq B] (value point : A × B) :
      singletonEvent point value = (singletonEvent point.1 value.1 && singletonEvent point.2 value.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, decide_eq_true_eq, Bool.and_eq_true_iff, Prod.ext_iff]
  have tested (unit : (Fin count → X) × (Fin count → Y)) :
      rectangularEvent count (fun _ => X × Y) (fun i => singletonEvent (point i)) (join unit) =
        (firstTest unit.1 && secondTest unit.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [firstTest, secondTest, rectangularEvent_eq_true_iff, Bool.and_eq_true_iff, join, both]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  refine QProb.equiv_trans ((first.product second).map_probVal join _) ?_
  refine QProb.equiv_trans ((first.product second).probVal_congr _ _ tested) ?_
  refine QProb.equiv_trans (first.product_probVal second firstTest secondTest) ?_
  refine QProb.equiv_trans (QProb.mul_congr (record_rectangular_probVal count _ left _)
    (record_rectangular_probVal count _ right _)) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (qProduct_pointwise_mul count _ _)) ?_
  refine QProb.equiv_trans (qProduct_congr count (fun i => ?_))
    (QProb.equiv_symm (record_rectangular_probVal count _ _ _))
  exact QProb.equiv_trans (QProb.equiv_symm ((left i).product_probVal (right i) _ _))
    (((left i).product (right i)).probVal_congr _ _ (fun value => (both value (point i)).symm))

end Thesis.Probability.FiniteProduct
