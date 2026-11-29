import Thesis.Probability.FiniteProbabilityPolynomialEncoding

namespace Thesis.Probability.FiniteProbabilityPolynomial

open FiniteProduct RationalPolynomial CommonDenominator

/-!
# Realize normalized source-cell parameters

A nonnegative rational assignment satisfying source normalization gives
actual finite independent records. The construction clears denominators
separately for each factor. Every displayed cell, including a cell of
weight zero, is recovered up to rational equivalence.
-/

universe u
variable {sources variables : Nat} {Value : Fin sources → Type u}

section Mass

variable {A : Type u}

private def massOf (value : SignedRatio) : QProb :=
  ⟨value.num.toNat, value.den, value.den_pos⟩

private theorem massOf_exact (value : SignedRatio) (nonnegative : value.Nonnegative) :
    (massOf value).toSignedRatio.Equiv value := by
  change (value.num.toNat : Int) * value.den = value.num * value.den
  rw [Int.toNat_of_nonneg nonnegative]

private theorem eventSum_exact (cells : List A) (mass : A → QProb) (event : Event A) :
    (eventSum cells mass event).toSignedRatio.Equiv
      (SignedRatio.listSum (cells.map fun cell => if event cell then (mass cell).toSignedRatio else .zero)) := by
  induction cells with
  | nil => exact SignedRatio.equiv_refl _
  | cons head rest ih =>
    rw [eventSum, QProb.toSignedRatio_add, List.map_cons, SignedRatio.listSum]
    apply SignedRatio.add_congr _ ih
    cases event head
    · simp only [Bool.false_eq_true, if_false]
      change (0 : Int) * 1 = 0 * _
      simp only [Int.zero_mul]
    · simp only [if_true]
      exact SignedRatio.equiv_refl _

private theorem singletonSum [DecidableEq A] (cells : List A) (weights : A → SignedRatio) (cell : A)
    (distinct : cells.Nodup) :
    (SignedRatio.listSum (cells.map fun other => if other = cell then weights other else .zero)).Equiv
      (if cell ∈ cells then weights cell else .zero) := by
  induction cells with
  | nil => simp only [List.map_nil, SignedRatio.listSum, List.not_mem_nil, if_false]
           exact SignedRatio.equiv_refl _
  | cons head rest ih =>
    obtain ⟨absent, tailDistinct⟩ := List.nodup_cons.mp distinct
    by_cases same : head = cell
    · subst head
      simp only [List.map_cons, SignedRatio.listSum, if_pos List.mem_cons_self]
      have tail := ih tailDistinct
      rw [if_neg absent] at tail
      exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) tail) (SignedRatio.add_zero _)
    · have membership : cell ∈ head :: rest ↔ cell ∈ rest := by
        rw [List.mem_cons]
        exact or_iff_right (Ne.symm same)
      simp only [List.map_cons, SignedRatio.listSum, if_neg same, membership]
      exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) (ih tailDistinct))
        (SignedRatio.zero_add _)

private theorem sum_coordinate (cells : List A) (code : A → Fin variables)
    (parameters : Fin variables → SignedRatio) :
    (evaluate (sum (cells.map fun cell => coordinate (code cell))) parameters).Equiv
      (SignedRatio.listSum (cells.map fun cell => parameters (code cell))) := by
  refine SignedRatio.equiv_trans (evaluate_sum _ _) ?_
  rw [List.map_map]
  exact SignedRatio.listSum_map_congr cells _ _ (fun cell => evaluate_coordinate (code cell) parameters)

private def normalizedMass (cells : List A) (distinct : cells.Nodup) (complete : ∀ cell, cell ∈ cells)
    (weights : A → SignedRatio) (nonnegative : ∀ cell, (weights cell).Nonnegative)
    (total : (SignedRatio.listSum (cells.map weights)).Equiv .one) : FiniteQMass A where
  values := cells
  nodup := distinct
  complete := complete
  mass := fun cell => massOf (weights cell)
  normalized := by
    apply (QProb.toSignedRatio_equiv_iff _ _).mp
    have embedded := eventSum_exact cells (fun cell => massOf (weights cell)) topEvent
    exact SignedRatio.equiv_trans embedded
      (SignedRatio.equiv_trans (SignedRatio.listSum_map_congr cells _ weights
        (fun cell => massOf_exact (weights cell) (nonnegative cell))) total)

private theorem normalizedMass_cell [DecidableEq A] (cells : List A) (distinct : cells.Nodup)
    (complete : ∀ cell, cell ∈ cells) (weights : A → SignedRatio)
    (nonnegative : ∀ cell, (weights cell).Nonnegative)
    (total : (SignedRatio.listSum (cells.map weights)).Equiv .one) (cell : A) :
    let mass := normalizedMass cells distinct complete weights nonnegative total
    (mass.toRecord.probVal (FiniteProbRecord.singletonEvent cell)).toSignedRatio.Equiv (weights cell) := by
  dsimp only
  let mass := normalizedMass cells distinct complete weights nonnegative total
  let selected := FiniteProbRecord.singletonEvent cell
  refine SignedRatio.equiv_trans (QProb.toSignedRatio_congr (mass.toRecord_preserves selected)) ?_
  refine SignedRatio.equiv_trans (eventSum_exact cells (fun other => massOf (weights other)) selected) ?_
  have matched := SignedRatio.listSum_map_congr cells
    (fun other => if selected other then (massOf (weights other)).toSignedRatio else .zero)
    (fun other => if other = cell then weights other else .zero) (fun other => by
      by_cases equal : other = cell
      · have yes : selected other = true := decide_eq_true equal
        simpa only [if_pos equal, yes, if_true] using massOf_exact (weights other) (nonnegative other)
      · have no : selected other = false := decide_eq_false equal
        simp only [if_neg equal, no, Bool.false_eq_true, if_false]
        exact SignedRatio.equiv_refl _)
  have single := singletonSum cells weights cell distinct
  rw [if_pos (complete cell)] at single
  exact SignedRatio.equiv_trans matched single

end Mass

/-- The exact constraints imposed on a source-parameter assignment. -/
structure SourceAssignment
    (values : (index : Fin sources) → List (Value index))
    (decEq : (index : Fin sources) → DecidableEq (Value index))
    (code : (index : Fin sources) → Value index → Fin variables)
    (parameters : Fin variables → SignedRatio) : Prop where
  nonnegative : ∀ index, (parameters index).Nonnegative
  normalized : ∀ index, (evaluate (normalization values decEq code index) parameters).Equiv .zero

namespace SourceAssignment

variable {values : (index : Fin sources) → List (Value index)}
variable {decEq : (index : Fin sources) → DecidableEq (Value index)}
variable {code : (index : Fin sources) → Value index → Fin variables}
variable {parameters : Fin variables → SignedRatio}
variable (assignment : SourceAssignment values decEq code parameters)
variable (complete : ∀ index value, value ∈ values index)

include assignment in
private theorem total (index : Fin sources) :
    (SignedRatio.listSum ((statesAt values decEq index).map (fun cell => parameters (code index cell)))).Equiv .one := by
  let states := statesAt values decEq index
  have eqn := assignment.normalized index
  change (evaluate (sub (sum (states.map fun cell => coordinate (code index cell))) (constant SignedRatio.one))
    parameters).Equiv .zero at eqn
  have difference := SignedRatio.equiv_trans (SignedRatio.equiv_symm (evaluate_sub _ _ parameters)) eqn
  have actual := (SignedRatio.sub_equiv_zero_iff _ _).mp difference
  exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (sum_coordinate states (code index) parameters))
    (SignedRatio.equiv_trans actual (evaluate_constant SignedRatio.one parameters))

private def factorMass (index : Fin sources) : FiniteQMass (Value index) := by
  letI : DecidableEq (Value index) := decEq index
  exact normalizedMass (statesAt values decEq index) (deduplicate_nodup _)
    (statesAt_complete values complete decEq index)
    (fun cell => parameters (code index cell)) (fun cell => assignment.nonnegative (code index cell))
    (assignment.total index)

/-- Construct the finite product from the actual reconstructed factor
records, with no denominator bound. -/
def law : IndependentLaw Value :=
  let factor := fun index => (assignment.factorMass complete index).toRecord
  ⟨factor, record sources Value factor, record_rectangular_probVal sources Value factor⟩

theorem cellProbability_exact (index : Fin sources) (cell : Value index) :
    (cellProbability (assignment.law complete) decEq index cell).toSignedRatio.Equiv
      (parameters (code index cell)) := by
  letI : DecidableEq (Value index) := decEq index
  exact normalizedMass_cell (statesAt values decEq index) (deduplicate_nodup _)
    (statesAt_complete values complete decEq index) (fun cell => parameters (code index cell))
    (fun cell => assignment.nonnegative (code index cell)) (assignment.total index) cell

end SourceAssignment
end Thesis.Probability.FiniteProbabilityPolynomial
