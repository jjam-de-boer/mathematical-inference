import Thesis.Probability.Distros.RelativeEntropySupport

/-!
# Grouping finite relative entropy by semantic class

Every branch carries the mass of its class and the probabilities conditional
on that class. The product identity below separates the comparison of the
class masses from the comparison inside the class. A null observed class
has no conditional contribution. A positive observed cell with a null
reference is excluded by a separate support premise.
-/

namespace Thesis.Probability.Distros

/-- Finite part of a single KL contribution. The support premise at the
call site excludes positive observed mass over a zero reference. -/
def finiteKLTerm (observed reference : QProb) : ExactLog :=
  if positive : 0 < reference.num then relativeEntropyTerm observed reference positive
  else ExactLog.zero

theorem finiteKLTerm_of_zero (observed reference : QProb) (zero : observed.num = 0) :
    finiteKLTerm observed reference = ExactLog.zero := by
  unfold finiteKLTerm
  split
  · exact relativeEntropyTerm_zero_num _ _ _ zero
  · rfl

theorem finiteKLTerm_congr {p q p' q' : QProb} (observed : QProb.Equiv p p')
    (reference : QProb.Equiv q q') : ExactLog.Equiv (finiteKLTerm p q) (finiteKLTerm p' q') := by
  by_cases positive : 0 < q.num
  · have other := (QProb.equiv_num_pos_iff reference).mp positive
    simp only [finiteKLTerm, dif_pos positive, dif_pos other]
    exact relativeEntropyTerm_congr observed reference positive other
  · have other := fun h => positive ((QProb.equiv_num_pos_iff reference).mpr h)
    simp only [finiteKLTerm, dif_neg positive, dif_neg other]
    exact ExactLog.equiv_refl _

private theorem scale_zero_mass (mass : QProb) (zero : mass.num = 0) (value : ExactLog) :
    ExactLog.Equiv (ExactLog.scaleRatio mass value) ExactLog.zero :=
  ExactLog.equiv_trans
    (ExactLog.scaleRatio_weight_congr (q := QProb.zero)
      (by simp [QProb.Equiv, QProb.zero, zero]) value)
    (ExactLog.scaleRatio_zero_weight value)

/-- At a single cell, factor the observed and reference masses along the
same two stages. The conditional factors are allowed to be zero. -/
theorem finiteKLTerm_mul (p q a b : QProb) (outer : 0 < p.num → 0 < q.num)
    (inner : 0 < a.num → 0 < b.num) :
    ExactLog.Equiv (finiteKLTerm (QProb.mul p a) (QProb.mul q b))
      (ExactLog.add (ExactLog.scaleRatio a (finiteKLTerm p q))
        (ExactLog.scaleRatio p (finiteKLTerm a b))) := by
  by_cases hp : 0 < p.num
  · by_cases ha : 0 < a.num
    · have hq := outer hp
      have hb := inner ha
      have hpa : 0 < (QProb.mul p a).num := Nat.mul_pos hp ha
      have hqb : 0 < (QProb.mul q b).num := Nat.mul_pos hq hb
      simp only [finiteKLTerm, dif_pos hq, dif_pos hb, dif_pos hqb,
        relativeEntropyTerm, dif_pos hp, dif_pos ha, dif_pos hpa]
      have ratio : PositiveRatio.Equiv (relativeRatio (QProb.mul p a) (QProb.mul q b) hqb)
          (PositiveRatio.mul (relativeRatio p q hq) (relativeRatio a b hb)) := by
        simp only [relativeRatio, dif_pos hp, dif_pos ha, dif_pos (Nat.mul_pos hp ha),
          PositiveRatio.inv, PositiveRatio.Equiv, PositiveRatio.mul, PositiveRatio.toQProb, QProb.Equiv, QProb.mul]
        ac_rfl
      have logged := (ExactLog.log_equiv_log_iff _ _).mpr ratio
      rw [← ExactLog.log_mul] at logged
      simp only [relativeRatio, dif_pos hpa, dif_pos hp, dif_pos ha] at logged
      refine ExactLog.equiv_trans (ExactLog.scaleRatio_value_congr _ logged) ?_
      refine ExactLog.equiv_trans (ExactLog.scaleRatio_add_value ..) (ExactLog.add_congr ?_ ?_)
      · rw [ExactLog.scaleRatio_mul]
        exact ExactLog.scaleRatio_weight_congr (QProb.mul_comm p a) _
      · rw [ExactLog.scaleRatio_mul]
        exact ExactLog.equiv_refl _
    · have zero := Nat.eq_zero_of_not_pos ha
      rw [finiteKLTerm_of_zero _ _ (by simp [QProb.mul, zero]), finiteKLTerm_of_zero a b zero]
      exact ExactLog.equiv_symm (by
        simpa only [ExactLog.zero_add] using ExactLog.add_congr
          (scale_zero_mass a zero (finiteKLTerm p q)) (ExactLog.scaleRatio_zero_value p))
  · have zero := Nat.eq_zero_of_not_pos hp
    rw [finiteKLTerm_of_zero _ _ (by simp [QProb.mul, zero]), finiteKLTerm_of_zero p q zero]
    exact ExactLog.equiv_symm (by
      simpa only [ExactLog.zero_add] using ExactLog.add_congr
        (ExactLog.scaleRatio_zero_value a) (scale_zero_mass p zero (finiteKLTerm a b)))

/-- The two columns describe the same finite list of cells. -/
def finiteKLSum (cells : List (QProb × QProb)) : ExactLog :=
  ExactLog.listSum (cells.map fun cell => finiteKLTerm cell.1 cell.2)

/-- The conditional observed column has total one. A null observed class
may use any normalized conditional column on its available cells, since
its entire within-class term is weighted by zero. -/
theorem finiteKLSum_scale (p q : QProb) (cells : List (QProb × QProb))
    (outer : 0 < p.num → 0 < q.num)
    (inner : ∀ cell ∈ cells, 0 < cell.1.num → 0 < cell.2.num)
    (normalized : QProb.Equiv (QProb.listSum (cells.map Prod.fst)) QProb.one) :
    ExactLog.Equiv (finiteKLSum (cells.map fun cell => (QProb.mul p cell.1, QProb.mul q cell.2)))
      (ExactLog.add (finiteKLTerm p q) (ExactLog.scaleRatio p (finiteKLSum cells))) := by
  let base := finiteKLTerm p q
  let conditional := fun cell : QProb × QProb => finiteKLTerm cell.1 cell.2
  have split := ExactLog.listSum_map_congr cells
    (fun cell => finiteKLTerm (QProb.mul p cell.1) (QProb.mul q cell.2))
    (fun cell => ExactLog.add (ExactLog.scaleRatio cell.1 base) (ExactLog.scaleRatio p (conditional cell)))
    (fun cell member => finiteKLTerm_mul p q cell.1 cell.2 outer (inner cell member))
  have distributed := ExactLog.listSum_map_add cells
    (fun cell => ExactLog.scaleRatio cell.1 base) (fun cell => ExactLog.scaleRatio p (conditional cell))
  have first := ExactLog.listSum_scaleRatio_weights (cells.map Prod.fst) base
  rw [List.map_map] at first
  have normalizedWeight := ExactLog.scaleRatio_weight_congr normalized base
  rw [ExactLog.scaleRatio_one] at normalizedWeight
  have second := ExactLog.listSum_scaleRatio (cells.map conditional) p
  rw [List.map_map] at second
  exact ExactLog.equiv_trans (by simpa only [finiteKLSum, List.map_map] using split)
    (ExactLog.equiv_trans distributed (ExactLog.add_congr (ExactLog.equiv_trans first normalizedWeight) second))

end Thesis.Probability.Distros
