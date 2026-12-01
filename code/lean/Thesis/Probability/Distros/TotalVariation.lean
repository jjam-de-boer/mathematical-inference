import Thesis.Probability.Distros.EntropyGibbs
import Thesis.Probability.QProbOrder

/-!
# Exact total variation on finite supporting grids

Subtract the two singleton numerators after giving both laws a common
denominator. Summing the nonnegative excess of the first law yields
total variation. The maximizing event selects exactly those cells
where the first law has at least as much mass as the second. Its
complement accounts for the opposite direction of the event bound.

The calculation uses aggregated PMFs, so duplicate atoms and null
outliers in the original records carry no extra mass.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

variable {A : Type u} [DecidableEq A]

private def leftCount (μ ν : Distro A) (value : A) : Nat := (μ.pmf value).num * ν.record.den
private def rightCount (μ ν : Distro A) (value : A) : Nat := (ν.pmf value).num * μ.record.den

def Distro.totalVariation (μ ν : Distro A) (grid : EntropyGrid A) : QProb :=
  ⟨(grid.cells.map (fun value => leftCount μ ν value - rightCount μ ν value)).sum,
    μ.record.den * ν.record.den, Nat.mul_pos μ.record.den_pos ν.record.den_pos⟩

/-- The finite event that attains the largest directed probability
difference. Including tied cells does not alter that difference. -/
def Distro.variationEvent (μ ν : Distro A) : Event A :=
  fun value => decide (rightCount μ ν value ≤ leftCount μ ν value)

theorem Distro.event_numerator_on_grid (law : Distro A) (grid : EntropyGrid A)
    (supported : law.AlmostSurely (fun value => value ∈ grid.cells)) (event : Event A) :
    (law.record.probVal event).num =
      ((grid.cells.filter event).map (fun value => (law.pmf value).num)).sum := by
  let selected := grid.cells.filter event
  have compare := law.probVal_congr_positive event (membershipEvent selected) (fun atom member weight => by
    unfold membershipEvent
    have listed := supported atom member weight
    cases chosen : event atom.1 <;> simp [selected, List.mem_filter, listed, chosen])
  have aggregate := law.record.probVal_membership_equiv_listSum selected
    (List.Sublist.nodup List.filter_sublist grid.distinct)
  have common := QProb.listSum_mk_same_den law.record.den law.record.den_pos
    (selected.map (fun value => (law.pmf value).num))
  rw [List.map_map] at common
  have normalized := QProb.equiv_trans compare (QProb.equiv_trans aggregate common)
  exact Nat.eq_of_mul_eq_mul_right law.record.den_pos normalized

private theorem scale_counts (cells : List A) (law : Distro A) (scale : Nat) :
    (cells.map fun value => (law.pmf value).num * scale).sum =
      (cells.map fun value => (law.pmf value).num).sum * scale := by
  induction cells with
  | nil => simp
  | cons value others ih => simp [ih, Nat.add_mul]

private theorem directed_count_bound (μ ν : Distro A) (grid : EntropyGrid A)
    (first : μ.AlmostSurely (fun value => value ∈ grid.cells))
    (second : ν.AlmostSurely (fun value => value ∈ grid.cells)) (event : Event A) :
    (μ.record.probVal event).num * ν.record.den ≤
      (ν.record.probVal event).num * μ.record.den + (μ.totalVariation ν grid).num := by
  rw [μ.event_numerator_on_grid grid first event, ν.event_numerator_on_grid grid second event,
    ← scale_counts _ μ ν.record.den, ← scale_counts _ ν μ.record.den]
  change ((grid.cells.filter event).map (leftCount μ ν)).sum ≤
    ((grid.cells.filter event).map (rightCount μ ν)).sum +
      (grid.cells.map fun value => leftCount μ ν value - rightCount μ ν value).sum
  induction grid.cells with
  | nil => simp
  | cons value rest ih =>
      cases chosen : event value <;>
        simp only [List.filter_cons, chosen, Bool.false_eq_true, if_false, if_true,
          List.map_cons, List.sum_cons] <;> omega

private theorem complement_counts (μ ν : Distro A) (event : Event A) :
    (μ.record.probVal event).num * ν.record.den +
      (μ.record.probVal (fun value => !event value)).num * ν.record.den = μ.record.den * ν.record.den := by
  have mass := eventMass_add_complement μ.record.atoms event
  change eventMass μ.record.atoms event * ν.record.den +
    eventMass μ.record.atoms (fun value => !event value) * ν.record.den = _
  rw [← Nat.add_mul, mass, μ.record.total_mass]

/-- Total variation bounds the change in either direction for every
Boolean event, with no restriction on the event's null states. -/
theorem Distro.event_change_le_totalVariation (μ ν : Distro A) (grid : EntropyGrid A)
    (first : μ.AlmostSurely (fun value => value ∈ grid.cells))
    (second : ν.AlmostSurely (fun value => value ∈ grid.cells)) (event : Event A) :
    QProb.LE (μ.record.probVal event) (QProb.add (ν.record.probVal event) (μ.totalVariation ν grid)) ∧
      QProb.LE (ν.record.probVal event) (QProb.add (μ.record.probVal event) (μ.totalVariation ν grid)) := by
  let denominator := μ.record.den * ν.record.den
  have positive : 0 < denominator := Nat.mul_pos μ.record.den_pos ν.record.den_pos
  let p : QProb := ⟨(μ.record.probVal event).num * ν.record.den, denominator, positive⟩
  let q : QProb := ⟨(ν.record.probVal event).num * μ.record.den, denominator, positive⟩
  have own : QProb.Equiv (μ.record.probVal event) p := by
    simp only [p, denominator, QProb.Equiv, probVal]
    ac_rfl
  have other : QProb.Equiv (ν.record.probVal event) q := by
    simp only [q, denominator, QProb.Equiv, probVal]
    ac_rfl
  have forward := directed_count_bound μ ν grid first second event
  have reverse : q.num ≤ p.num + (μ.totalVariation ν grid).num := by
    have bound := directed_count_bound μ ν grid first second (fun value => !event value)
    have left := complement_counts μ ν event
    have right := complement_counts ν μ event
    rw [Nat.mul_comm ν.record.den μ.record.den] at right
    dsimp only [p, q]
    omega
  have order (left right : QProb) (leftDen : left.den = denominator) (rightDen : right.den = denominator)
      (numerators : left.num ≤ right.num + (μ.totalVariation ν grid).num) :
      QProb.LE left (QProb.add right (μ.totalVariation ν grid)) := by
    have addNumerators : QProb.Equiv (QProb.add right (μ.totalVariation ν grid))
        ⟨right.num + (μ.totalVariation ν grid).num, denominator, positive⟩ := by
      have canonical := QProb.add_mk_same_den denominator positive right.num (μ.totalVariation ν grid).num
      have same : right = ⟨right.num, denominator, positive⟩ := by cases right; simp_all
      simpa only [← same] using canonical
    apply QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm addNumerators)
    change left.num * denominator ≤ (right.num + (μ.totalVariation ν grid).num) * left.den
    rw [leftDen]
    exact Nat.mul_le_mul_right _ numerators
  exact ⟨QProb.le_congr (QProb.equiv_symm own) (QProb.add_congr (QProb.equiv_symm other) (QProb.equiv_refl _))
      (order p q rfl rfl forward),
    QProb.le_congr (QProb.equiv_symm other) (QProb.add_congr (QProb.equiv_symm own) (QProb.equiv_refl _))
      (order q p rfl rfl reverse)⟩

/-- The selected event actually attains total variation, so the exact
event bound is sharp over all Boolean events on the declared domain. -/
theorem Distro.totalVariation_attained (μ ν : Distro A) (grid : EntropyGrid A)
    (first : μ.AlmostSurely (fun value => value ∈ grid.cells))
    (second : ν.AlmostSurely (fun value => value ∈ grid.cells)) :
    QProb.Equiv (μ.record.probVal (μ.variationEvent ν))
      (QProb.add (ν.record.probVal (μ.variationEvent ν)) (μ.totalVariation ν grid)) := by
  let event := μ.variationEvent ν
  have counts : (μ.record.probVal event).num * ν.record.den =
      (ν.record.probVal event).num * μ.record.den + (μ.totalVariation ν grid).num := by
    rw [μ.event_numerator_on_grid grid first event, ν.event_numerator_on_grid grid second event,
      ← scale_counts _ μ ν.record.den, ← scale_counts _ ν μ.record.den]
    change ((grid.cells.filter event).map (leftCount μ ν)).sum =
      ((grid.cells.filter event).map (rightCount μ ν)).sum +
        (grid.cells.map fun value => leftCount μ ν value - rightCount μ ν value).sum
    induction grid.cells with
    | nil => simp
    | cons value rest ih =>
        by_cases ordered : rightCount μ ν value ≤ leftCount μ ν value <;>
          simp only [event, variationEvent, List.filter_cons, ordered, decide_true, decide_false,
            Bool.false_eq_true, if_false, if_true,
            List.map_cons, List.sum_cons] at ih ⊢ <;> omega
  change QProb.Equiv ⟨(μ.record.probVal event).num, μ.record.den, μ.record.den_pos⟩
    (QProb.add ⟨(ν.record.probVal event).num, ν.record.den, ν.record.den_pos⟩ (μ.totalVariation ν grid))
  simp only [QProb.Equiv, QProb.add, Distro.totalVariation] at counts ⊢
  have multiplied := congrArg (fun n => n * (μ.record.den * ν.record.den)) counts
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at multiplied ⊢
  exact multiplied

end Thesis.Probability.Distros
