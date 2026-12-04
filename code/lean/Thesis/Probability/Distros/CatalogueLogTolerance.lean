import Thesis.Probability.Distros.CatalogueLogCoverage

/-!
# Choose enough bins for a requested conditional cell tolerance

A finite catalogue supplies an explicit lower bound on every positive
evidence coefficient. One divided by the sum of all the coefficient
denominators plus one is sufficient. The sum of evidence coefficients
is bounded by the number of tuples. We use both bounds to size the
grid before any feasibility search. These are bounds on fixed
catalogue probabilities, independent of the model's evidence mass.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct RelativeLogBins

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)
variable (evidence : Event (Assignment n Value))

private def evidenceDenSum : Nat :=
  (problem.catalogueTuples.map (fun s => (problem.catalogueEventMass evidence s).den)).sum + 1

private theorem evidenceDenSum_positive : 0 < problem.evidenceDenSum evidence :=
  Nat.succ_pos _

private theorem nat_le_sum_of_mem (values : List Nat) (d : Nat) (present : d ∈ values) : d ≤ values.sum := by
  induction values with
  | nil => exact False.elim (List.not_mem_nil present)
  | cons first rest ih =>
    rcases List.mem_cons.mp present with same | later
    · subst first
      exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

private theorem catalogue_floor (s : problem.CatalogueTuple) (supported : 0 < (problem.catalogueEventMass evidence s).num) :
    QProb.LE ⟨1, problem.evidenceDenSum evidence, problem.evidenceDenSum_positive evidence⟩
      (problem.catalogueEventMass evidence s) := by
  change 1 * (problem.catalogueEventMass evidence s).den ≤
    (problem.catalogueEventMass evidence s).num * problem.evidenceDenSum evidence
  have below := nat_le_sum_of_mem
    (problem.catalogueTuples.map (fun s => (problem.catalogueEventMass evidence s).den))
    (problem.catalogueEventMass evidence s).den (List.mem_map.mpr ⟨s, problem.mem_catalogueTuples s, rfl⟩)
  rw [Nat.one_mul]
  exact Nat.le_trans (Nat.le_trans below (Nat.le_succ _)) (Nat.le_mul_of_pos_left _ supported)

private theorem sum_const_one (values : List A) :
    QProb.Equiv (QProb.listSum (values.map fun _ => QProb.one)) (QProb.ofNat values.length) := by
  induction values with
  | nil => rfl
  | cons _ rest ih =>
    exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih)
      (by simp only [QProb.Equiv, QProb.one, QProb.ofNat, QProb.add, List.length_cons, Nat.mul_one, Nat.add_comm])

private theorem evidence_total_le :
    QProb.LE (QProb.listSum (problem.catalogueTuples.map (problem.catalogueEventMass evidence)))
      (QProb.ofNat problem.catalogueTuples.length) := by
  refine QProb.le_congr (QProb.equiv_refl _) (sum_const_one _) (QProb.listSum_map_mono _ _ _ (fun s _ => ?_))
  exact ((⟨record n Value (fun i => problem.catalogueRecord i (s i))⟩ : Distro _).probVal_bounds evidence).2

private def coverageSize (tolerance : QProb) : Nat :=
  2 * (problem.catalogueTuples.length + 1) * problem.evidenceDenSum evidence * tolerance.den

private theorem coverageSize_positive (tolerance : QProb) : 0 < problem.coverageSize evidence tolerance :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _))
    (problem.evidenceDenSum_positive evidence)) tolerance.den_pos

def coverageGrid (tolerance : QProb) : Grid :=
  let size := problem.coverageSize evidence tolerance
  ⟨size + 1, size.log2 + 1, by have := problem.coverageSize_positive evidence tolerance; omega⟩

private theorem coverageGrid_error (tolerance : QProb) :
    QProb.LE (problem.coverageGrid evidence tolerance).error
      ⟨1, problem.coverageSize evidence tolerance, problem.coverageSize_positive evidence tolerance⟩ := by
  unfold Grid.error
  split
  · simp only [Grid.regularError, coverageGrid, QProb.LE, Nat.add_sub_cancel, Nat.one_mul, Nat.le_refl]
  · change 1 * problem.coverageSize evidence tolerance ≤
      1 * (2 ^ ((problem.coverageSize evidence tolerance).log2 + 1))
    simpa only [Nat.one_mul] using Nat.le_of_lt (Nat.lt_log2_self (n := problem.coverageSize evidence tolerance))

private theorem div_le_of_le_mul (a b c : QProb) (positive : 0 < b.num)
    (bound : QProb.LE a (QProb.mul b c)) : QProb.LE (QProb.div a b positive) c := by
  simpa only [QProb.LE, QProb.mul, QProb.div, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound

/-- The selected grid pays for the worst-case error of both normalized
readout probabilities with the same rational tolerance. -/
theorem coverageGrid_readout_error (tolerance : QProb) (positive : 0 < tolerance.num)
    (pivot : problem.CatalogueTuple) (supported : 0 < (problem.catalogueEventMass evidence pivot).num) :
    let grid := problem.coverageGrid evidence tolerance
    let error := QProb.mul grid.error (QProb.listSum (problem.catalogueTuples.map (problem.catalogueEventMass evidence)))
    QProb.LE (QProb.div (QProb.add error error) (problem.catalogueEventMass evidence pivot) supported) tolerance := by
  dsimp only
  apply div_le_of_le_mul
  let size := problem.coverageSize evidence tolerance
  let delta : QProb := ⟨1, size, problem.coverageSize_positive evidence tolerance⟩
  let floor : QProb := ⟨1, problem.evidenceDenSum evidence, problem.evidenceDenSum_positive evidence⟩
  let count := problem.catalogueTuples.length
  have errorBound := QProb.mul_le_mul (problem.coverageGrid_error evidence tolerance) (problem.evidence_total_le evidence)
  refine QProb.le_trans (QProb.add_le_add errorBound errorBound) ?_
  have doubled : QProb.LE (QProb.add (QProb.mul delta (QProb.ofNat count)) (QProb.mul delta (QProb.ofNat count)))
      (QProb.mul floor tolerance) := by
    refine QProb.le_congr (QProb.mul_add_distrib delta (QProb.ofNat count) (QProb.ofNat count))
      (QProb.equiv_refl _) ?_
    simp only [QProb.LE, QProb.mul, QProb.add, QProb.ofNat, floor, delta, Nat.mul_one, Nat.one_mul]
    have countBound : count + count ≤ 2 * (count + 1) := by
      rw [Nat.two_mul]
      exact Nat.add_le_add (Nat.le_succ _) (Nat.le_succ _)
    calc
      (count + count) * (problem.evidenceDenSum evidence * tolerance.den) ≤
        (2 * (count + 1)) * (problem.evidenceDenSum evidence * tolerance.den) :=
        Nat.mul_le_mul_right _ countBound
      _ = size := by simp only [size, count, coverageSize, Nat.mul_assoc]
      _ ≤ tolerance.num * size := Nat.le_mul_of_pos_left _ positive
  exact QProb.le_trans doubled (QProb.mul_le_mul (problem.catalogue_floor evidence pivot supported) (QProb.le_refl _))

end Thesis.Probability.Distros.IndependentMomentProblem
