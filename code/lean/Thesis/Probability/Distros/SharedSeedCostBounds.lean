import Thesis.Probability.Distros.EntropyDominantMass
import Thesis.Probability.Distros.SharedSeedAcceptance
import Thesis.Probability.Distros.ConditionalInformation
import Thesis.Probability.ExactLogConvex

/-!
# Entropy bounds for a finite shared seed law

For positive masses bounded by `t`, each surprisal is at least
`log₂(1/t)`. Integrating uses normalization and still admits null
entries. The same proof instantly gives the entropy-zero characterization
once we take the largest mass on the finite grid.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

/-- An upper bound on the mass of every seed label gives a lower bound
on entropy in bits, independent of the number of grid cells. -/
theorem Protocol.log_inv_cap_le_cost [DecidableEq Z] (model : Protocol Z n) (cap : QProb)
    (positive : 0 < cap.num) (bound : ∀ z ∈ model.grid.cells, QProb.LE (model.seed.pmf z) cap) :
    ExactLog.LE (ExactLog.log (PositiveRatio.inv ⟨cap.num, cap.den, positive, cap.den_pos⟩))
      model.cost := by
  let masses := model.grid.cells.map model.seed.pmf
  let log := ExactLog.log (PositiveRatio.inv ⟨cap.num, cap.den, positive, cap.den_pos⟩)
  have normalized : QProb.Equiv (QProb.listSum masses) QProb.one :=
    model.seed.pmf_grid_normalization model.grid model.support
  have estimate := entropySum_cap masses ⟨cap.num, cap.den, positive, cap.den_pos⟩ (fun q included => by
    obtain ⟨z, listed, rfl⟩ := List.mem_map.mp included
    exact bound z listed)
  have collapse := ExactLog.scaleRatio_weight_congr normalized log
  rw [ExactLog.scaleRatio_one] at collapse
  have cost : entropySum masses = model.cost := by
    simp only [Protocol.cost, Distro.entropy, entropySum, masses, List.map_map, Function.comp_def]
  rw [cost] at estimate
  exact (ExactLog.le_congr collapse (ExactLog.equiv_refl _)).mp estimate

private theorem exists_maximum_mass (masses : List QProb) (nonempty : masses ≠ []) :
    ∃ p ∈ masses, ∀ q ∈ masses, QProb.LE q p := by
  induction masses with
  | nil => exact False.elim (nonempty rfl)
  | cons head rest ih =>
    cases rest with
    | nil =>
      refine ⟨head, by simp, fun q member => ?_⟩
      simp only [List.mem_singleton] at member
      exact member ▸ QProb.le_refl _
    | cons next tail =>
      obtain ⟨p, present, upper⟩ := ih (by simp)
      rcases Nat.le_total (p.num * head.den) (head.num * p.den) with less | greater
      · refine ⟨head, by simp, fun q member => ?_⟩
        rcases List.mem_cons.mp member with rfl | inRest
        · exact QProb.le_refl _
        · exact QProb.le_trans (upper q inRest) less
      · refine ⟨p, List.mem_cons_of_mem _ present, fun q member => ?_⟩
        rcases List.mem_cons.mp member with rfl | inRest
        · exact greater
        · exact upper q inRest

theorem Protocol.exists_largest_mass [DecidableEq Z] (model : Protocol Z n) :
    ∃ z ∈ model.grid.cells, 0 < (model.seed.pmf z).num ∧
      ∀ other ∈ model.grid.cells, QProb.LE (model.seed.pmf other) (model.seed.pmf z) := by
  let masses := model.grid.cells.map model.seed.pmf
  have normalized : QProb.Equiv (QProb.listSum masses) QProb.one :=
    model.seed.pmf_grid_normalization model.grid model.support
  have nonzero : 0 < (QProb.listSum masses).num :=
    (QProb.equiv_num_pos_iff normalized).mpr (by decide)
  have nonempty : masses ≠ [] := by
    intro empty
    rw [empty] at nonzero
    exact (Nat.not_lt_zero _) nonzero
  obtain ⟨p, included, upper⟩ := exists_maximum_mass masses nonempty
  have positive : 0 < p.num := by
    by_cases live : 0 < p.num
    · exact live
    · have zero := Nat.eq_zero_of_not_pos live
      have allZero : ∀ q ∈ masses, QProb.Equiv q QProb.zero := by
        intro q member
        have compared := upper q member
        unfold QProb.LE at compared
        rw [zero, Nat.zero_mul] at compared
        have product := Nat.eq_zero_of_le_zero compared
        have qZero := (Nat.mul_eq_zero.mp product).resolve_right (Nat.ne_of_gt p.den_pos)
        simp [QProb.Equiv, QProb.zero, qZero]
      have sumZero (entries : List QProb) (zeros : ∀ q ∈ entries, QProb.Equiv q QProb.zero) :
          QProb.Equiv (QProb.listSum entries) QProb.zero := by
        induction entries with
        | nil => exact QProb.equiv_refl _
        | cons h t ih =>
          exact QProb.equiv_trans (QProb.add_congr (zeros h (List.mem_cons_self ..))
            (ih (fun q member => zeros q (List.mem_cons_of_mem _ member)))) (QProb.add_zero _)
      exact False.elim ((Nat.not_lt_zero _) ((QProb.equiv_num_pos_iff (sumZero masses allZero)).mp nonzero))
  obtain ⟨z, listed, rfl⟩ := List.mem_map.mp included
  exact ⟨z, listed, positive, fun other member => upper _ (List.mem_map_of_mem member)⟩

/-- A zero-cost seed has a single label with probability one.
This does not require the raw record to have a single atom. -/
theorem Protocol.exists_pmf_one_of_cost_zero [DecidableEq Z] (model : Protocol Z n)
    (free : ExactLog.Equiv model.cost ExactLog.zero) :
    ∃ z ∈ model.grid.cells, QProb.Equiv (model.seed.pmf z) QProb.one := by
  obtain ⟨z, listed, positive, maximum⟩ := model.exists_largest_mass
  refine ⟨z, listed, ?_⟩
  let p := model.seed.pmf z
  have lower := model.log_inv_cap_le_cost p positive maximum
  have bound := (ExactLog.le_congr (ExactLog.equiv_refl _) free).mp lower
  have inverseBound := (ExactLog.log_le_log_iff
    (PositiveRatio.inv ⟨p.num, p.den, positive, p.den_pos⟩) PositiveRatio.one).mp bound
  change p.den * 1 ≤ 1 * p.num at inverseBound
  apply QProb.equiv_of_le_of_le
  · exact model.seed.record.probVal_le_one (singletonEvent z)
  · simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using inverseBound

end Thesis.Probability.Distros.SharedSeedAcceptance
