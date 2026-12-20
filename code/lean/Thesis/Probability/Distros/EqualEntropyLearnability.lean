import Thesis.Probability.Distros.StochasticLearnability
import Thesis.Probability.Distros.EntropyUniform

/-!
For experiments with equally noisy rows, the expected row entropy
is fixed across priors. An admissible rational prior producing uniform
transcript mass therefore maximizes information. Among admitted priors,
all maxima in this case give that same transcript law.
-/

namespace Thesis.Probability.Distros.StochasticStudy

open FiniteProbRecord ExactLog

variable {H : Type u} {Y : Type v} [DecidableEq Y] (study : StochasticStudy H Y)

theorem conditionalEntropy_constant (prior : Distro H) (cost : ExactLog)
    (fixed : ∀ h, Equiv ((study.row h).entropy study.grid (study.supports h)) cost) :
    Equiv (study.conditionalEntropy prior) cost := by
  let weight := fun entry : H × Nat => (⟨entry.2, prior.record.den, prior.record.den_pos⟩ : QProb)
  have normalized : QProb.Equiv (QProb.listSum (prior.record.atoms.map weight)) QProb.one := by
    have totals (atoms : List (H × Nat)) : (atoms.map Prod.snd).sum = totalMass atoms := by
      induction atoms with
      | nil => rfl
      | cons h t ih => simp only [List.map_cons, List.sum_cons, totalMass, ih]
    have sum := QProb.listSum_mk_same_den prior.record.den prior.record.den_pos (prior.record.atoms.map Prod.snd)
    rw [List.map_map, totals, prior.record.total_mass] at sum
    exact QProb.equiv_trans sum (by simp only [QProb.Equiv, QProb.one, Nat.mul_one, Nat.one_mul])
  have terms := ExactLog.listSum_map_congr prior.record.atoms
    (fun entry => scaleRatio (weight entry) ((study.row entry.1).entropy study.grid (study.supports entry.1)))
    (fun entry => scaleRatio (weight entry) cost)
    (fun entry _ => scaleRatio_value_congr (weight entry) (fixed entry.1))
  have joined := ExactLog.listSum_scaleRatio_weights (prior.record.atoms.map weight) cost
  rw [List.map_map] at joined
  exact equiv_trans terms (equiv_trans joined (equiv_trans (scaleRatio_weight_congr normalized cost)
    (by rw [scaleRatio_one]; exact equiv_refl _)))

/-- Verified optimizer for a class broader than deterministic experiments.
Both a feasible prior and its whole uniform transcript law are supplied
as witnesses. The converse is about the output law. -/
theorem uniform_output_optimal (prior alternative : Distro H) (nonempty : 0 < study.grid.cells.length)
    (cost : ExactLog) (fixed : ∀ h, Equiv ((study.row h).entropy study.grid (study.supports h)) cost)
    (uniform : (study.output prior).SameLaw (study.grid.uniform nonempty)) :
    LE (study.gain alternative) (study.gain prior) ∧
      (Equiv (study.gain alternative) (study.gain prior) ↔
        (study.output alternative).SameLaw (study.grid.uniform nonempty)) := by
  let maxEntropy := log (PositiveRatio.ofNat study.grid.cells.length nonempty)
  let a := (study.output alternative).entropy study.grid (study.output_support alternative)
  let b := (study.output prior).entropy study.grid (study.output_support prior)
  have maxLaw := ((study.output prior).entropy_eq_log_card_iff study.grid (study.output_support prior) nonempty).mpr uniform
  have candidate : Equiv (study.gain alternative) (add a (neg cost)) :=
    add_congr (equiv_refl _) (neg_congr (study.conditionalEntropy_constant alternative cost fixed))
  have best : Equiv (study.gain prior) (add maxEntropy (neg cost)) :=
    add_congr maxLaw (neg_congr (study.conditionalEntropy_constant prior cost fixed))
  have leMax := (study.output alternative).entropy_le_log_card study.grid (study.output_support alternative) nonempty
  have criterion := (study.output alternative).entropy_eq_log_card_iff study.grid (study.output_support alternative) nonempty
  refine ⟨(le_congr candidate best).mpr ((add_le_add_right_iff _ _ _).mpr leMax), ?_⟩
  have cancel : Equiv (add a (neg cost)) (add maxEntropy (neg cost)) ↔ Equiv a maxEntropy := by
    rw [equiv_iff_le, equiv_iff_le]
    exact and_congr (add_le_add_right_iff _ _ _) (add_le_add_right_iff _ _ _)
  constructor
  · intro equality
    exact criterion.mp (cancel.mp (equiv_trans (equiv_symm candidate) (equiv_trans equality best)))
  · intro equal
    exact equiv_trans candidate (equiv_trans (cancel.mpr (criterion.mpr equal)) (equiv_symm best))

end Thesis.Probability.Distros.StochasticStudy
