import Thesis.Examples.FinitePrior
import Thesis.Probability.Distros.EntropyUniform

/-!
Symmetry under every reversible renaming forces equal cell weights on
a complete finite grid. This theorem uses the same fact phrased as
equal singleton assessments, and refutes any choice that also asks
uniformity to commute with the three-to-two merger.
-/

namespace Thesis.Examples.FinitePrior

open Probability Probability.Distros FiniteProbRecord

private def allFine : EntropyGrid (Fin 3) := ⟨[0, 1, 2], by decide⟩
private def allCoarse : EntropyGrid Bool := ⟨[false, true], by decide⟩
private def merge (d : Fin 3) : Bool := d.val != 0

private theorem eq_num {X : Type u} [DecidableEq X] (p : Distro X) (x y : X)
    (same : QProb.Equiv (p.pmf x) (p.pmf y)) : (p.pmf x).num = (p.pmf y).num :=
  Nat.eq_of_mul_eq_mul_right p.record.den_pos same

private theorem fine_uniform (p : Distro (Fin 3)) (symmetric : ∀ a b, QProb.Equiv (p.pmf a) (p.pmf b)) :
    p.SameLaw (allFine.uniform (by decide)) := by
  have complete : ∀ i : Fin 3, i ∈ allFine.cells := by decide +kernel
  have normalized := p.pmf_grid_numerator_sum allFine (fun atom _ _ => complete atom.1)
  apply Distro.sameLaw_of_pmf
  intro i
  rw [allFine.uniform_pmf (by decide) i (complete i)]
  change (p.pmf i).num * 3 = 1 * p.record.den
  rw [Nat.one_mul, ← normalized]
  change (p.pmf i).num * 3 = (p.pmf 0).num + ((p.pmf 1).num + ((p.pmf 2).num + 0))
  rw [eq_num p 0 i (symmetric 0 i), eq_num p 1 i (symmetric 1 i), eq_num p 2 i (symmetric 2 i)]
  rw [Nat.add_zero, Nat.mul_succ, Nat.mul_succ, Nat.mul_one, Nat.add_assoc]

private theorem coarse_uniform (q : Distro Bool) (symmetric : ∀ a b, QProb.Equiv (q.pmf a) (q.pmf b)) :
    q.SameLaw (allCoarse.uniform (by decide)) := by
  have complete (i : Bool) : i ∈ allCoarse.cells := by cases i <;> decide
  have normal := q.pmf_grid_numerator_sum allCoarse (fun atom _ _ => complete atom.1)
  apply Distro.sameLaw_of_pmf
  intro i
  rw [allCoarse.uniform_pmf (by decide) i (complete i)]
  change (q.pmf i).num * 2 = 1 * q.record.den
  rw [Nat.one_mul, ← normal]
  change (q.pmf i).num * 2 = (q.pmf false).num + ((q.pmf true).num + 0)
  rw [eq_num q false i (symmetric false i), eq_num q true i (symmetric true i), Nat.add_zero, Nat.mul_succ, Nat.mul_one]

/-- Equal treatment of every elementary label at both resolutions is
incompatible with preserving the law through the merger. -/
theorem symmetric_merger_impossible (fine : Distro (Fin 3)) (coarse : Distro Bool)
    (symmetricFine : ∀ a b, QProb.Equiv (fine.pmf a) (fine.pmf b))
    (symmetricCoarse : ∀ a b, QProb.Equiv (coarse.pmf a) (coarse.pmf b)) :
    ¬ (fine.map merge).SameLaw coarse := by
  intro agree
  have fineLaw := fine_uniform fine symmetricFine
  have coarseLaw := coarse_uniform coarse symmetricCoarse
  have wrong : ((allFine.uniform (by decide)).map merge).SameLaw (allCoarse.uniform (by decide)) := by
    intro event
    exact QProb.equiv_trans ((allFine.uniform (by decide)).map_probVal merge event) <|
      QProb.equiv_trans (QProb.equiv_symm (fineLaw _)) <|
      QProb.equiv_trans (QProb.equiv_symm (fine.map_probVal merge event)) <|
      QProb.equiv_trans (agree event) (coarseLaw event)
  exact uniform_merge_changes_law wrong

end Thesis.Examples.FinitePrior
