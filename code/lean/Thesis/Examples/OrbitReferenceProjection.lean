import Thesis.Probability.Distros.RelativeEntropyReferenceLift
import Thesis.Probability.Distros.Reweight

/-!
# Averaging and KL projection can assign different orbit masses

The two-element symmetry exchanges the first two cells and fixes the
third. Averaging the reference `(9,1,4)/14` preserves orbit mass `5/7`.
The unique relative-entropy minimizer among invariant laws has weights
`(3,3,4)/10`, so that orbit receives `3/5`. The latter comparison uses
exact logarithms and applies also when a candidate has a null cell.
-/

namespace Thesis.Examples.OrbitReferenceProjection

open Probability Probability.Distros
open ExactLog

private def grid : EntropyGrid (Fin 3) := ⟨[0, 1, 2], by decide⟩

private def original : Distro (Fin 3) :=
  ofWeightedAtoms [(0, 9), (1, 1), (2, 4)] (by decide)

private def arithmetic : Distro (Fin 3) :=
  ofWeightedAtoms [(0, 5), (1, 5), (2, 4)] (by decide)

private def geometric : Distro (Fin 3) :=
  ofWeightedAtoms [(0, 3), (1, 3), (2, 4)] (by decide)

private theorem full_grid : ∀ i : Fin 3, i ∈ grid.cells := by decide +kernel

private theorem covers (p : Distro (Fin 3)) : p.AlmostSurely (fun i => i ∈ grid.cells) :=
  fun atom _ _ => full_grid atom.1

private theorem original_positive : original.GridPositive grid := by
  change ∀ i ∈ grid.cells, 0 < (original.pmf i).num
  decide +kernel
private theorem geometric_positive : geometric.GridPositive grid := by
  change ∀ i ∈ grid.cells, 0 < (geometric.pmf i).num
  decide +kernel

private def difference (i : Fin 3) : ExactLog :=
  sub (referenceLogScore (original.pmf i)) (referenceLogScore (geometric.pmf i))

private def shift : ExactLog := log ⟨7, 5, by decide, by decide⟩

private theorem paired_difference : Equiv (add (difference 0) (difference 1)) (add shift shift) := by
  decide +kernel

private theorem fixed_difference : Equiv (difference 2) shift := by decide +kernel

private theorem pair_weight (p q : QProb) (equal : QProb.Equiv p q) :
    Equiv (add (scaleRatio p (difference 0)) (scaleRatio q (difference 1)))
      (scaleRatio (QProb.add p q) shift) := by
  exact equiv_trans (add_congr (equiv_refl _) (scaleRatio_weight_congr (QProb.equiv_symm equal) _))
    (equiv_trans (equiv_symm (scaleRatio_add_value p _ _))
      (equiv_trans (scaleRatio_value_congr p paired_difference)
        (equiv_trans (scaleRatio_add_value p _ _)
          (equiv_trans (add_congr (equiv_refl _) (scaleRatio_weight_congr equal _))
            (equiv_symm (scaleRatio_add_weight p q shift))))))

private theorem log_assoc (a b c : ExactLog) :
    Equiv (add (add a b) c) (add a (add b c)) := by
  rw [add_assoc]
  exact equiv_refl _

private theorem sum_difference (p : Distro (Fin 3)) (invariant : QProb.Equiv (p.pmf 0) (p.pmf 1)) :
    Equiv (listSum (grid.cells.map fun i => scaleRatio (p.pmf i) (difference i))) shift := by
  have normalized : QProb.Equiv (QProb.add (QProb.add (p.pmf 0) (p.pmf 1)) (p.pmf 2)) QProb.one := by
    refine QProb.equiv_trans (QProb.add_assoc _ _ _) ?_
    have total := p.pmf_grid_normalization grid (covers p)
    exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (QProb.add_zero _)))) total
  change Equiv (add (scaleRatio (p.pmf 0) (difference 0))
    (add (scaleRatio (p.pmf 1) (difference 1)) (add (scaleRatio (p.pmf 2) (difference 2)) zero))) _
  rw [add_zero]
  have grouped := add_congr (pair_weight (p.pmf 0) (p.pmf 1) invariant)
    (scaleRatio_value_congr (p.pmf 2) fixed_difference)
  exact equiv_trans (equiv_symm (log_assoc _ _ _)) (equiv_trans grouped
    (equiv_trans (equiv_symm (scaleRatio_add_weight _ _ _))
      (equiv_trans (scaleRatio_weight_congr normalized _) (by rw [scaleRatio_one]; exact equiv_refl _))))

private theorem score_difference (p : Distro (Fin 3)) (invariant : QProb.Equiv (p.pmf 0) (p.pmf 1)) :
    Equiv (sub (p.gridLogExpectation grid (referenceLogScore ∘ original.pmf))
      (p.gridLogExpectation grid (referenceLogScore ∘ geometric.pmf))) shift := by
  have distribute := listSum_map_sub grid.cells
    (fun i => scaleRatio (p.pmf i) (referenceLogScore (original.pmf i)))
    (fun i => scaleRatio (p.pmf i) (referenceLogScore (geometric.pmf i)))
  have weighted := listSum_map_congr grid.cells _ _ (fun i _ => by
    change Equiv (sub (scaleRatio (p.pmf i) (referenceLogScore (original.pmf i)))
      (scaleRatio (p.pmf i) (referenceLogScore (geometric.pmf i))))
      (scaleRatio (p.pmf i) (difference i))
    unfold difference sub
    rw [← scaleRatio_neg]
    exact equiv_symm (scaleRatio_add_value ..))
  exact equiv_trans (equiv_symm distribute) (equiv_trans weighted (sum_difference p invariant))

private def KL (p q : Distro (Fin 3)) (positive : q.GridPositive grid) : ExactLog :=
  p.relativeEntropyOnSupport q grid (covers p) (covers q) (fun i listed _ => positive i listed)

private theorem exact_objective_shift (p : Distro (Fin 3)) (invariant : QProb.Equiv (p.pmf 0) (p.pmf 1)) :
    Equiv (KL p original original_positive) (add (KL p geometric geometric_positive) shift) := by
  let baseScore := p.gridLogExpectation grid (referenceLogScore ∘ original.pmf)
  let newScore := p.gridLogExpectation grid (referenceLogScore ∘ geometric.pmf)
  let entropy := p.entropy grid (covers p)
  have old := p.relativeEntropyOnSupport_score_sub original grid (covers p) (covers original)
    (fun i listed _ => original_positive i listed)
  have new := p.relativeEntropyOnSupport_score_sub geometric grid (covers p) (covers geometric)
    (fun i listed _ => geometric_positive i listed)
  have gap := score_difference p invariant
  have shifted : Equiv baseScore (add newScore shift) :=
    equiv_trans (equiv_symm (add_sub_cancel baseScore newScore)) (add_congr (equiv_refl _) gap)
  have moved : Equiv (sub (add newScore shift) entropy) (add (sub newScore entropy) shift) := by
    unfold sub
    exact equiv_trans (log_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_comm _ _))
      (equiv_symm (log_assoc _ _ _)))
  exact equiv_trans old (equiv_trans (add_congr shifted (equiv_refl _))
    (equiv_trans moved (add_congr (equiv_symm new) (equiv_refl _))))

/-- For the exchange symmetry, the KL minimizer is invariant and its
full fine law is forced whenever a competing invariant law attains the
same objective. -/
theorem geometric_minimizer (p : Distro (Fin 3)) (invariant : QProb.Equiv (p.pmf 0) (p.pmf 1)) :
    LE (KL geometric original original_positive) (KL p original original_positive) ∧
      (Equiv (KL geometric original original_positive) (KL p original original_positive) ↔
        p.SameLaw geometric) := by
  have ownInvariant : QProb.Equiv (geometric.pmf 0) (geometric.pmf 1) := by decide +kernel
  have ownZero := (geometric.relativeEntropyOnSupport_zero_iff geometric grid (covers geometric) (covers geometric)
    (fun i listed _ => geometric_positive i listed)).mpr (fun _ => QProb.equiv_refl _)
  have shiftOwn := exact_objective_shift geometric ownInvariant
  have shiftP := exact_objective_shift p invariant
  have nonneg := p.relativeEntropyOnSupport_nonnegative geometric grid (covers p) (covers geometric)
    (fun i listed _ => geometric_positive i listed)
  have zeroCriterion := p.relativeEntropyOnSupport_zero_iff geometric grid (covers p) (covers geometric)
    (fun i listed _ => geometric_positive i listed)
  refine ⟨(le_congr shiftOwn shiftP).mpr ((add_le_add_right_iff _ _ _).mpr
    ((le_congr ownZero (equiv_refl _)).mpr nonneg)), ?_⟩
  have compared := fun (equal : Equiv (KL geometric original original_positive) (KL p original original_positive)) =>
    equiv_trans (equiv_symm shiftOwn) (equiv_trans equal shiftP)
  constructor
  · intro equality
    have both := (equiv_iff_le _ _).mp (compared equality)
    have same := (equiv_iff_le _ _).mpr ⟨(add_le_add_right_iff _ _ _).mp both.2,
      (add_le_add_right_iff _ _ _).mp both.1⟩
    exact zeroCriterion.mp (equiv_trans same ownZero)
  · intro same
    have vanishes := zeroCriterion.mpr same
    exact equiv_trans shiftOwn (equiv_trans (add_congr (equiv_trans ownZero (equiv_symm vanishes))
      (equiv_refl _)) (equiv_symm shiftP))

/-- The arithmetic average of the reference and its swapped copy
preserves the combined mass of the exchanged pair. -/
theorem different_orbit_masses :
    QProb.Equiv (arithmetic.record.probVal (fun i => i.val < 2)) ⟨5, 7, by decide⟩ ∧
    QProb.Equiv (geometric.record.probVal (fun i => i.val < 2)) ⟨3, 5, by decide⟩ := by
  decide +kernel

private def swap (cell : Fin 3) : Fin 3 :=
  if cell == 0 then 1 else if cell == 1 then 0 else cell

/-- The arithmetic comparison uses the literal average of the
reference and its relabelled law. -/
theorem arithmetic_is_group_average :
    arithmetic.SameLaw (original.mixture (original.map swap) 1 1 (by decide)) := by
  apply Distro.sameLaw_of_pmf
  decide +kernel

end Thesis.Examples.OrbitReferenceProjection
