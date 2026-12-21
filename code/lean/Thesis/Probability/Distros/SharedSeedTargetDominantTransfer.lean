import Thesis.Probability.Distros.SharedSeedTargetDirectedScore
import Thesis.Probability.Distros.SharedSeedNonuniformConverse

/-!
# Individual transfers from retained labels

A retained label contributes one accepted modal word. On a
different accepted word the probability is its modal mass times
the product of the odds on precisely the changed coordinates.
Since single changes are rejected, one factor of the total odds
can always be charged to rejection in that source fibre.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance targetTransferWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

/-- An ordered cell of the dominant transfer matrix is a single
weighted modal likelihood ratio. Diagonal cells are excluded by
the transfer event. -/
theorem dominant_transfer_odds (x y : Word n) (xIn : x ∈ code.grid.cells)
    (yIn : y ∈ code.grid.cells) (apart : y ≠ x) (z : Z)
    (listed : z ∈ model.grid.cells) (mode : model.modalWord z = x)
    (selected : model.seed.dominantLabel (code.modal model) model.grid x = some z) :
    let gate := complement (model.seed.nondominant (code.modal model) model.grid)
    let weight := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent x))
    QProb.Equiv (code.directedTransfer model gate x y)
      (QProb.mul weight (Code.oddsMonomial x (model.flipOdds z) y)) := by
  intro gate weight
  have raw : code.modal model z = x := by
    have accept : code.accept (model.modalWord z) = true := by
      rw [mode]
      exact (code.accepts_iff x).mpr xIn
    rw [Code.modal, Protocol.acceptedMode, if_pos accept, mode]
  have entry := code.directedTransfer_dominant_cell model x y yIn apart z listed raw selected
  have ratio := model.mode_likelihood z y
  simp only [mode] at ratio
  refine QProb.equiv_trans entry (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ratio)
    (QProb.equiv_symm (QProb.mul_assoc _ _ _)))

private theorem power_mono {a b : QProb} (below : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul below ih

/-- At distance at least `k+1`, the transfer is bounded by the
source rejection times the common odds cap to power `k`. The
proof covers a deterministic retained label, whose odds are zero. -/
theorem dominant_transfer_le_paid (x y : Word n) (xIn : x ∈ code.grid.cells)
    (yIn : y ∈ code.grid.cells) (apart : y ≠ x) (z : Z)
    (listed : z ∈ model.grid.cells) (mode : model.modalWord z = x)
    (selected : model.seed.dominantLabel (code.modal model) model.grid x = some z)
    (cap : QProb) (unit : QProb.LE cap QProb.one) (live : QProb.LE (oddsTotal (model.flipOdds z)) cap)
    (paid : QProb.LE (QProb.mul (QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent x)))
      (oddsTotal (model.flipOdds z))) (code.rejectionAt model x))
    (k : Nat) (distanceBound : k+1 ≤ distance x y) :
    QProb.LE (code.directedTransfer model
      (complement (model.seed.nondominant (code.modal model) model.grid)) x y)
      (QProb.mul (code.rejectionAt model x) (oddsPower cap k)) := by
  let odds := model.flipOdds z
  let total := oddsTotal odds
  let weight := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent x))
  have individual (i : Fin n) : QProb.LE (odds i) total :=
    QProb.le_listSum_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))
  have monomial := QProb.le_congr (QProb.equiv_symm (oddsMonomial_support x y odds))
    (QProb.equiv_refl _) (oddsOn_le_power odds total (QProb.le_trans live unit) individual (k+1) _ distanceBound)
  have pay := QProb.mul_le_mul paid (power_mono live k)
  exact QProb.le_trans (QProb.le_congr
    (QProb.equiv_symm (dominant_transfer_odds code model x y xIn yIn apart z listed mode selected))
    (QProb.equiv_symm (QProb.mul_assoc weight total (oddsPower total k)))
    (QProb.mul_le_mul (QProb.le_refl weight) monomial)) pay

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
