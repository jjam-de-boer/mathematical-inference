import Thesis.Probability.Distros.SharedSeedTargetCompetitiveBudget
import Thesis.Probability.Distros.SharedSeedTargetDominantTransfer

/-!
# Bounding the weighted transfer matrix

We bound each ordered transfer score before summing. The matrix
contains no diagonal term. This permits dropping negative scores,
using a common upper bound for a first estimate, and then applying
a sharper bound only at the selected centre.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance scoreBoundWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem leReal {p q : QProb} (below : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem natsScale (p : QProb) (score : ExactLog) :
    Equiv (nats (ExactLog.scaleRatio p score)) (mul (qreal p) (nats score)) :=
  equiv_trans (mul_congr (ExactLog.interpret_scaleRatio _ _) (equiv_refl _))
    (equiv_trans (mul_congr (scaleRatio_mul _ _) (equiv_refl _)) (mul_assoc _ _ _))

private theorem natsSum (cells : List A) (score : A → ExactLog) :
    Equiv (nats (ExactLog.listSum (cells.map score))) (listSum (cells.map (fun x => nats (score x)))) := by
  unfold nats
  refine equiv_trans (mul_congr (ExactLog.interpret_listSum _) (equiv_refl _)) ?_
  simpa only [List.map_map,Function.comp_def] using listSum_mul ((cells.map score).map ExactLog.interpret) lnTwo

/-- An upper bound for each directed cell yields an upper bound
for the whole dominant score. A negative cell can be bounded by
zero independently of its transfer mass. -/
theorem target_dominant_score_mono {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (bound : Word n → Word n → ConstructiveReal)
    (diagonal : ∀ x ∈ code.grid.cells, LE zero (bound x x))
    (compared : ∀ x ∈ code.grid.cells, ∀ y ∈ code.grid.cells, y ≠ x →
      LE (mul (qreal (code.directedTransfer model
        (complement (model.seed.nondominant (code.modal model) model.grid)) x y))
        (nats (flipScore (code.rejectionLedger model) x y))) (bound x y)) :
    LE (targetDominantScore code model)
      (listSum (code.grid.cells.map (fun x => listSum (code.grid.cells.map (bound x))))) := by
  let cells := code.grid.cells
  let B := code.rejectionLedger model
  let mask := complement (model.seed.nondominant (code.modal model) model.grid)
  let entry := fun x y => code.directedTransfer model mask x y
  let raw := fun x y => ExactLog.scaleRatio (entry x y) (flipScore B x y)
  let linear := fun x y => mul (qreal (entry x y)) (nats (flipScore B x y))
  have read : Equiv (targetDominantScore code model)
      (listSum (cells.map (fun x => listSum (cells.map (linear x))))) := by
    change Equiv (nats (ExactLog.listSum (cells.map (fun x => ExactLog.listSum (cells.map (raw x)))))) _
    refine equiv_trans (natsSum cells (fun x => ExactLog.listSum (cells.map (raw x)))) ?_
    exact listSum_map_congr cells _ _ (fun x _ => equiv_trans (natsSum cells (raw x))
      (listSum_map_congr cells _ _ (fun y _ => natsScale (entry x y) (flipScore B x y))))
  apply (le_congr (equiv_symm read) (equiv_refl _)).mp
  apply listSum_map_mono cells
  intro x xIn
  apply listSum_map_mono cells
  intro y yIn
  by_cases same : y = x
  · subst y
    have empty : Equiv (linear x x) zero :=
      equiv_trans (mul_congr (eqReal (code.directedTransfer_diagonal model mask x)) (equiv_refl _))
        (zero_mul _)
    exact (le_congr (equiv_symm empty) (equiv_refl _)).mp (diagonal x xIn)
  · exact compared x xIn y yIn same

/-- A common nonnegative upper bound on the log score can be
multiplied by any proved probability allowance for the transfer. -/
theorem transfer_score_le_product (p upper : QProb) (score cap : ConstructiveReal)
    (massBound : QProb.LE p upper) (scoreBound : LE score cap) (capPositive : LE zero cap) :
    LE (mul (qreal p) score) (mul (qreal upper) cap) :=
  le_trans (mul_le_mul_nonnegative (leReal (QProb.zero_le p)) scoreBound)
    (mul_le_mul_nonnegative_right capPositive (leReal massBound))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
