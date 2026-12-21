import Thesis.Probability.Distros.SharedSeedTargetDominantDirection
import Thesis.Probability.Distros.SharedSeedTargetConversePower
import Thesis.Probability.Distros.SharedSeedTargetConverseRadius

/-!
# Leading powers at a chosen source

The concentration proof supplies a linear bound on nondominant
mass. At the selected source this sharpens the bound on total
odds, and therefore on each homogeneous power. We keep the
source's exact rational target mass and use the same normalized
odds direction for all degrees.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance centerPowerWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- A rejection fibre is bounded by the total, even if its own
probability is zero. -/
theorem target_rejectionAt_le_total {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n)
    (model : Protocol Z n) (x : Word n) (inside : x ∈ code.grid.cells) :
    QProb.LE (code.rejectionAt model x) (code.rejection model) :=
  QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
    (QProb.le_listSum_of_mem _ (List.mem_map_of_mem inside))

private theorem sumScales (i j : Nat) (r : QProb) :
    QProb.Equiv (QProb.add (QProb.scale i r) (QProb.scale j r)) (QProb.scale (i+j) r) :=
  QProb.equiv_trans (QProb.add_mk_same_den r.den r.den_pos _ _) (by
    simp only [QProb.Equiv,QProb.scale,Nat.add_mul])

/-- Constant in the extra-power error at degree k+2. The parameter
for outside mass contributes to the linear modal mass allowance. -/
def targetCenterPowerConstant (n D outside k : Nat) : Nat :=
  let S := 8*D
  (k+1)*S^k*(D*((S+(n+2+outside))*S))

set_option maxHeartbeats 1300000 in
/-- The selected component has one rational direction and all its
degree-k+2 transfers are bounded by the sharp modal power times
that direction's exact monomial. The same choice works even
when the component is deterministic. -/
theorem target_center_transfer_power {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n)
    (model : Protocol Z n) (target : Distro (Word n))
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (x : Word n) (xIn : x ∈ code.grid.cells) (padding : Nat)
    (linear : QProb.LE (code.outsideMass model) (QProb.scale padding (code.rejection model))) (fallback : Weights n) :
    let q : PositiveRatio := ⟨(target.pmf x).num,(target.pmf x).den,positive x xIn,(target.pmf x).den_pos⟩
    let r := code.rejection model
    ∃ weights : Weights n, ∀ k : Nat, ∀ y ∈ code.grid.cells, y ≠ x → distance x y = k+2 →
      QProb.LE (code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid)) x y)
        (QProb.mul (QProb.add (QProb.mul (oddsPower q.inv.toQProb (k+1)) (oddsPower r (k+2)))
          (QProb.scale (targetCenterPowerConstant n target.record.den padding k) (oddsPower r (k+3))))
          (monomial weights (differences x y))) := by
  intro q r
  let D := target.record.den
  let S := 8*D
  let C := S+(n+2+padding)
  have near := (targetGeometryRadius_checks code target r small).1
  have tightOutside := (targetOutsideTolerance_checks code target (code.outsideMass model) outer).1
  obtain ⟨z,zIn,mode,selected,odds,paid,lower,_⟩ :=
    fit.dominant_local_bounds code model r near (QProb.le_refl r) positive tightOutside x xIn
  let s := oddsTotal (model.flipOdds z)
  let m := QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent x))
  have massLower : QProb.LE q.toQProb (QProb.add m (QProb.scale C r)) := by
    refine QProb.le_trans lower (QProb.add_le_add (QProb.le_refl m) ?_)
    have added := QProb.add_le_add (QProb.le_refl (QProb.scale S r))
      (QProb.add_le_add (QProb.le_refl (QProb.scale (n+2) r)) linear)
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans
      (QProb.add_congr (QProb.equiv_refl _) (sumScales (n+2) padding r)) (sumScales S (n+2+padding) r)) added
  have inverse : QProb.LE q.inv.toQProb (QProb.ofNat D) := by
    change D*1 ≤ D*(target.pmf x).num
    rw [Nat.mul_one]
    exact Nat.le_mul_of_pos_right D (positive x xIn)
  have size : D ≤ S := Nat.le_mul_of_pos_left D (by decide)
  have totalPaid := QProb.le_trans paid (target_rejectionAt_le_total code model x xIn)
  obtain ⟨weights,direction⟩ := exists_odds_direction (model.flipOdds z) fallback
  refine ⟨weights,?_⟩
  intro k y yIn apart degree
  have power := target_converse_peak_bound q D S C r m s inverse size odds totalPaid massLower k
  have entry := dominant_transfer_direction code model x y xIn yIn apart z zIn mode selected weights direction
  dsimp only at entry
  rw [degree] at entry
  exact QProb.le_congr (QProb.equiv_symm entry) (QProb.equiv_refl _)
    (QProb.mul_le_mul power (QProb.le_refl (monomial weights (differences x y))))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
