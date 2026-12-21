import Thesis.Probability.Distros.SharedSeedTargetCenterPower
import Thesis.Probability.Distros.SharedSeedTargetUniqueConcentration

/-!
# Isolating the leading ordered cells

A destination at the minimum distance from the heaviest word
can contribute at the leading degree. A longer transfer from
that word needs at least one additional flip. A transfer from
another word is paid first by its small rejection allocation.
All three cases use the same explicit remainder for easy summing.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance uniqueCellsWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem scale_power (S : Nat) (r : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.scale S r) k) (QProb.scale (S^k) (oddsPower r k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl

private theorem power_add (r : QProb) (i j : Nat) :
    QProb.Equiv (QProb.mul (oddsPower r i) (oddsPower r j)) (oddsPower r (i+j)) := by
  induction i with
  | zero => simpa only [Nat.zero_add] using QProb.one_mul (oddsPower r j)
  | succ i ih =>
    rw [Nat.succ_add]
    exact QProb.equiv_trans (QProb.mul_assoc _ _ _) (QProb.mul_congr (QProb.equiv_refl r) ih)

private theorem scale_mono (r : QProb) {a b : Nat} (ordered : a ≤ b) :
    QProb.LE (QProb.scale a r) (QProb.scale b r) :=
  QProb.le_of_same_den rfl (Nat.mul_le_mul_right r.num ordered)

/-- Explicit per-cell probability remainder at separation k+2.
Its three terms pay for the suppressed sources, the longer
destinations, and the approximation of the modal power. -/
def targetUniqueCellConstant (n D padding off k : Nat) : Nat :=
  off*(8*D)^(k+1)+(8*D)^(k+2)+targetCenterPowerConstant n D padding k

set_option maxHeartbeats 1300000 in
/-- Uniform per-cell bound for a protocol with the proved
concentration rates. Its only leading terms are at the
minimum-distance destinations of the heaviest fibre. -/
theorem target_unique_cells {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (target : Distro (Word n)) {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (positive : target.GridPositive code.grid) (outer : QProb.LE (code.outsideMass model) (targetOutsideTolerance code target))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (h : Word n) (hIn : h ∈ code.grid.cells) (padding off k : Nat)
    (linear : QProb.LE (code.outsideMass model) (QProb.scale padding (code.rejection model)))
    (offBound : QProb.LE (targetOffRejection code model h) (QProb.scale off (oddsPower (code.rejection model) (k+2))))
    (separated : SeparatedAt code (k+2)) (fallback : Weights n) :
    let q : PositiveRatio := ⟨(target.pmf h).num,(target.pmf h).den,positive h hIn,(target.pmf h).den_pos⟩
    let r := code.rejection model
    let F := QProb.mul (oddsPower q.inv.toQProb (k+1)) (oddsPower r (k+2))
    let error := QProb.scale (targetUniqueCellConstant n target.record.den padding off k) (oddsPower r (k+3))
    ∃ weights : Weights n, ∀ x ∈ code.grid.cells, ∀ y ∈ code.grid.cells, y ≠ x →
      QProb.LE (code.directedTransfer model (complement (model.seed.nondominant (code.modal model) model.grid)) x y)
        (QProb.add (if x = h ∧ distance x y = k+2 then QProb.mul F (monomial weights (differences x y))
          else QProb.zero) error) := by
  intro q r F error
  let D := target.record.den
  let S := 8*D
  let O := off*S^(k+1)
  let L := S^(k+2)
  let P := targetCenterPowerConstant n D padding k
  let E := O+L+P
  let R := oddsPower r (k+3)
  let cap := QProb.scale S r
  let gate := complement (model.seed.nondominant (code.modal model) model.grid)
  have unit : QProb.LE r QProb.one := model.proposal.probVal_le_one (complement code.accept)
  obtain ⟨w,lead⟩ := target_center_transfer_power code model target fit positive outer small h hIn padding linear fallback
  refine ⟨w,?_⟩
  intro x xIn y yIn apart
  by_cases central : x = h
  · subst x
    by_cases active : distance h y = k+2
    · rw [if_pos (show h = h ∧ distance h y = k+2 from ⟨rfl,active⟩)]
      have main := lead k y yIn apart active
      refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) main) ?_
      apply QProb.add_le_add (QProb.le_refl _)
      refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
        (QProb.mul_le_mul (QProb.le_refl (QProb.scale P R)) (monomial_bounded w (differences h y)))) ?_
      exact scale_mono R (Nat.le_add_left P (O+L))
    · have extra : k+3 ≤ distance h y := by
        have base := separated h hIn y yIn apart.symm
        omega
      rw [if_neg (fun test : h = h ∧ distance h y = k+2 => active test.2)]
      have physical := target_transfer_le_fibre code model target fit positive outer small h y hIn yIn apart (k+2) extra
      have mass := QProb.mul_le_mul (target_rejectionAt_le_total code model h hIn)
        (QProb.le_congr (QProb.equiv_refl _) (scale_power S r (k+2)) (QProb.le_refl (oddsPower cap (k+2))))
      have norm : QProb.Equiv (QProb.mul r (QProb.scale L (oddsPower r (k+2)))) (QProb.scale L R) := by
        simp only [R,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
        ac_rfl
      have bound := QProb.le_trans physical (QProb.le_congr (QProb.equiv_refl _) norm mass)
      exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))
        (QProb.le_trans bound (scale_mono R (show L ≤ E by omega)))
  · rw [if_neg (fun test : x = h ∧ distance x y = k+2 => central test.1)]
    have physical := target_transfer_le_fibre code model target fit positive outer small x y xIn yIn apart (k+1)
      (separated x xIn y yIn apart.symm)
    have source := QProb.le_trans (target_rejectionAt_le_off code model h x xIn central) offBound
    have product := QProb.mul_le_mul source
      (QProb.le_congr (QProb.equiv_refl _) (scale_power S r (k+1)) (QProb.le_refl (oddsPower cap (k+1))))
    have flatten : QProb.Equiv
        (QProb.mul (QProb.scale off (oddsPower r (k+2))) (QProb.scale (S^(k+1)) (oddsPower r (k+1))))
        (QProb.scale O (QProb.mul (oddsPower r (k+2)) (oddsPower r (k+1)))) := by
      simp only [O,QProb.Equiv,QProb.mul,QProb.scale]
      ac_rfl
    have norm := QProb.equiv_trans flatten (QProb.scale_congr O (power_add r (k+2) (k+1)))
    have bound := QProb.le_trans physical (QProb.le_congr (QProb.equiv_refl _) norm product)
    have sacrifice := QProb.scale_le_scale O (target_power_antitone unit (show k+3 ≤ (k+2)+(k+1) by omega))
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)))
      (QProb.le_trans bound (QProb.le_trans sacrifice (scale_mono R (show O ≤ E by omega))))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
