import Thesis.Probability.Distros.SharedSeedBinaryAverage
import Thesis.Probability.Distros.SharedSeedCodeOneFlip
import Thesis.Probability.Distros.SharedSeedDominantTransfer

/-!
# Comparing one-flip reference costs at nearby acceptance rates

The seed law has one heavier coordinate and equal light coordinates.
Changing the acceptance changes each coordinate by at most that rate
difference. The finite entropy continuity bound then supplies a
computed calibration precision for the exact reference cost.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance baselineDistanceWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Complementation reverses the direction of a rational one-sided
difference bound, including at the endpoints. -/
theorem otherMass_le_add_of_reverse {p q error : QProb}
    (pUnit : QProb.LE p QProb.one) (qUnit : QProb.LE q QProb.one)
    (close : QProb.LE q (QProb.add p error)) :
    QProb.LE (otherMass p) (QProb.add (otherMass q) error) := by
  apply le_cancel_common (c := q)
  have grouped (a b c : QProb) : QProb.Equiv (QProb.add (QProb.add a b) c) (QProb.add (QProb.add a c) b) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_comm _ _))
      (QProb.equiv_symm (QProb.add_assoc _ _ _)))
  have normalized (a : QProb) (unit : QProb.LE a QProb.one) : QProb.Equiv (QProb.add (otherMass a) a) QProb.one :=
    QProb.equiv_trans (QProb.add_comm _ _) (otherMass_add a unit)
  have lifted := QProb.add_le_add (QProb.le_refl (otherMass p)) close
  have reduced : QProb.Equiv (QProb.add (otherMass p) (QProb.add p error)) (QProb.add QProb.one error) :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc _ _ _))
      (QProb.add_congr (normalized p pUnit) (QProb.equiv_refl _))
  have target : QProb.Equiv (QProb.add (QProb.add (otherMass q) error) q) (QProb.add QProb.one error) :=
    QProb.equiv_trans (grouped _ _ _) (QProb.add_congr (normalized q qUnit) (QProb.equiv_refl _))
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans reduced (QProb.equiv_symm target)) lifted

private theorem scale_subunit {p q k e : QProb} (unit : QProb.LE k QProb.one)
    (close : QProb.LE p (QProb.add q e)) :
    QProb.LE (QProb.mul p k) (QProb.add (QProb.mul q k) e) := by
  have first := QProb.mul_le_mul close (QProb.le_refl k)
  have factor := QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) first
  exact QProb.le_trans factor (QProb.add_le_add (QProb.le_refl _)
    (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) unit)))

private theorem rate_cell_light {n : Nat} (code : Code n) (favoured : Word n) (a : QProb)
    (word : Word n) (apart : word ≠ favoured) :
    QProb.Equiv (code.oneFlipSeedMass favoured a word)
      (QProb.mul a ⟨1,code.grid.cells.length,code.positive⟩) := by
  rw [code.oneFlipSeedMass_other favoured a word apart]
  let N := code.grid.cells.length
  change a.num*(a.den*N) = (a.num*1)*(N*a.den)
  rw [Nat.mul_one,Nat.mul_comm a.den N]

private theorem rate_cell_heavy {n : Nat} (code : Code n) (favoured : Word n) (a : QProb)
    (bounded : QProb.LE a QProb.one) :
    QProb.Equiv (code.oneFlipSeedMass favoured a favoured)
      (otherMass (QProb.mul a ⟨code.grid.cells.length-1,code.grid.cells.length,code.positive⟩)) := by
  rw [code.oneFlipSeedMass_favoured]
  let N := code.grid.cells.length
  have size : N-1+1 = N := by have positive := code.positive; change 0 < N at positive; omega
  have left : a.num*(N-1)+a.num = a.num*N := by
    calc
      _ = a.num*((N-1)+1) := by simp only [Nat.mul_add,Nat.mul_one]
      _ = _ := congrArg (a.num*·) size
  have split := Nat.sub_add_cancel (num_le_den bounded)
  have tallied : (N*(a.den-a.num)+a.num)+a.num*(N-1) = a.den*N := by
    calc
      _ = N*(a.den-a.num)+(a.num*(N-1)+a.num) := by ac_rfl
      _ = a.den*N := by
        rw [left,Nat.mul_comm a.num N,← Nat.mul_add,split,Nat.mul_comm]
  have complement : a.den*N-a.num*(N-1) = N*(a.den-a.num)+a.num := by omega
  change (N*(a.den-a.num)+a.num)*(a.den*N) = (a.den*N-a.num*(N-1))*(N*a.den)
  rw [complement,Nat.mul_comm a.den N]

/-- Every seed mass of the one-flip law is a contraction of the
acceptance change. The two directions are needed for continuity. -/
theorem oneFlipSeedMass_close {n : Nat} (code : Code n) (favoured : Word n) (a b e : QProb)
    (aUnit : QProb.LE a QProb.one) (bUnit : QProb.LE b QProb.one)
    (first : QProb.LE a (QProb.add b e)) (second : QProb.LE b (QProb.add a e)) (word : Word n) :
    QProb.LE (code.oneFlipSeedMass favoured a word) (QProb.add (code.oneFlipSeedMass favoured b word) e) ∧
      QProb.LE (code.oneFlipSeedMass favoured b word) (QProb.add (code.oneFlipSeedMass favoured a word) e) := by
  let N := code.grid.cells.length
  by_cases same : word = favoured
  · subst word
    let k : QProb := ⟨N-1,N,code.positive⟩
    have unit : QProb.LE k QProb.one := by
      change (N-1)*1 ≤ 1*N
      simpa only [Nat.mul_one,Nat.one_mul] using Nat.sub_le N 1
    have productUnit (x : QProb) (unitX : QProb.LE x QProb.one) : QProb.LE (QProb.mul x k) QProb.one :=
      QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul unitX unit)
    have aMass := code.rate_cell_heavy favoured a aUnit
    have bMass := code.rate_cell_heavy favoured b bUnit
    exact ⟨QProb.le_congr (QProb.equiv_symm aMass) (QProb.add_congr (QProb.equiv_symm bMass) (QProb.equiv_refl _))
        (otherMass_le_add_of_reverse (productUnit a aUnit) (productUnit b bUnit) (scale_subunit unit second)),
      QProb.le_congr (QProb.equiv_symm bMass) (QProb.add_congr (QProb.equiv_symm aMass) (QProb.equiv_refl _))
        (otherMass_le_add_of_reverse (productUnit b bUnit) (productUnit a aUnit) (scale_subunit unit first))⟩
  · let k : QProb := ⟨1,N,code.positive⟩
    have unit : QProb.LE k QProb.one := by
      change 1*1 ≤ 1*N
      simpa only [Nat.one_mul] using code.positive
    have aMass := code.rate_cell_light favoured a word same
    have bMass := code.rate_cell_light favoured b word same
    exact ⟨QProb.le_congr (QProb.equiv_symm aMass) (QProb.add_congr (QProb.equiv_symm bMass) (QProb.equiv_refl _))
        (scale_subunit unit first),
      QProb.le_congr (QProb.equiv_symm bMass) (QProb.add_congr (QProb.equiv_symm aMass) (QProb.equiv_refl _))
        (scale_subunit unit second)⟩

/-- Acceptance rates within the declared coordinate precision have
one-flip costs within the prescribed entropy tolerance in bits.
This controls the exact reference cost when moving a witness to the
feasible side of an at-least constraint. -/
theorem oneFlip_cost_continuity {n : Nat} (code : Code n) (favoured : Word n)
    (listed : favoured ∈ code.grid.cells) (pivot : Fin n) (a b tolerance : QProb)
    (aLive : 0 < a.num) (bLive : 0 < b.num) (aUnit : QProb.LE a QProb.one) (bUnit : QProb.LE b QProb.one)
    (positive : 0 < tolerance.num)
    (first : QProb.LE a (QProb.add b (code.grid.continuityThreshold tolerance)))
    (second : QProb.LE b (QProb.add a (code.grid.continuityThreshold tolerance))) :
    let A := code.oneFlipWitness favoured a aLive aUnit listed pivot
    let B := code.oneFlipWitness favoured b bLive bUnit listed pivot
    let err := ExactLog.ofSignedRatio tolerance.toSignedRatio
    ExactLog.LE A.cost (ExactLog.add B.cost err) ∧ ExactLog.LE B.cost (ExactLog.add A.cost err) := by
  intro A B err
  apply A.seed.entropy_uniform_continuity B.seed code.grid A.support B.support tolerance positive
  · intro w inside
    rw [code.oneFlipWitness_seed_pmf favoured a aLive aUnit listed pivot w inside,
      code.oneFlipWitness_seed_pmf favoured b bLive bUnit listed pivot w inside]
    exact (code.oneFlipSeedMass_close favoured a b _ aUnit bUnit first second w).1
  · intro w inside
    rw [code.oneFlipWitness_seed_pmf favoured a aLive aUnit listed pivot w inside,
      code.oneFlipWitness_seed_pmf favoured b bLive bUnit listed pivot w inside]
    exact (code.oneFlipSeedMass_close favoured a b _ aUnit bUnit first second w).2

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
