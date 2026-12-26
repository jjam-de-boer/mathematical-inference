import Thesis.Probability.SignedRatioAlgebra
import Thesis.Probability.RationalSquareObstruction

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Rational constraints at the nonsquare law

The signed means of A, J = A ⊕ B and B are respectively
−1/8, −1/6 and 1/6. The exclusions use cross multiplication in the
project's explicit signed fractions and natural probability ratios.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:65 " +ₛ " => SignedRatio.add
local infixl:70 " *ₛ " => SignedRatio.mul

def signed (p : QProb) : SignedRatio := ⟨(p.den : Int) - 2 * p.num, p.den, p.den_pos⟩

def asSigned (p : QProb) : SignedRatio := ⟨p.num, p.den, p.den_pos⟩

theorem asSigned_congr {p q : QProb} (same : QProb.Equiv p q) : asSigned p ≈ₛ asSigned q := by
  simpa only [SignedRatio.Equiv, asSigned, Int.natCast_mul] using congrArg Int.ofNat same

def meanA : SignedRatio := ⟨-1, 8, by decide⟩
def meanJ : SignedRatio := ⟨-1, 6, by decide⟩
def meanB : SignedRatio := ⟨1, 6, by decide⟩

def twice : SignedRatio := ⟨2, 1, by decide⟩

theorem noIncomingIndependent : ¬ (meanA *ₛ meanJ ≈ₛ meanB) := by decide +kernel

theorem noOutgoingIndependent : ¬ (meanB *ₛ meanJ ≈ₛ meanA) := by decide +kernel

/-- At the given observational law an XOR interaction would make the
square of a rational signed mean equal to 1/8. -/
theorem noXor (r : SignedRatio) (constraint : meanA *ₛ meanJ ≈ₛ meanB *ₛ (r *ₛ r)) :
    False := by
  have raw : (r.den : Int) * r.den = 8 * (r.num * r.num) := by
    simp only [SignedRatio.Equiv, SignedRatio.mul, meanA, meanJ, meanB,
      Int.natCast_mul] at constraint
    calc
      _ = 1 * ((r.den : Int) * r.den) := by rw [Int.one_mul]
      _ = _ := by
        have rearranged : 6 * ((r.den : Int) * r.den) = 48 * (r.num * r.num) := by
          calc
            _ = (r.num * r.num) * 48 := by
              simpa only [Int.reduceNeg, Int.reduceMul, Int.reduceNatCast, Int.one_mul] using constraint
            _ = _ := Int.mul_comm ..
        omega
  have absolute := congrArg Int.natAbs raw
  apply RationalSquareObstruction.twice_square_ne_square (2 * r.num.natAbs) r.den r.den_pos
  calc
    _ = 8 * (r.num.natAbs * r.num.natAbs) := by
      rw [show (8 : Nat) = 2 * (2 * 2) from rfl]
      ac_rfl
    _ = _ := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using absolute.symm

private theorem signed_joint_true {p : QProb} (same : signed p ≈ₛ meanJ) :
    QProb.Equiv p ⟨7, 12, by decide⟩ := by
  simp only [SignedRatio.Equiv, signed, meanJ, QProb.Equiv] at same ⊢
  omega

private theorem signed_joint_false {p : QProb} (same : SignedRatio.neg (signed p) ≈ₛ meanJ) :
    QProb.Equiv p ⟨5, 12, by decide⟩ := by
  simp only [SignedRatio.Equiv, SignedRatio.neg, signed, meanJ, QProb.Equiv] at same ⊢
  omega

/-- A sole false corner would require a negative probability of its
incoming trigger, after the three observed means have been imposed. -/
theorem noComplementCorner (shift input output : QProb)
    (a : signed shift *ₛ signed input ≈ₛ meanA)
    (j : SignedRatio.neg (signed (QProb.mul input output)) ≈ₛ meanJ)
    (b : SignedRatio.neg ((signed shift *ₛ signed input) +ₛ
      (twice *ₛ signed shift) *ₛ asSigned (QProb.mul input output)) ≈ₛ meanB) : False := by
  have joint := signed_joint_false j
  have means := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.neg_congr (SignedRatio.add_congr a
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (asSigned_congr joint))))) b
  let fixed : SignedRatio := ⟨-1, 20, by decide⟩
  have shiftMean : signed shift ≈ₛ fixed := by
    simp only [SignedRatio.Equiv, SignedRatio.neg, SignedRatio.add, SignedRatio.mul, fixed,
      meanA, meanB, twice, asSigned, Int.natCast_mul, Int.one_mul] at means ⊢
    omega
  have force := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.mul_congr shiftMean (SignedRatio.equiv_refl _))) a
  simp only [SignedRatio.Equiv, SignedRatio.mul, fixed, signed, meanA,
    Int.natCast_mul] at force
  have positive := input.den_pos
  omega

/-- The sole true corner fixes both its input probabilities and the
private shift, hence also the hard-setting risk. -/
theorem cornerRisk (shift input output : QProb)
    (a : signed shift *ₛ signed input ≈ₛ meanA)
    (j : signed (QProb.mul input output) ≈ₛ meanJ)
    (b : (signed shift *ₛ signed input) +ₛ
      (twice *ₛ signed shift) *ₛ asSigned (QProb.mul input output) ≈ₛ meanB) :
    QProb.Equiv (QProb.mul shift output) ⟨7, 24, by decide⟩ := by
  have joint := signed_joint_true j
  have means := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.add_congr a
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (asSigned_congr joint)))) b
  let fixed : SignedRatio := ⟨1, 4, by decide⟩
  have shiftMean : signed shift ≈ₛ fixed := by
    simp only [SignedRatio.Equiv, SignedRatio.add, SignedRatio.mul, fixed,
      meanA, meanB, twice, asSigned, Int.natCast_mul, Int.add_mul, Int.one_mul] at means ⊢
    omega
  have shiftVal : QProb.Equiv shift ⟨3, 8, by decide⟩ := by
    simp only [SignedRatio.Equiv, QProb.Equiv, signed, fixed] at shiftMean ⊢
    omega
  have force := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (SignedRatio.mul_congr shiftMean (SignedRatio.equiv_refl _))) a
  have inputVal : QProb.Equiv input ⟨3, 4, by decide⟩ := by
    simp only [SignedRatio.Equiv, SignedRatio.mul, fixed, signed, meanA, QProb.Equiv,
      Int.natCast_mul, Int.one_mul] at force ⊢
    omega
  have pushed := QProb.equiv_trans (QProb.equiv_symm (QProb.mul_congr inputVal (QProb.equiv_refl _))) joint
  have outputVal : QProb.Equiv output ⟨7, 9, by decide⟩ := by
    change 3 * output.num * 12 = 7 * (4 * output.den) at pushed
    change output.num * 9 = 7 * output.den
    omega
  exact QProb.equiv_trans (QProb.mul_congr shiftVal outputVal) (by decide +kernel)

end Thesis.Causality.Examples.OppositeBowPointIdentification
