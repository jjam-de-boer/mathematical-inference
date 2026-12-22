import Thesis.Probability.Distros.SharedSeedFixedRateRounding
import Thesis.Probability.FrontierWordArithmetic

/-!
# Bit costs of rounding and returning the threshold

The rational grid step and all four finite rational input fields have
polynomial magnitude on the generated query family. The counted search
can therefore use a polynomial number of exact integer comparisons.
Its products may have much larger magnitude, but their bit widths grow
only linearly in the number of rounds, as shown by the walk theorem.
Only the small count of successful comparisons enters the final
fraction arithmetic.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord

theorem logSearch_bounded (D a b : Nat) : (logSearch D a b).value ≤ D*a := by
  simp only [logSearch,Scalar.natMul,Scalar.natAdd,BinaryNatural.encodeCounted_value]
  exact logWalk_bounded ..

/-- Replace all small input magnitudes by a common polynomial cap in
the already verified search clock. -/
theorem logSearchBound_mono (D a b B : Nat) (hd : D ≤ B) (ha : a ≤ B) (hb : b ≤ B) :
    logSearchBound D a b ≤ logSearchBound B B B := by
  have cap := Nat.mul_le_mul hd ha
  have pair := Nat.add_le_add hd (Nat.add_le_add_right hd 1)
  have size := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right hd 1) ha) hb
  have width : logSearchWidth D a b ≤ logSearchWidth B B B :=
    Nat.add_le_add size (Nat.mul_le_mul (Nat.mul_le_mul_left 2 pair) cap)
  unfold logSearchBound
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) (Nat.mul_le_mul cap ?_)
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add
      (Nat.add_le_add pair ha) hb)) 17
  · exact Formula.tariff_mono (Nat.add_le_add_right hd 2)
  · exact Formula.tariff_mono (Nat.add_le_add_right (Nat.add_le_add hd ha) 1)
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 3 (Formula.tariff_mono width)) 8) width) cap

/-- Conservative magnitude cap for the returned numerator and
denominator, including intermediate rational products. -/
def cutStorageBound (B : Nat) : Nat := 4*(B+1)^4+4

set_option maxHeartbeats 850000 in
/-- The measured arithmetic of the cut after returning both log-grid
positions. The output field magnitudes are also certified for encoding. -/
private theorem cutFromLogs_bounds (w : QProb) (D p q B : Nat) (dp : 0 < D) (large : 3 ≤ B)
    (wn : w.num ≤ B) (wd : w.den ≤ B) (hd : D ≤ B) (hp : p ≤ B^2) (hq : q ≤ B^2) :
    let cut := cutFromLogs w D p q dp
    cut.visits ≤ 20*tariff (cutStorageBound B)+40 ∧
      cut.value.num.natAbs ≤ cutStorageBound B ∧ cut.value.den ≤ cutStorageBound B := by
  let L := B^4
  let S := cutStorageBound B
  have base : B ≤ L := by
    simpa only [Nat.pow_one,L] using (Nat.pow_le_pow_right (show 0 < B by omega) (by decide : 1 ≤ 4))
  have squared : B^2 ≤ L := Nat.pow_le_pow_right (by omega) (by decide)
  have room : 4*L+4 ≤ S := Nat.add_le_add_right (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left (Nat.le_succ B) 4)) 4
  let P := w.num*p
  let Q := w.den*D
  have pTop : P ≤ B^3 := by
    have mul := Nat.mul_le_mul wn hp
    rw [show B^3 = B*(B^2) by exact Nat.mul_comm (B^2) B]
    exact mul
  have qTop : Q ≤ B^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul wd hd
  have qCover : Q ≤ L := Nat.le_trans qTop squared
  have pCover : P ≤ L := Nat.le_trans pTop (Nat.pow_le_pow_right (by omega) (by decide))
  have rawX : P*D ≤ L := by
    have both := Nat.mul_le_mul pTop hd
    exact both
  have rawY : q*Q ≤ L := by
    have both := Nat.mul_le_mul hq qTop
    dsimp [L]
    rw [show B^4 = B^2*B^2 by rw [← Nat.pow_add]]
    exact both
  have rawDen : Q*D ≤ L := Nat.le_trans (Nat.mul_le_mul qTop hd)
    (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 4))
  have width (a b : Nat) (ha : a ≤ L) (hb : b ≤ L) : tariff (a+b+2) ≤ tariff S :=
    Formula.tariff_mono (by omega)
  have first := Formula.tariff_mono (show w.num+p+1 ≤ S by omega)
  have second := Formula.tariff_mono (show w.den+D+1 ≤ S by omega)
  have neg := Formula.tariff_mono (show q+2 ≤ S by omega)
  have main := width P D pCover (Nat.le_trans hd base)
  have extra := width q Q (Nat.le_trans hq squared) qCover
  have combine := width (P*D) (q*Q) rawX rawY
  have bottom := Formula.tariff_mono (show Q+D+1 ≤ S by omega)
  let c := (cutFromLogs w D p q dp)
  have abs := Int.natAbs_add_le ((P*D : Nat) : Int) (-((q*Q : Nat) : Int))
  simp only [Int.natAbs_neg,Int.natAbs_natCast] at abs
  have num : c.value.num = ((P*D : Nat) : Int) + (-((q*Q : Nat) : Int)) := by
    simp only [c,cutFromLogs,Scalar.probMul,Scalar.natMul,Scalar.signedSub,Scalar.signedNeg,Scalar.signedAdd,
      Scalar.intNeg,Scalar.intMul,Scalar.intAdd,QProb.toSignedRatio,Int.neg_mul,Int.natCast_mul,P,Q]
  refine ⟨?_,?_,Nat.le_trans rawDen (by omega)⟩
  · simp only [c,cutFromLogs,Scalar.probMul,Scalar.natMul,Scalar.signedSub,Scalar.signedNeg,Scalar.signedAdd,
      Scalar.intNeg,Scalar.intMul,Scalar.intAdd,QProb.toSignedRatio,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_neg]
    change tariff (w.num+p+1)+tariff (w.den+D+1)+3+
      (2*tariff (q+2)+2+
        (3*tariff (P+D+2)+3*tariff (q+Q+2)+4*tariff (P*D+q*Q+2)+tariff (Q+D+1)+6)+2)+2 ≤
        20*tariff S+40
    omega
  · change c.value.num.natAbs ≤ S
    rw [num]
    omega

/-- Complete approximation cost after the denominator and the small
rational inputs have been computed. -/
def roundAtBound (B : Nat) : Nat :=
  2*logSearchBound B B B+20*tariff (cutStorageBound B)+43

theorem roundAt_bounds (arg : PositiveRatio) (w : QProb) (D B : Nat)
    (dp : 0 < D) (large : 3 ≤ B) (ha : arg.num ≤ B) (hb : arg.den ≤ B)
    (wn : w.num ≤ B) (wd : w.den ≤ B) (hd : D ≤ B) :
    let cut := roundAt arg w D dp
    cut.visits ≤ roundAtBound B ∧ cut.value.num.natAbs ≤ cutStorageBound B ∧
      cut.value.den ≤ cutStorageBound B := by
  let a := logSearch D arg.num arg.den
  let b := logSearch D 3 2
  have al : a.value ≤ B^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (logSearch_bounded ..) (Nat.mul_le_mul hd ha)
  have bl : b.value ≤ B^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (logSearch_bounded ..) (Nat.mul_le_mul hd large)
  have aa : a.visits ≤ logSearchBound B B B :=
    Nat.le_trans (logSearch_visits ..) (logSearchBound_mono _ _ _ _ hd ha hb)
  have bb : b.visits ≤ logSearchBound B B B :=
    Nat.le_trans (logSearch_visits ..) (logSearchBound_mono _ _ _ _ hd large (by omega))
  obtain ⟨clock,top,bottom⟩ := cutFromLogs_bounds w D a.value b.value B dp large wn wd hd al bl
  refine ⟨?_,top,bottom⟩
  unfold roundAtBound
  change a.visits+b.visits+(cutFromLogs w D a.value b.value dp).visits+3 ≤ _
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
