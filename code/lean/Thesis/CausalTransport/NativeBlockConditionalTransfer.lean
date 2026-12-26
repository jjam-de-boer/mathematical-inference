import Thesis.CausalTransport.NativeBlockRiskTransfer

/-!
Conditioning uses the mass of its own evidence event. An unsupported
side cannot be assigned a posterior. When both sides are supported, a
positive lower bound on the evidence probability controls the amplification
of a joint-law error.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

private theorem abs_ratio (p : QProb) : QProb.Equiv p.toSignedRatio.magnitude p := by
  simp only [SignedRatio.magnitude, QProb.toSignedRatio, Int.natAbs_natCast, QProb.Equiv]

private theorem ratio_mul_sub (p c d : QProb) :
    SignedRatio.Equiv (SignedRatio.sub (p.mul c).toSignedRatio (p.mul d).toSignedRatio)
      (SignedRatio.mul p.toSignedRatio (SignedRatio.sub c.toSignedRatio d.toSignedRatio)) := by
  rw [QProb.toSignedRatio_mul, QProb.toSignedRatio_mul]
  exact SignedRatio.equiv_symm (SignedRatio.equiv_trans (SignedRatio.mul_add _ _ _)
    (SignedRatio.add_congr (SignedRatio.equiv_refl _) (SignedRatio.mul_neg _ _)))

private theorem cancelled_div_bound {s value error : QProb} (positive : 0 < s.num)
    (bound : QProb.LE (s.mul value) error) : QProb.LE value (error.div s positive) := by
  change s.num * value.num * error.den ≤ error.num * (s.den * value.den) at bound
  change value.num * (error.den * s.num) ≤ (error.num * s.den) * value.den
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using bound

/-- If the left evidence mass exceeds the discrepancy, the right evidence
is necessarily supported as well. A small or null left mass need not supply
this certificate. -/
theorem support_of_gap {X : Type} (left right : FiniteProbRecord X) (evidence : Event X) (ε : QProb)
    (close : MassClose ε (left.probVal evidence) (right.probVal evidence))
    (gap : ¬ QProb.LE (left.probVal evidence) ε) :
    right.EventPositive evidence := by
  by_cases positive : right.EventPositive evidence
  · exact positive
  · have zero : (right.probVal evidence).num = 0 := Nat.eq_zero_of_not_pos positive
    have qZero : QProb.Equiv (right.probVal evidence) QProb.zero := by
      simp only [QProb.Equiv, zero, Nat.zero_mul, QProb.zero]
    have before := ((massClose_iff _ _ _).mp close).1
    exact False.elim (gap (QProb.le_congr (QProb.equiv_refl _)
      (QProb.equiv_trans (QProb.add_congr qZero (QProb.equiv_refl _)) (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))) before))

/-- The probability of a fixed event conditional on evidence of mass at
least `floor` differs by at most `2ε / floor`. The hypotheses separately
certify support on both sides, the evidence mass, and the joint mass. -/
theorem conditional_event_close {X : Type} (left right : FiniteProbRecord X) (evidence event : Event X)
    (leftLive : left.EventPositive evidence) (rightLive : right.EventPositive evidence)
    (ε floor : QProb) (positiveFloor : 0 < floor.num) (enough : QProb.LE floor (left.probVal evidence))
    (evidenceClose : MassClose ε (left.probVal evidence) (right.probVal evidence))
    (jointClose : MassClose ε (left.probVal (fun x => evidence x && event x))
      (right.probVal (fun x => evidence x && event x))) :
    MassClose ((ε.add ε).div floor positiveFloor) ((left.conditionOn evidence leftLive).probVal event)
      ((right.conditionOn evidence rightLive).probVal event) := by
  let p := left.probVal evidence
  let q := right.probVal evidence
  let c := (left.conditionOn evidence leftLive).probVal event
  let d := (right.conditionOn evidence rightLive).probVal event
  have reconstructLeft : QProb.Equiv (p.mul c) (left.probVal (fun x => evidence x && event x)) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (left.conditionOn_probVal evidence event leftLive))
      (QProb.mul_div_cancel _ p leftLive)
  have reconstructRight : QProb.Equiv (q.mul d) (right.probVal (fun x => evidence x && event x)) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (right.conditionOn_probVal evidence event rightLive))
      (QProb.mul_div_cancel _ q rightLive)
  have first := (massClose_congr (QProb.equiv_refl _) reconstructLeft reconstructRight).mpr jointClose
  have sameD : MassClose QProb.zero d d := (massClose_iff _ _ _).mpr
    ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_zero _)) (QProb.le_refl _),
      QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_zero _)) (QProb.le_refl _)⟩
  have eReverse := (massClose_iff _ _ _).mpr
    ⟨((massClose_iff _ _ _).mp evidenceClose).2, ((massClose_iff _ _ _).mp evidenceClose).1⟩
  have productError := SignedRatio.product_error_bound q.toSignedRatio d.toSignedRatio p.toSignedRatio d.toSignedRatio
    ε QProb.zero QProb.one QProb.one eReverse sameD
    (QProb.le_congr (QProb.equiv_symm (abs_ratio _)) (QProb.equiv_refl _) (left.probVal_le_one evidence))
    (QProb.le_congr (QProb.equiv_symm (abs_ratio _)) (QProb.equiv_refl _)
      ((right.conditionOn evidence rightLive).probVal_le_one event))
  have second : MassClose ε (q.mul d) (p.mul d) := by
    rw [MassClose, QProb.toSignedRatio_mul, QProb.toSignedRatio_mul]
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans
      (QProb.add_congr (QProb.mul_one _) (QProb.one_mul _)) (QProb.add_zero _)) productError
  have combined := QProb.le_trans (SignedRatio.magnitude_sub_triangle
    (p.mul c).toSignedRatio (q.mul d).toSignedRatio (p.mul d).toSignedRatio) (QProb.add_le_add first second)
  have scaled := QProb.le_congr (QProb.equiv_trans (SignedRatio.magnitude_congr (ratio_mul_sub p c d))
    (QProb.equiv_trans (SignedRatio.magnitude_mul _ _) (QProb.mul_congr (abs_ratio p) (QProb.equiv_refl _))))
    (QProb.equiv_refl _) combined
  exact cancelled_div_bound positiveFloor
    (QProb.le_trans (QProb.mul_le_mul enough (QProb.le_refl _)) scaled)

end Thesis.Causality.NativeProtocols
