import Thesis.Probability.Distros.SharedSeedTargetCompetitiveBudget

/-!
# Degree of the remaining KL allowance

The entropy payment for nondominant labels leaves a residual
proportional to the square of the dominant transfer bound. At
separation k+1 this residual has degree 2(k+1), with a coefficient
determined entirely by the code size and target denominator.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance klPowerWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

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

/-- On the unit interval, increasing the exponent decreases the
power. This includes the boundary where actual rejection is zero. -/
theorem target_power_antitone {r : QProb} (unit : QProb.LE r QProb.one) {i j : Nat} (ordered : i ≤ j) :
    QProb.LE (oddsPower r j) (oddsPower r i) := by
  have above (k : Nat) : QProb.LE (oddsPower r k) QProb.one := by
    induction k with
    | zero => exact QProb.le_refl _
    | succ k ih => exact QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul unit ih)
  have read : i+(j-i) = j := by omega
  exact QProb.le_congr (QProb.equiv_trans (power_add r i (j-i)) (by rw [read]; exact QProb.equiv_refl _))
    (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) (above (j-i)))

/-- Integer coefficient of the surviving quantitative KL bound. -/
def targetKLConstant {n : Nat} (code : Code n) (target : Distro (Word n)) (k : Nat) : Nat :=
  let D := target.record.den
  let N := code.grid.cells.length
  (N*(2*D))*2*(N*(8*D)^k)*(N*(8*D)^k)

/-- The remaining KL allowance has an exact monomial form. -/
theorem targetKLAllowance_monomial {n : Nat} (code : Code n) (target : Distro (Word n))
    (k : Nat) (r : QProb) :
    Equiv (targetKLAllowance code target k r)
      (qreal (QProb.scale (targetKLConstant code target k) (oddsPower r ((k+1)+(k+1))))) := by
  let S := 8*target.record.den
  let N := code.grid.cells.length
  let C := N*(2*target.record.den)
  let A := N*S^k
  let U := targetDominantMassBound code target k r
  let P := oddsPower r (k+1)
  have transfer : QProb.Equiv U (QProb.scale A P) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.scale_congr N (scale_power S r k)) (QProb.equiv_refl r)) ?_
    simp only [A,P,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
    ac_rfl
  have both : QProb.Equiv (QProb.mul U U) (QProb.scale (A*A) (QProb.mul P P)) := by
    refine QProb.equiv_trans (QProb.mul_congr transfer transfer) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  have spread : Equiv (mul (qreal U) (qreal U)) (qreal (QProb.scale (A*A) (oddsPower r ((k+1)+(k+1))))) :=
    equiv_trans (mulReal U U) (eqReal (QProb.equiv_trans both (QProb.scale_congr _ (power_add r _ _))))
  let P2 := oddsPower r ((k+1)+(k+1))
  let square := QProb.scale (A*A) P2
  change Equiv (mul (qreal (QProb.ofNat C)) (mul (qreal (QProb.ofNat 2)) (mul (qreal U) (qreal U)))) _
  refine equiv_trans (mul_congr (equiv_refl _) (mul_congr (equiv_refl _) spread)) ?_
  refine equiv_trans (mul_congr (equiv_refl _) (mulReal (QProb.ofNat 2) square)) ?_
  refine equiv_trans (mulReal (QProb.ofNat C) (QProb.mul (QProb.ofNat 2) square)) (eqReal ?_)
  simp only [C,A,N,S,square,P2,targetKLConstant,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]
  ac_rfl

/-- An upper monomial of any degree no larger than twice the
separation. In particular at separation at least two the
allowance fits within the next-order geometry remainder. -/
theorem targetKLAllowance_bound {n : Nat} (code : Code n) (target : Distro (Word n))
    (k exponent : Nat) (r : QProb) (unit : QProb.LE r QProb.one) (degree : exponent ≤ (k+1)+(k+1)) :
    LE (targetKLAllowance code target k r)
      (qreal (QProb.scale (targetKLConstant code target k) (oddsPower r exponent))) := by
  refine (le_congr (equiv_symm (targetKLAllowance_monomial code target k r)) (equiv_refl _)).mp ?_
  exact (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr
    (QProb.scale_le_scale _ (target_power_antitone unit degree)))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
