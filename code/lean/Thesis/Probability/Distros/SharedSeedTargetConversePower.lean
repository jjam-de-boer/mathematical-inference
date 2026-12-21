import Thesis.Probability.Distros.SharedSeedLocalTransfer

/-!
# Sharp power bound for the leading fibre

The physical single-flip rejection pays for modal mass times total
odds. Once the modal mass is within a linear allowance of its target
mass, the total odds are at most rejection divided by the target
mass, up to a quadratic error. For higher-degree transfers we
propagate this error using the shrinking odds cap, retaining a
full extra power of rejection at every degree.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord

private theorem scale_twice_power (c : Nat) (r : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.scale c r) k) (QProb.scale (c^k) (oddsPower r k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul,QProb.scale,Nat.pow_succ]
    ac_rfl

private theorem mul_power (a b : QProb) (k : Nat) :
    QProb.Equiv (oddsPower (QProb.mul a b) k) (QProb.mul (oddsPower a k) (oddsPower b k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul]
    ac_rfl

/-- Linear control of the modal mass raises the odds bound only by
a term of second order. The proof uses no division by actual
rejection and applies to deterministic components. -/
theorem target_converse_odds_bound (q : PositiveRatio) (D S C : Nat) (r m s : QProb)
    (inverse : QProb.LE q.inv.toQProb (QProb.ofNat D))
    (odds : QProb.LE s (QProb.scale S r))
    (paid : QProb.LE (QProb.mul m s) r)
    (lower : QProb.LE q.toQProb (QProb.add m (QProb.scale C r))) :
    QProb.LE s (QProb.add (QProb.mul q.inv.toQProb r) (QProb.scale (D*(C*S)) (oddsPower r 2))) := by
  let x := q.inv.toQProb
  let err := QProb.scale (C*S) (oddsPower r 2)
  have payErr : QProb.LE (QProb.mul (QProb.scale C r) s) err := by
    refine QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.mul_le_mul (QProb.le_refl _) odds)
    simp only [err,oddsPower,QProb.Equiv,QProb.mul,QProb.scale,QProb.one,Nat.mul_one]
    ac_rfl
  have before : QProb.LE (QProb.mul q.toQProb s) (QProb.add r err) :=
    QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _)
      (QProb.mul_le_mul lower (QProb.le_refl s))) (QProb.add_le_add paid payErr)
  have invert : QProb.Equiv (QProb.mul x q.toQProb) QProb.one := by
    simp only [x,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv,QProb.mul,QProb.one,Nat.mul_one,Nat.one_mul]
    exact Nat.mul_comm _ _
  have unscale : QProb.Equiv (QProb.mul x (QProb.mul q.toQProb s)) s :=
    QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _))
      (QProb.equiv_trans (QProb.mul_congr invert (QProb.equiv_refl s)) (QProb.one_mul s))
  have raw := QProb.le_congr unscale (QProb.mul_add_distrib x r err)
    (QProb.mul_le_mul (QProb.le_refl x) before)
  have capErr : QProb.LE (QProb.mul x err) (QProb.scale (D*(C*S)) (oddsPower r 2)) := by
    refine QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.mul_le_mul inverse (QProb.le_refl err))
    simp only [err,QProb.Equiv,QProb.mul,QProb.ofNat,QProb.scale,Nat.one_mul,Nat.mul_assoc]
  exact QProb.le_trans raw (QProb.add_le_add (QProb.le_refl _) capErr)

/-- The scaled peak factor at degree k+2 has the sharp leading
coefficient. The coefficient uses reciprocals of the exact target
mass, while all rounding and comparison allowances have rational
constants determined by the two linear bounds. -/
theorem target_converse_peak_bound (q : PositiveRatio) (D S C : Nat) (r m s : QProb)
    (inverse : QProb.LE q.inv.toQProb (QProb.ofNat D)) (size : D ≤ S)
    (odds : QProb.LE s (QProb.scale S r))
    (paid : QProb.LE (QProb.mul m s) r)
    (lower : QProb.LE q.toQProb (QProb.add m (QProb.scale C r))) (k : Nat) :
    QProb.LE (QProb.mul m (oddsPower s (k+2)))
      (QProb.add (QProb.mul (oddsPower q.inv.toQProb (k+1)) (oddsPower r (k+2)))
        (QProb.scale ((k+1)*S^k*(D*(C*S))) (oddsPower r (k+3)))) := by
  let x := q.inv.toQProb
  let root := QProb.mul x r
  let cap := QProb.scale S r
  let E := D*(C*S)
  let err := QProb.scale E (oddsPower r 2)
  have rootCap : QProb.LE root cap := by
    refine QProb.le_congr (QProb.equiv_refl _) ?_
      (QProb.mul_le_mul (QProb.le_trans inverse (show QProb.LE (QProb.ofNat D) (QProb.ofNat S) from by
        simpa only [QProb.LE,QProb.ofNat,Nat.mul_one] using size)) (QProb.le_refl r))
    simp only [cap,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]
  have shape := target_converse_odds_bound q D S C r m s inverse odds paid lower
  have upper := oddsPower_le_add rootCap odds shape k
  have initial : QProb.LE (QProb.mul m (oddsPower s (k+2))) (QProb.mul r (oddsPower s (k+1))) :=
    QProb.le_congr (QProb.mul_assoc m s (oddsPower s (k+1))) (QProb.equiv_refl _)
      (QProb.mul_le_mul paid (QProb.le_refl _))
  have multiplied := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
    (QProb.mul_le_mul (QProb.le_refl r) upper)
  have leading : QProb.Equiv (QProb.mul r (oddsPower root (k+1)))
      (QProb.mul (oddsPower x (k+1)) (oddsPower r (k+2))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (mul_power x r (k+1))) ?_
    simp only [oddsPower,QProb.Equiv,QProb.mul]
    ac_rfl
  have remainder : QProb.Equiv
      (QProb.mul r (QProb.scale (k+1) (QProb.mul (oddsPower cap k) err)))
      (QProb.scale ((k+1)*S^k*E) (oddsPower r (k+3))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.scale_congr (k+1)
      (QProb.mul_congr (scale_twice_power S r k) (QProb.equiv_refl err)))) ?_
    simp only [err,oddsPower,QProb.Equiv,QProb.mul,QProb.scale,QProb.one,Nat.mul_one]
    ac_rfl
  exact QProb.le_trans initial
    (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr leading remainder) multiplied)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
