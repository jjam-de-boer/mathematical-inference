import Thesis.Probability.Distros.SharedSeedTargetCompetitiveBudget

/-!
# Reading entropy payments as rational mass bounds

The useful consequence of an entropy charge is a bound on a
physical probability. Fixed rational payment rates yield linear
bounds. A payment with actual rejection as its rate yields a
division only when that rate is supported, as needed for a split
between tied heaviest words.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qOrder {p q : QProb} : LE (qreal p) (qreal q) ↔ QProb.LE p q :=
  (ofSignedRatio_le_iff _ _).trans (SignedRatio.toSignedRatio_le_iff _ _)

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

/-- Cancel a supported rational payment rate. The conclusion
concerns exact rational probability so it can feed back into
the physical transfer bounds. -/
theorem target_cancel_charge (rate : PositiveRatio) (mass cap : QProb)
    (charged : LE (mul (qreal mass) (qreal rate.toQProb)) (qreal (QProb.mul cap rate.toQProb))) :
    QProb.LE mass cap := by
  have multiplied := (le_congr (mul_comm _ _) (equiv_trans
    (equiv_symm (mulReal cap rate.toQProb)) (mul_comm _ _))).mp charged
  exact qOrder.mp ((mul_le_mul_positive_iff (qreal rate.toQProb) rate (le_refl _) _ _).mp multiplied)

/-- Multiplying an entropy budget by the reciprocal of a fixed
rational charge bounds the amount of seed or rejection mass
that could pay that charge. -/
theorem target_inverse_charge (size : Nat) (live : 0 < size) (mass limit : QProb)
    (bound : LE (mul (qreal mass) (qreal ⟨1,size,live⟩)) (qreal limit)) :
    QProb.LE mass (QProb.scale size limit) := by
  let rate : PositiveRatio := ⟨1,size,Nat.zero_lt_one,live⟩
  have reciprocal : QProb.Equiv limit (QProb.mul (QProb.scale size limit) rate.toQProb) := by
    simp only [rate,PositiveRatio.toQProb,QProb.Equiv,QProb.mul,QProb.scale,Nat.mul_one]
    ac_rfl
  exact target_cancel_charge rate mass (QProb.scale size limit)
    ((le_congr (equiv_refl _) (eqReal reciprocal)).mp bound)

/-- Drop either of two paid amounts when both are nonnegative. -/
theorem target_charge_parts {first second budget : ConstructiveReal}
    (firstNonneg : LE zero first) (secondNonneg : LE zero second) (bound : LE (add first second) budget) :
    LE first budget ∧ LE second budget := by
  exact ⟨le_trans ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl _) secondNonneg)) bound,
    le_trans ((le_congr (zero_add _) (equiv_refl _)).mp (add_le_add firstNonneg (le_refl _))) bound⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
