import Thesis.Probability.ConstructiveRealEntropyVectorConcavity

/-!
# Keeping both corrections in a leading transfer cell

The physical probability has a leading homogeneous part and an
error one power smaller. The actual ledger log score differs from
the target log score by first order in rejection. The probability
cap pays for this change in score, and the target score cap pays
for the probability error.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal

/-- A cell whose score has the positive target log ratio keeps
the product of the leading transfer with that exact log ratio.
Both remaining products are explicit error allowances. The
actual log score itself can have either sign. -/
theorem leading_transfer_score (transfer ideal transferError upper actual target scoreError scoreCap : ConstructiveReal)
    (transferNonneg : LE zero transfer) (targetNonneg : LE zero target)
    (transferErrNonneg : LE zero transferError) (scoreErrNonneg : LE zero scoreError)
    (transferClose : LE transfer (add ideal transferError)) (transferUpper : LE transfer upper)
    (scoreClose : LE actual (add target scoreError)) (targetUpper : LE target scoreCap) :
    LE (mul transfer actual)
      (add (mul ideal target) (add (mul transferError scoreCap) (mul upper scoreError))) := by
  have main := mul_le_mul_nonnegative_right targetNonneg transferClose
  have account := (le_congr (equiv_refl _) (add_mul _ _ _)).mp main
  have correction := mul_le_mul_nonnegative transferErrNonneg targetUpper
  have leading := le_trans account (add_le_add (le_refl _) correction)
  have change := (le_congr (equiv_refl _) (mul_add _ _ _)).mp
    (mul_le_mul_nonnegative transferNonneg scoreClose)
  have changeError := mul_le_mul_nonnegative_right scoreErrNonneg transferUpper
  exact le_trans change ((le_congr (equiv_refl _) (add_assoc _ _ _)).mp (add_le_add leading changeError))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
