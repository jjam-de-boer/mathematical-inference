import Thesis.Probability.ConstructiveRealEntropyVectorConcavity
import Thesis.Probability.ConstructiveRealPolynomialExpression

/-!
# Paying for nondominant labels and the KL residual

Accepted transfer is bounded by the nondominant seed mass plus a
higher-order contribution from the chosen labels. The KL residual
is quadratic in that combined mass. A fixed slack in the
conditional seed entropy pays for the part of KL involving the
nondominant labels. The remaining error is quadratic only in the
higher-order contribution.

The inequality below retains the ledger charge, which may be
linear for a unique heaviest word or a product of two rejection
masses for tied words.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal

private def halfReal := ofSignedRatio ⟨1,2,by decide⟩
private def quarterReal := ofSignedRatio ⟨1,4,by decide⟩
private def twice := ofSignedRatio ⟨2,1,by decide⟩

private theorem square_add_bound (a b : ConstructiveReal) :
    LE (mul (add a b) (add a b))
      (add (mul twice (mul a a)) (mul twice (mul b b))) := by
  let Expr := RationalPolynomial.Expression 2
  let A : Expr := .coordinate 0
  let B : Expr := .coordinate 1
  let T : Expr := .constant ⟨2,1,by decide⟩
  have identity := RationalPolynomial.Expression.equalityCheck_sound_real
    (.add (.mul (.add A B) (.add A B)) (.mul (.sub A B) (.sub A B)))
    (.add (.mul T (.mul A A)) (.mul T (.mul B B)))
    (by decide +kernel) (fun i => if i.val = 0 then a else b)
  exact (le_congr (add_zero _) identity).mp (add_le_add (le_refl _) (square_nonnegative (sub a b)))

/-- The portion of the quadratic transfer error due to discarded
mass is at most half that mass. The other portion keeps its quadratic
order in the contribution of the chosen labels. -/
theorem modal_kl_budget (T A U K : ConstructiveReal) (T0 : LE zero T) (A0 : LE zero A) (K0 : LE zero K)
    (transfer : LE T (add A U)) (small : LE (mul K A) quarterReal) :
    LE (mul K (mul T T)) (add (mul halfReal A) (mul K (mul twice (mul U U)))) := by
  have quad := le_trans (square_le_square T0 transfer) (square_add_bound A U)
  have both := (le_congr (equiv_refl _) (mul_add _ _ _)).mp (mul_le_mul_nonnegative K0 quad)
  have reorder : Equiv (mul K (mul twice (mul A A))) (mul (mul K A) (mul twice A)) := by
    let Expr := RationalPolynomial.Expression 3
    let coefficient : Expr := .coordinate 0
    let mass : Expr := .coordinate 1
    let two : Expr := .coordinate 2
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.mul coefficient (.mul two (.mul mass mass))) (.mul (.mul coefficient mass) (.mul two mass))
      (by decide +kernel) (fun i => match i.val with | 0 => K | 1 => A | _ => twice)
  have positiveTwo : LE zero twice := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have scale := mul_le_mul_nonnegative_right (mul_nonnegative positiveTwo A0) small
  have fold : Equiv (mul quarterReal (mul twice A)) (mul halfReal A) :=
    equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr (equiv_trans (ofSignedRatio_mul _ _)
      ((ofSignedRatio_equiv_iff _ _).mpr (by decide +kernel))) (equiv_refl _))
  exact le_trans both (add_le_add ((le_congr (equiv_symm reorder) fold).mp scale) (le_refl _))

/-- The score budget after paying for nondominant labels. The
concentration penalty is retained even when the candidate's saving
over the one-flip reference is negative. -/
theorem directed_entropy_budget (gain KL chosen discarded ledger loss A U K c penalty : ConstructiveReal)
    (decomposition : Equiv gain (sub (add KL (add chosen discarded)) (add ledger loss)))
    (A0 : LE zero A) (K0 : LE zero K) (small : LE (mul K A) quarterReal)
    (T : ConstructiveReal) (T0 : LE zero T) (transfer : LE T (add A U))
    (kl : LE KL (mul K (mul T T))) (discard : LE discarded (mul c A))
    (payLoss : LE (add (mul c A) A) loss) (payLedger : LE penalty ledger) :
    LE gain (sub (add chosen (mul K (mul twice (mul U U)))) (add (mul halfReal A) penalty)) := by
  let remainder := mul K (mul twice (mul U U))
  let bottom := add penalty (add (mul c A) A)
  let top := add (add (mul halfReal A) remainder) (add chosen (mul c A))
  have remain := modal_kl_budget T A U K T0 A0 K0 transfer small
  have above : LE (add KL (add chosen discarded)) top :=
    add_le_add (le_trans kl remain) (add_le_add (le_refl _) discard)
  have below : LE bottom (add ledger loss) := add_le_add payLedger payLoss
  have order := add_le_add above ((neg_le_neg_iff _ _).mpr below)
  have arrange : Equiv (sub top bottom) (sub (add chosen remainder) (add (mul halfReal A) penalty)) := by
    let Expr := RationalPolynomial.Expression 5
    let M : Expr := .coordinate 0
    let G : Expr := .coordinate 1
    let R : Expr := .coordinate 2
    let W : Expr := .coordinate 3
    let P : Expr := .coordinate 4
    let H : Expr := .constant ⟨1,2,by decide⟩
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub (.add (.add (.mul H M) R) (.add G W)) (.add P (.add W M)))
      (.sub (.add G R) (.add (.mul H M) P))
      (by decide +kernel) (fun i => match i.val with | 0 => A | 1 => chosen | 2 => remainder | 3 => mul c A | _ => penalty)
  exact (le_congr (equiv_symm decomposition) arrange).mp order

/-- Competitive protocols must pay both the remaining discarded
mass and their ledger penalty from the chosen transfer score and
its quadratic error. -/
theorem competitive_charge_le_transfer (gain chosen remainder A penalty : ConstructiveReal)
    (competitive : LE zero gain)
    (budget : LE gain (sub (add chosen remainder) (add (mul halfReal A) penalty))) :
    LE (add (mul halfReal A) penalty) (add chosen remainder) :=
  (zero_le_sub_iff _ _).mp (le_trans competitive budget)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
