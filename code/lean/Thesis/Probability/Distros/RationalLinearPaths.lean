import Thesis.Probability.Distros.RationalLinearHomogenization

/-!
# Rational motion in a system of linear inequalities

Every row changes affinely along a line. Its signed slack at the origin
and its slope determine the exact first point at which an increasing
row becomes tight. The scalar calculations compare rational values
extensionally, including unreduced fractions and zero displacements.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

/-- Coordinatewise difference is a direction between two assignments. -/
def difference (target origin : Fin n → SignedRatio) : Fin n → SignedRatio :=
  fun i => sub (target i) (origin i)

/-- Move from an assignment in a supplied direction by a rational distance. -/
def advance (origin direction : Fin n → SignedRatio) (step : SignedRatio) : Fin n → SignedRatio :=
  fun i => add (origin i) (mul step (direction i))

theorem dot_zero_values (n : Nat) (row : Fin n → Int) :
    Equiv (dot n row (fun _ => zero)) zero := by
  induction n with
  | zero => exact equiv_refl _
  | succ n ih =>
    exact equiv_trans (add_congr (scaleInt_zero _) (ih _)) (zero_add zero)

theorem dot_add_values (n : Nat) (row : Fin n → Int) (x y : Fin n → SignedRatio) :
    Equiv (dot n row (fun i => add (x i) (y i))) (add (dot n row x) (dot n row y)) := by
  induction n with
  | zero => exact equiv_symm (zero_add zero)
  | succ n ih =>
    exact equiv_trans (add_congr (scaleInt_add _ _ _) (ih _ _ _)) (add_interchange _ _ _ _)

theorem dot_difference (n : Nat) (row : Fin n → Int) (x y : Fin n → SignedRatio) :
    Equiv (dot n row (difference x y)) (sub (dot n row x) (dot n row y)) := by
  induction n with
  | zero => exact equiv_symm ((sub_equiv_zero_iff _ _).mpr (equiv_refl _))
  | succ n ih =>
    refine equiv_trans (add_congr (scaleInt_sub _ _ _) (ih _ _ _)) ?_
    unfold sub
    refine equiv_trans (add_interchange _ _ _ _) (add_congr (equiv_refl _) ?_)
    exact equiv_symm (neg_add _ _)

theorem dot_advance (n : Nat) (row : Fin n → Int) (origin direction : Fin n → SignedRatio)
    (step : SignedRatio) :
    Equiv (dot n row (advance origin direction step))
      (add (dot n row origin) (mul step (dot n row direction))) :=
  equiv_trans (dot_add_values n row origin _) (add_congr (equiv_refl _) (dot_mul_values n row direction step))

theorem advance_between_one (origin target : Fin n → SignedRatio) (i : Fin n) :
    Equiv (advance origin (difference target origin) one i) (target i) := by
  unfold advance difference sub
  refine equiv_trans (add_congr (equiv_refl _) (one_mul _)) ?_
  refine equiv_trans (equiv_symm (add_assoc _ _ _)) ?_
  refine equiv_trans (add_congr (add_comm _ _) (equiv_refl _)) ?_
  refine equiv_trans (add_assoc _ _ _) ?_
  exact equiv_trans (add_congr (equiv_refl _) ((sub_equiv_zero_iff _ _).mpr (equiv_refl _))) (add_zero _)

def Inequality.slack (row : Inequality n) (values : Fin n → SignedRatio) : SignedRatio :=
  sub row.bound (dot n row.coefficients values)

def Inequality.Tight (row : Inequality n) (values : Fin n → SignedRatio) : Prop :=
  Equiv (dot n row.coefficients values) row.bound

instance (row : Inequality n) (values : Fin n → SignedRatio) : Decidable (row.Tight values) :=
  inferInstanceAs (Decidable (Equiv (dot n row.coefficients values) row.bound))

/-- Strictness is positive slack on a row known to hold. -/
def Inequality.Strict (row : Inequality n) (values : Fin n → SignedRatio) : Prop :=
  0 < (row.slack values).num

instance (row : Inequality n) (values : Fin n → SignedRatio) : Decidable (row.Strict values) :=
  inferInstanceAs (Decidable (0 < (row.slack values).num))

theorem Inequality.strict_of_holds (row : Inequality n) (values : Fin n → SignedRatio)
    (valid : row.Holds values) (loose : ¬ row.Tight values) : row.Strict values := by
  have nonnegative : 0 ≤ (row.slack values).num := valid
  have notZero : (row.slack values).num ≠ 0 := by
    intro vanished
    exact loose (equiv_symm ((sub_equiv_zero_iff _ _).mp ((equiv_zero_iff _).mpr vanished)))
  change 0 < (row.slack values).num
  omega

theorem Inequality.holds_of_strict (row : Inequality n) (values : Fin n → SignedRatio)
    (strict : row.Strict values) : row.Holds values := Int.le_of_lt strict

theorem Inequality.tight_of_holds_not_strict (row : Inequality n) (values : Fin n → SignedRatio)
    (valid : row.Holds values) (notStrict : ¬ row.Strict values) : row.Tight values := by
  have nonnegative : 0 ≤ (row.slack values).num := valid
  have notPositive : ¬ 0 < (row.slack values).num := notStrict
  have vanished : (row.slack values).num = 0 := by omega
  exact equiv_symm ((sub_equiv_zero_iff _ _).mp ((equiv_zero_iff _).mpr vanished))

theorem Inequality.holds_advance_iff (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (step : SignedRatio) : row.Holds (advance origin direction step) ↔
      LE (mul step (dot n row.coefficients direction)) (row.slack origin) := by
  unfold Inequality.Holds Inequality.slack
  exact (le_congr (equiv_trans (dot_advance n row.coefficients origin direction step) (add_comm _ _))
    (equiv_refl _)).trans (add_le_iff_le_sub _ _ _)

/-- An increasing row reaches equality at its slack divided by its slope. -/
def Inequality.exitStep (row : Inequality n) (origin direction : Fin n → SignedRatio) : SignedRatio :=
  let slope := dot n row.coefficients direction
  if increasing : 0 < slope.num then
    mul (positiveInverse slope increasing) (row.slack origin)
  else zero

theorem Inequality.exitStep_mul (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (increasing : 0 < (dot n row.coefficients direction).num) :
    Equiv (mul (row.exitStep origin direction) (dot n row.coefficients direction)) (row.slack origin) := by
  rw [Inequality.exitStep, dif_pos increasing]
  exact equiv_trans (mul_comm _ _) (rescale_unscale _ increasing _)

theorem Inequality.holds_advance_increasing_iff (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (step : SignedRatio) (increasing : 0 < (dot n row.coefficients direction).num) :
    row.Holds (advance origin direction step) ↔ LE step (row.exitStep origin direction) := by
  let slope := dot n row.coefficients direction
  refine (row.holds_advance_iff origin direction step).trans ?_
  refine (le_congr (mul_comm step slope) (equiv_symm (equiv_trans (mul_comm _ _)
    (row.exitStep_mul origin direction increasing)))).trans ?_
  exact mul_le_mul_positive_iff slope _ _ increasing

theorem Inequality.tight_at_exitStep (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (increasing : 0 < (dot n row.coefficients direction).num) :
    row.Tight (advance origin direction (row.exitStep origin direction)) := by
  refine equiv_trans (dot_advance n row.coefficients origin direction _) ?_
  refine equiv_trans (add_congr (equiv_refl _) (row.exitStep_mul origin direction increasing)) ?_
  unfold Inequality.slack sub
  refine equiv_trans (equiv_symm (add_assoc _ _ _)) ?_
  refine equiv_trans (add_congr (add_comm _ _) (equiv_refl _)) ?_
  refine equiv_trans (add_assoc _ _ _) ?_
  exact equiv_trans (add_congr (equiv_refl _) ((sub_equiv_zero_iff _ _).mpr (equiv_refl _))) (add_zero _)

theorem zero_le_iff_nonnegative (value : SignedRatio) : LE zero value ↔ 0 ≤ value.num := by
  rw [le_iff_cross]
  simp [zero]

theorem le_zero_iff_nonpositive (value : SignedRatio) : LE value zero ↔ value.num ≤ 0 := by
  rw [le_iff_cross]
  simp [zero]

theorem Inequality.strict_iff (row : Inequality n) (values : Fin n → SignedRatio) :
    row.Strict values ↔ ¬ LE row.bound (dot n row.coefficients values) := by
  rw [le_iff_cross]
  unfold Inequality.Strict Inequality.slack sub add neg
  simp only [Int.neg_mul]
  constructor
  · intro positive reverse
    omega
  · intro excluded
    have strict := Int.lt_of_not_ge excluded
    omega

theorem Inequality.dot_advance_flat (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (step : SignedRatio) (flat : Equiv (dot n row.coefficients direction) zero) :
    Equiv (dot n row.coefficients (advance origin direction step)) (dot n row.coefficients origin) :=
  equiv_trans (dot_advance n row.coefficients origin direction step)
    (equiv_trans (add_congr (equiv_refl _) (equiv_trans (mul_congr (equiv_refl _) flat) (mul_zero _)))
      (add_zero _))

theorem Inequality.dot_advance_nonincreasing (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (step : SignedRatio) (forward : LE zero step) (decreasing : (dot n row.coefficients direction).num ≤ 0) :
    LE (dot n row.coefficients (advance origin direction step)) (dot n row.coefficients origin) := by
  have shift : LE (mul step (dot n row.coefficients direction)) zero :=
    (le_zero_iff_nonpositive _).mpr
      (Int.mul_nonpos_of_nonneg_of_nonpos ((zero_le_iff_nonnegative _).mp forward) decreasing)
  exact (le_congr (equiv_symm (dot_advance n row.coefficients origin direction step)) (add_zero _)).mp
    (add_le_add (le_refl _) shift)

theorem Inequality.strict_advance_increasing (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (step : SignedRatio) (increasing : 0 < (dot n row.coefficients direction).num)
    (before : ¬ LE (row.exitStep origin direction) step) :
    row.Strict (advance origin direction step) := by
  let start := dot n row.coefficients origin
  let slope := dot n row.coefficients direction
  let exit := row.exitStep origin direction
  apply (row.strict_iff _).mpr
  intro reverse
  apply before
  have moved : LE (add (mul exit slope) start) (add (mul step slope) start) :=
    (le_congr
      (equiv_trans (equiv_symm (row.tight_at_exitStep origin direction increasing))
        (equiv_trans (dot_advance n row.coefficients origin direction exit) (add_comm _ _)))
      (equiv_trans (dot_advance n row.coefficients origin direction step) (add_comm _ _))).mp reverse
  have cancelled : Equiv (sub (add (mul step slope) start) start) (mul step slope) :=
    equiv_trans (add_congr (add_comm _ _) (equiv_refl _)) (add_sub_cancel_left _ _)
  have compared : LE (mul exit slope) (mul step slope) :=
    (le_congr (equiv_refl _) cancelled).mp ((add_le_iff_le_sub _ _ _).mp moved)
  apply (mul_le_mul_positive_iff slope _ _ increasing).mp
  exact (le_congr (mul_comm _ _) (mul_comm _ _)).mp compared

theorem Inequality.exitStep_nonnegative (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (valid : row.Holds origin) (increasing : 0 < (dot n row.coefficients direction).num) :
    LE zero (row.exitStep origin direction) := by
  apply (zero_le_iff_nonnegative _).mpr
  rw [Inequality.exitStep, dif_pos increasing]
  exact Int.mul_nonneg (by exact Int.natCast_nonneg _) valid

theorem Inequality.exitStep_positive (row : Inequality n) (origin direction : Fin n → SignedRatio)
    (valid : row.Strict origin) (increasing : 0 < (dot n row.coefficients direction).num) :
    ¬ LE (row.exitStep origin direction) zero := by
  intro before
  have nonpositive := (le_zero_iff_nonpositive _).mp before
  rw [Inequality.exitStep, dif_pos increasing] at nonpositive
  have slopeDen := (dot n row.coefficients direction).den_pos
  have positive : 0 < (mul (positiveInverse _ increasing) (row.slack origin)).num :=
    Int.mul_pos (by change 0 < ((dot n row.coefficients direction).den : Int); omega) valid
  omega

end Thesis.Probability.Distros.RationalLinear
