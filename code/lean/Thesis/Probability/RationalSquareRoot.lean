import Thesis.Probability.Core
import Init.Data.Nat.Gcd

namespace Thesis.Probability.QProb

/-!
# Exact square roots of nonnegative rational presentations

If (a/b) has a rational square root, (ab) has an integer square root.
Search for the integer root by bisection and return its quotient by
(b). The divisibility proof works with arbitrary presentations and
includes zero. All bounds come from the input fraction.
-/

private def floorRootBetween (value lower upper : Nat)
    (below : lower * lower ≤ value) (above : value < upper * upper)
    (ordered : lower < upper) :
    {root : Nat // root * root ≤ value ∧ value < (root + 1) * (root + 1)} :=
  if adjacent : upper = lower + 1 then
    ⟨lower, below, adjacent ▸ above⟩
  else
    let middle := lower + (upper - lower) / 2
    have moveLower : lower < middle := by omega
    have moveUpper : middle < upper := by omega
    if chooseLower : middle * middle ≤ value then
      floorRootBetween value middle upper chooseLower above moveUpper
    else
      floorRootBetween value lower middle below (Nat.lt_of_not_ge chooseLower) moveLower
termination_by upper - lower
decreasing_by all_goals omega

private def floorRoot (value : Nat) : {root : Nat // root * root ≤ value ∧ value < (root + 1) * (root + 1)} :=
  floorRootBetween value 0 (value + 1) (by simp) (by
    have grows : value + 1 ≤ (value + 1) * (value + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (value + 1) (show 1 ≤ value + 1 by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self value) grows) (Nat.succ_pos value)

/-- Compute a rational square root when it exists. -/
def squareRoot? (value : QProb) : Option QProb :=
  let root := (floorRoot (value.num * value.den)).val
  if root * root = value.num * value.den then some ⟨root, value.den, value.den_pos⟩ else none

theorem squareRoot?_some {value root : QProb} (found : value.squareRoot? = some root) :
    Equiv (mul root root) value := by
  unfold squareRoot? at found
  dsimp only at found
  split at found
  · rename_i square
    cases found
    change (floorRoot (value.num * value.den)).val * (floorRoot (value.num * value.den)).val *
      value.den = value.num * (value.den * value.den)
    rw [square, Nat.mul_assoc]
  · cases found

/-- Rational compatibility of the squared value guarantees that bisection
finds its root, with the same rational value as the supplied witness. -/
theorem squareRoot?_complete (value witness : QProb) (square : Equiv (mul witness witness) value) :
    ∃ root, value.squareRoot? = some root ∧ Equiv root witness := by
  change witness.num * witness.num * value.den = value.num * (witness.den * witness.den) at square
  have crossed : (witness.num * value.den) ^ 2 = (value.num * value.den) * witness.den ^ 2 := by
    simp only [Nat.pow_two]
    calc
      _ = (witness.num * witness.num * value.den) * value.den := by ac_rfl
      _ = _ := by rw [square]; ac_rfl
  have divisibility : witness.den ∣ witness.num * value.den := by
    apply (Nat.pow_dvd_pow_iff (n := 2) (by decide)).mp
    rw [crossed]
    exact Nat.dvd_mul_left _ _
  obtain ⟨root, clears⟩ := divisibility
  have exactSquare : root * root = value.num * value.den := by
    have scaled : witness.den ^ 2 * (root * root) = witness.den ^ 2 * (value.num * value.den) := by
      rw [clears, Nat.mul_pow, Nat.pow_two root, Nat.mul_comm (value.num * value.den)] at crossed
      exact crossed
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos witness.den_pos) scaled
  let computed := floorRoot (value.num * value.den)
  have computedEq : computed.val = root := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro larger
      have strictly := Nat.mul_self_lt_mul_self larger
      rw [exactSquare] at strictly
      exact (Nat.not_lt_of_ge computed.property.1) strictly
    · apply Nat.le_of_not_gt
      intro larger
      have squareLe : (computed.val + 1) * (computed.val + 1) ≤ root * root :=
        Nat.mul_le_mul larger larger
      rw [exactSquare] at squareLe
      exact (Nat.not_lt_of_ge squareLe) computed.property.2
  refine ⟨⟨root, value.den, value.den_pos⟩, ?_, ?_⟩
  · change (if computed.val * computed.val = value.num * value.den then
      some (⟨computed.val, value.den, value.den_pos⟩ : QProb) else none) = _
    rw [computedEq, if_pos exactSquare]
  · change root * witness.den = witness.num * value.den
    rw [clears, Nat.mul_comm]

end Thesis.Probability.QProb
