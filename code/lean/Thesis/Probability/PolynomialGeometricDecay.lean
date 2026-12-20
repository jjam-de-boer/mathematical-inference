import Thesis.Probability.QProbOrder
import Thesis.Probability.PositiveRatio

/-!
A finite natural-number certificate for polynomial times geometric
decay. For a scale above one, split the exponent into `degree + 1`
blocks. The Bernoulli bound on each block leaves an inverse-linear
error after the polynomial is cancelled.
-/

namespace Thesis.Probability.PositiveRatio

private theorem block_growth {a b : Nat} (aPositive : 0 < a) (strict : a < b) (t : Nat) :
    (t + 1) * a ^ t ≤ a * b ^ t := by
  induction t with
  | zero => simpa only [Nat.pow_zero, Nat.zero_add, Nat.one_mul, Nat.mul_one] using aPositive
  | succ t ih =>
      have power : a ^ t ≤ b ^ t := Nat.pow_le_pow_left (Nat.le_of_lt strict) t
      calc
        _ = a * ((t + 1) * a ^ t) + a * a ^ t := by
          simp only [Nat.pow_succ, Nat.add_mul, Nat.mul_add, Nat.one_mul]
          simp only [Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ a * (a * b ^ t) + a * b ^ t :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_left _ power)
        _ = a * ((a + 1) * b ^ t) := by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        _ ≤ a * (b * b ^ t) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt strict))
        _ = _ := by rw [Nat.pow_succ, Nat.mul_comm b]

/-- A rational upper bound that tends to zero with the sample size.
The base has strictly larger numerator than denominator. -/
theorem decay_bound (base : PositiveRatio) (strict : base.den < base.num) (degree n : Nat) :
    QProb.LE ⟨(n + 1) ^ degree * base.den ^ n, base.num ^ n, Nat.pow_pos base.num_pos⟩
      ⟨(degree + 1) ^ degree * base.den ^ (degree + 1), n / (degree + 1) + 1, Nat.succ_pos _⟩ := by
  let k := degree + 1
  let t := n / k
  let r := n % k
  have split : t * k + r = n := by
    simpa only [t, r, Nat.add_comm, Nat.mul_comm] using Nat.mod_add_div n k
  have rSmall : r + 1 ≤ k := Nat.succ_le_of_lt (Nat.mod_lt n (Nat.succ_pos degree))
  have times : n + 1 ≤ (t + 1) * k := by
    rw [← split, Nat.add_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left rSmall _
  have growth := Nat.pow_le_pow_left (block_growth base.den_pos strict t) k
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at growth
  have rest := Nat.pow_le_pow_left (Nat.le_of_lt strict) r
  have combined : (t + 1) ^ k * base.den ^ n ≤ base.den ^ k * base.num ^ n := by
    have product := Nat.mul_le_mul growth rest
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, split] at product
    exact product
  have bounded : (n + 1) ^ degree * (t + 1) ≤ k ^ degree * (t + 1) ^ k := by
    have power := Nat.mul_le_mul_right (t + 1) (Nat.pow_le_pow_left times degree)
    rw [Nat.mul_pow, Nat.mul_right_comm, ← Nat.pow_succ] at power
    exact Nat.le_trans power (by rw [Nat.mul_comm]; exact Nat.le_refl _)
  change ((n + 1) ^ degree * base.den ^ n) * (t + 1) ≤ (k ^ degree * base.den ^ k) * base.num ^ n
  calc
    _ = ((n + 1) ^ degree * (t + 1)) * base.den ^ n := by ac_rfl
    _ ≤ (k ^ degree * (t + 1) ^ k) * base.den ^ n := Nat.mul_le_mul_right _ bounded
    _ = k ^ degree * ((t + 1) ^ k * base.den ^ n) := by ac_rfl
    _ ≤ k ^ degree * (base.den ^ k * base.num ^ n) := Nat.mul_le_mul_left _ combined
    _ = _ := by ac_rfl

/-- An explicit finite size makes the polynomial-geometric term at most
any requested nonzero rational tolerance. There is no search over
unbounded types or appeal to an unspecified asymptotic estimate. -/
theorem decay_below (base : PositiveRatio) (strict : base.den < base.num) (degree n : Nat)
    (tolerance : QProb) (positive : 0 < tolerance.num)
    (large : (degree + 1) * ((degree + 1) ^ degree * base.den ^ (degree + 1)) * tolerance.den ≤ n) :
    QProb.LE ⟨(n + 1) ^ degree * base.den ^ n, base.num ^ n, Nat.pow_pos base.num_pos⟩ tolerance := by
  apply QProb.le_trans (decay_bound base strict degree n)
  let k := degree + 1
  let coefficient := k ^ degree * base.den ^ k
  change coefficient * tolerance.den ≤ tolerance.num * (n / k + 1)
  have size : coefficient * tolerance.den ≤ n / k := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos degree)).mpr
    calc
      _ = k * coefficient * tolerance.den := by
        change (coefficient * tolerance.den) * k = _
        ac_rfl
      _ ≤ n := large
  exact Nat.le_trans size <| Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ positive)

end Thesis.Probability.PositiveRatio
