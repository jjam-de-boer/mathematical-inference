import Thesis.Probability.PositiveRatio

/-!
# A rational power scale for finite logarithmic bins

A rational feasible point can use arbitrary denominators. Once a common
multiple `D` of those denominators and the bin resolution is known, the
base `1 + 1/D` realizes every coordinate by an integer power. The two
bounds below keep the chart's precision meaningful even if `D` grows:
a full unit reduces reciprocal powers at least by half, while a (1/h)
step changes a power by a factor at most `h/(h-1)`.
-/

namespace Thesis.Probability.PositiveRatio

/-- Rational base chosen after the feasible chart representatives are fixed. -/
def nearOne (D : Nat) (positive : 0 < D) : PositiveRatio :=
  ⟨D + 1, D, Nat.succ_pos _, positive⟩

theorem one_le_nearOne (D : Nat) (positive : 0 < D) : LE one (nearOne D positive) := by
  change 1 * D ≤ (D + 1) * 1
  simp

/-- The first two terms of the binomial expansion, with a factor of
`D` on both sides to avoid a negative exponent at `m = 0`. -/
private theorem nearOne_lower_nat (D m : Nat) :
    D ^ m * (D + m) ≤ (D + 1) ^ m * D := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : D * (D + (m + 1)) ≤ (D + 1) * (D + m) := by
      rw [← Nat.add_assoc, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.le_add_right D m) _
    simp only [Nat.pow_succ]
    calc
      D ^ m * D * (D + (m + 1)) = D ^ m * (D * (D + (m + 1))) := by rw [Nat.mul_assoc]
      _ ≤ D ^ m * ((D + 1) * (D + m)) := Nat.mul_le_mul_left _ step
      _ = (D ^ m * (D + m)) * (D + 1) := by ac_rfl
      _ ≤ ((D + 1) ^ m * D) * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = (D + 1) ^ m * (D + 1) * D := by ac_rfl

theorem two_le_nearOne_pow_self (D : Nat) (positive : 0 < D) :
    LE (ofNat 2 (by decide)) ((nearOne D positive).pow D) := by
  change 2 * D ^ D ≤ (D + 1) ^ D * 1
  simp only [Nat.mul_one]
  apply (Nat.mul_le_mul_right_iff positive).mp
  have lower := nearOne_lower_nat D D
  rw [← Nat.two_mul D] at lower
  simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using lower

/-- A geometric majorant proved by induction. Multiplying out each
step leaves the elementary inequality `D-(m+1) ≤ D`. -/
private theorem nearOne_upper_nat (D m : Nat) (within : m ≤ D) :
    (D + 1) ^ m * (D - m) ≤ D ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prior : m ≤ D := Nat.le_trans (Nat.le_succ m) within
    have remaining : D - m = (D - (m + 1)) + 1 := by omega
    have step : (D + 1) * (D - (m + 1)) ≤ D * (D - m) := by
      rw [remaining, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_left (Nat.sub_le _ _) _
    calc
      (D + 1) ^ (m + 1) * (D - (m + 1)) =
          (D + 1) ^ m * ((D + 1) * (D - (m + 1))) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ (D + 1) ^ m * (D * (D - m)) := Nat.mul_le_mul_left _ step
      _ = ((D + 1) ^ m * (D - m)) * D := by ac_rfl
      _ ≤ D ^ (m + 1) * D := Nat.mul_le_mul_right _ (ih prior)
      _ = D ^ (m + 1 + 1) := (Nat.pow_succ _ _).symm

/-- When `D = h*m`, adjacent regular bin boundaries differ by
a factor of at most `h/(h-1)`. The estimate is independent of `m`. -/
theorem nearOne_pow_step (h m : Nat) (resolution : 1 < h) (positive : 0 < m) :
    LE ((nearOne (h * m) (Nat.mul_pos (by omega) positive)).pow m)
      ⟨h, h - 1, by omega, by omega⟩ := by
  change (h * m + 1) ^ m * (h - 1) ≤ h * (h * m) ^ m
  have within : m ≤ h * m := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right m (Nat.le_of_lt resolution)
  have bound := nearOne_upper_nat (h * m) m within
  have remaining : (h - 1) * m = h * m - m := by rw [Nat.sub_mul, Nat.one_mul]
  rw [← remaining, Nat.pow_succ] at bound
  apply (Nat.mul_le_mul_right_iff positive).mp
  calc
    ((h * m + 1) ^ m * (h - 1)) * m = (h * m + 1) ^ m * ((h - 1) * m) := by ac_rfl
    _ ≤ (h * m) ^ m * (h * m) := bound
    _ = (h * (h * m) ^ m) * m := by ac_rfl

end Thesis.Probability.PositiveRatio
