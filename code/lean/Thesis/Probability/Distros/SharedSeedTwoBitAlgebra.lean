import Thesis.Probability.Combinatorics

/-!
# The mass cap in the two-bit frontier

Clear the joint table's denominator. For one seed label, `A,B` count its
contributions to the accepted cells, and `C,D` to the rejected cells. The
rectangle identity `A * B = C * D` is the determinant-zero condition for
the product component, with its seed weight included. All counts can be
zero. This calculation uses no division, so it remains valid at the
boundary and can be applied before taking logarithms.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

/-- The two accepted cells each have count at most half the total accepted
count `e`. With `d` total tickets, the component's probability is at most
`d / (2 * e)` whenever `e` is positive. Other components enter only
through the accepted-count cap and the bound on total rejections. -/
theorem twoBit_seed_cap_counts {e d A B C D : Nat}
    (capA : 2 * A ≤ e) (capB : 2 * B ≤ e)
    (rectangle : A * B = C * D) (rejected : e + (C + D) ≤ d) :
    2 * e * (A + B + C + D) ≤ d * d := by
  let gap := e - 2 * B
  have split : gap + 2 * B = e := Nat.sub_add_cancel capB
  have left : 2 * A * gap + 4 * (A * B) = 2 * A * e := by
    conv => rhs; rw [← split, Nat.mul_add]
    ac_rfl
  have right : e * gap + 2 * (e * B) = e * e := by
    conv => rhs; rhs; rw [← split]
    rw [Nat.mul_add]
    ac_rfl
  -- Multiply the first cap by the nonnegative slack in the second cap.
  -- Expanding gives the sum bound plus the rectangle cross term.
  have product := Nat.mul_le_mul_right gap capA
  have acceptedBound : 2 * e * (A + B) ≤ e * e + 4 * (A * B) := by
    rw [Nat.mul_add]
    have commute : 2 * e * A = 2 * A * e := by ac_rfl
    rw [commute, ← left]
    have scaled : 2 * e * B = 2 * (e * B) := by ac_rfl
    rw [scaled]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right product _) _)
      (Nat.le_of_eq (by rw [← right]; ac_rfl))
  -- The product of the two rejected masses is maximized at equal
  -- rejected masses for their given sum.
  have rejectSquare : 4 * (C * D) ≤ (C + D) * (C + D) := by
    have quad := Nat.add_le_add_right (Combinatorics.two_mul_le_sq_add C D) (2 * C * D)
    refine Nat.le_trans ?_ (Nat.le_trans quad ?_)
    · rw [← Nat.two_mul]
      exact Nat.le_of_eq (by ac_rfl)
    · apply Nat.le_of_eq
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      rw [Nat.two_mul, Nat.add_mul]
      have commute : C * D = D * C := Nat.mul_comm C D
      conv => rhs; rhs; lhs; rw [← commute]
      ac_rfl
  have expand : (e + (C + D)) * (e + (C + D)) =
      e * e + (C + D) * (C + D) + 2 * e * (C + D) := by
    generalize C + D = R
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    rw [Nat.two_mul, Nat.add_mul]
    rw [Nat.mul_comm R e]
    ac_rfl
  calc
    2 * e * (A + B + C + D) = 2 * e * (A + B) + 2 * e * (C + D) := by
      rw [← Nat.mul_add]
      ac_rfl
    _ ≤ e * e + 4 * (A * B) + 2 * e * (C + D) :=
      Nat.add_le_add_right acceptedBound _
    _ ≤ e * e + (C + D) * (C + D) + 2 * e * (C + D) := by
      rw [rectangle]
      exact Nat.add_le_add_right (Nat.add_le_add_left rejectSquare _) _
    _ = (e + (C + D)) * (e + (C + D)) := expand.symm
    _ ≤ d * d := Nat.mul_le_mul rejected rejected

/-- For nonuniform accepted counts bounded by `heaviest`, the total
component count is bounded by the rational expression
`(2*heaviest + rejected)^2/(4*heaviest)` when the heaviest count
is positive. The cross-multiplied statement also permits a zero cap. -/
theorem twoBit_seed_cap_heaviest_counts {heaviest rejected A B C D : Nat}
    (capA : A ≤ heaviest) (capB : B ≤ heaviest)
    (rectangle : A*B = C*D) (rejection : C+D ≤ rejected) :
    4*heaviest*(A+B+C+D) ≤ (2*heaviest+rejected)*(2*heaviest+rejected) := by
  have cap := twoBit_seed_cap_counts (e := 2*heaviest) (d := 2*heaviest+rejected)
    (Nat.mul_le_mul_left 2 capA) (Nat.mul_le_mul_left 2 capB) rectangle (Nat.add_le_add_left rejection _)
  simpa only [← Nat.mul_assoc,show 2*2 = 4 from rfl] using cap

end Thesis.Probability.Distros.SharedSeedAcceptance
