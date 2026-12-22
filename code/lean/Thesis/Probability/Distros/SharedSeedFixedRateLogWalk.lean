import Thesis.Probability.BinaryWordExecution

/-!
# Counted comparison against successive rational powers

For the forward logarithm enclosure we compare a positive rational against
successive powers of a rational step above one. The two sides of the
cross-product are carried as binary words. Each round extends them by
multiplication with the respective step fields. The comparison never
requires division, testing the sign of a real, or evaluating an opaque
natural-number power.

The number of rounds is bounded by the supplied fuel. Intermediate widths
grow by at most the sum of the two per-multiplication width bounds at each
round. The model also charges an allowance for storing the natural loop
count on return.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord

/-- Count consecutive successful comparisons after the current pair.
The denominator multiplier belongs on the left cross-product. -/
def logWalk (base next : Bits) : Nat → Bits → Bits → Counted Nat
  | 0, _, _ => ⟨0,1⟩
  | fuel+1, left, right =>
    let l := multiply base left
    let r := multiply next right
    let cmp := order r.value l.value
    let charged := l.visits+r.visits+cmp.visits+4
    if cmp.value == .gt then ⟨0,charged⟩
    else
      let tail := logWalk base next fuel l.value r.value
      ⟨tail.value+1,charged+tail.visits+tail.value+2⟩

/-- The scan cannot advance beyond its explicit loop budget. -/
theorem logWalk_bounded (base next : Bits) (fuel : Nat) (left right : Bits) :
    (logWalk base next fuel left right).value ≤ fuel := by
  induction fuel generalizing left right with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [logWalk]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

set_option maxHeartbeats 600000 in
/-- A successful starting comparison and a strict stopping sentinel
certify a bracket at neighboring powers. All comparisons use the exact
binary words that the cost theorem accounts for. -/
theorem logWalk_bracket (base next : Bits) (fuel : Nat) (left right : Bits)
    (start : BinaryNatural.decode right ≤ BinaryNatural.decode left)
    (stop : BinaryNatural.decode left * BinaryNatural.decode base ^ (fuel+1) <
      BinaryNatural.decode right * BinaryNatural.decode next ^ (fuel+1)) :
    let j := (logWalk base next fuel left right).value
    BinaryNatural.decode right * BinaryNatural.decode next ^ j ≤
      BinaryNatural.decode left * BinaryNatural.decode base ^ j ∧
    BinaryNatural.decode left * BinaryNatural.decode base ^ (j+1) <
      BinaryNatural.decode right * BinaryNatural.decode next ^ (j+1) := by
  induction fuel generalizing left right with
  | zero =>
    simp only [logWalk,Nat.pow_zero,Nat.mul_one]
    exact ⟨start,stop⟩
  | succ fuel ih =>
    let L := (multiply base left).value
    let R := (multiply next right).value
    have leftStep (j : Nat) : BinaryNatural.decode L * BinaryNatural.decode base ^ j =
        BinaryNatural.decode left * BinaryNatural.decode base ^ (j+1) := by
      rw [multiply_value,Nat.pow_succ]
      ac_rfl
    have rightStep (j : Nat) : BinaryNatural.decode R * BinaryNatural.decode next ^ j =
        BinaryNatural.decode right * BinaryNatural.decode next ^ (j+1) := by
      rw [multiply_value,Nat.pow_succ]
      ac_rfl
    simp only [logWalk]
    change (let j := (if (order R L).value == .gt then
      (⟨0,(multiply base left).visits+(multiply next right).visits+(order R L).visits+4⟩ : Counted Nat)
      else
        let tail := logWalk base next fuel L R
        ⟨tail.value+1,(multiply base left).visits+(multiply next right).visits+(order R L).visits+4+
          tail.visits+tail.value+2⟩).value; _)
    split
    · rename_i exceeds
      have gt : BinaryNatural.decode L < BinaryNatural.decode R := by
        have h : (order R L).value = .gt := eq_of_beq exceeds
        rw [order_value] at h
        exact Nat.compare_eq_gt.mp h
      simp only [Nat.pow_zero,Nat.mul_one]
      refine ⟨start,?_⟩
      rw [← leftStep 0,← rightStep 0]
      simpa only [Nat.pow_zero,Nat.mul_one] using gt
    · rename_i continues
      have start' : BinaryNatural.decode R ≤ BinaryNatural.decode L := by
        apply Nat.le_of_not_gt
        intro bad
        apply continues
        rw [order_value,Nat.compare_eq_gt.mpr bad]
        rfl
      have stop' : BinaryNatural.decode L * BinaryNatural.decode base ^ (fuel+1) <
          BinaryNatural.decode R * BinaryNatural.decode next ^ (fuel+1) := by
        rw [leftStep,rightStep]
        exact stop
      obtain ⟨found,after⟩ := ih L R start' stop'
      rw [leftStep,rightStep] at found
      rw [leftStep,rightStep] at after
      exact ⟨found,after⟩

/-- The charged widths account for both shifted multiplication operands.
Multiplication processes the fixed step multiplier on the left, hence
each round adds only two of its widths to the carried word. -/
theorem logWalk_visits (base next : Bits) (fuel width : Nat) (left right : Bits)
    (baseFits : base.length ≤ width) (nextFits : next.length ≤ width)
    (fits : left.length+right.length+2*(base.length+next.length)*fuel ≤ width) :
    (logWalk base next fuel left right).visits ≤ 1+fuel*(3*tariff width+8+width+fuel) := by
  induction fuel generalizing left right with
  | zero => simp [logWalk]
  | succ fuel ih =>
    let L := (multiply base left).value
    let R := (multiply next right).value
    have lengths : L.length+R.length+2*(base.length+next.length)*fuel ≤ width := by
      have l := multiply_length base left
      have r := multiply_length next right
      rw [Nat.mul_succ] at fits
      change L.length ≤ 2*base.length+left.length at l
      change R.length ≤ 2*next.length+right.length at r
      omega
    have lCost := (tariff_covers base left width baseFits (by omega)).2.2.1
    have rCost := (tariff_covers next right width nextFits (by omega)).2.2.1
    have cCost := (tariff_covers R L width (by omega) (by omega)).2.2.2.1
    have tCost := ih L R lengths
    have grows : 3*tariff width+8+width+fuel ≤ 3*tariff width+8+width+(fuel+1) := by omega
    have extra := Nat.mul_le_mul_left fuel grows
    have tLength := logWalk_bounded base next fuel L R
    simp only [logWalk]
    split
    · change _+_+(order R L).visits+4 ≤ _
      rw [Nat.succ_mul]
      omega
    · change _+_+(order R L).visits+4+(logWalk base next fuel L R).visits+
        (logWalk base next fuel L R).value+2 ≤ _
      rw [Nat.succ_mul]
      omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
