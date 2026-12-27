import Thesis.Probability.BinaryWordExecution
import Thesis.Probability.FrontierWordArithmetic

/-!
# Binary range reduction for logarithms

A nonnegative logarithm argument is first reduced to ([1,2)).
The denominator grows by a single low binary zero at each step.
The loop fuel is the numerator's bit length. In particular a large
binary argument costs a number of steps proportional to its width,
even when the numerator is presented with extra high zero digits.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open BitStream BitStream.BinaryWord

private abbrev decode := BinaryNatural.decode

private theorem decode_double (b : Bits) : decode (false :: b) = 2 * decode b := by
  simp [decode, BinaryNatural.decode]

/-- Exponent extracted from a ratio and the shifted denominator. -/
structure LogRange where
  exponent : Nat
  denominator : Bits

private def rangeLoop (a : Bits) : Nat → Bits → Counted LogRange
  | 0, b => ⟨⟨0,b⟩,1⟩
  | fuel+1, b =>
    let doubled := false :: b
    let cmp := order doubled a
    if cmp.value == .gt then ⟨⟨0,b⟩,cmp.visits+4⟩
    else
      let tail := rangeLoop a fuel doubled
      ⟨⟨tail.value.exponent+1,tail.value.denominator⟩,cmp.visits+tail.visits+tail.value.exponent+7⟩

private theorem rangeLoop_width (a b : Bits) (fuel : Nat) :
    let out := (rangeLoop a fuel b).value
    out.exponent ≤ fuel ∧ out.denominator.length = b.length + out.exponent := by
  induction fuel generalizing b with
  | zero => exact ⟨Nat.le_refl _, rfl⟩
  | succ f ih =>
    simp only [rangeLoop]
    split
    · exact ⟨Nat.zero_le _,rfl⟩
    · obtain ⟨cap,width⟩ := ih (false::b)
      exact ⟨Nat.succ_le_succ cap,by simp only [width,List.length_cons]; omega⟩

private theorem rangeLoop_value (a b : Bits) (fuel : Nat)
    (start : decode b ≤ decode a) (stop : decode a < 2^(fuel+1)*decode b) :
    let out := (rangeLoop a fuel b).value
    decode out.denominator = 2^out.exponent * decode b ∧
      decode out.denominator ≤ decode a ∧ decode a < 2 * decode out.denominator := by
  induction fuel generalizing b with
  | zero =>
    simp only [rangeLoop,Nat.pow_zero,Nat.one_mul]
    exact ⟨True.intro,start,stop⟩
  | succ fuel ih =>
    simp only [rangeLoop]
    split
    · rename_i test
      have positive : (order (false::b) a).value = .gt := eq_of_beq test
      rw [order_value] at positive
      have bound := Nat.compare_eq_gt.mp positive
      change decode a < decode (false :: b) at bound
      rw [decode_double] at bound
      exact ⟨by rw [Nat.pow_zero,Nat.one_mul],start,bound⟩
    · rename_i test
      have start' : decode (false::b) ≤ decode a := by
        apply Nat.le_of_not_gt
        intro tooSmall
        apply test
        rw [order_value,Nat.compare_eq_gt.mpr tooSmall]
        rfl
      have stop' : decode a < 2^(fuel+1)*decode (false::b) := by
        rw [decode_double]
        rw [← Nat.mul_assoc,← Nat.pow_succ]
        exact stop
      obtain ⟨aligned,lower,upper⟩ := ih (false::b) start' stop'
      refine ⟨?_,lower,upper⟩
      change decode (rangeLoop a fuel (false::b)).value.denominator =
        2^((rangeLoop a fuel (false::b)).value.exponent+1)*decode b
      rw [aligned,Nat.pow_succ,Nat.mul_assoc,decode_double]

private theorem rangeLoop_visits (a b : Bits) (fuel budget : Nat)
    (fits : b.length+fuel ≤ budget) :
    (rangeLoop a fuel b).visits ≤ 1+fuel*(5*(a.length+budget+1)+fuel+9) := by
  induction fuel generalizing b with
  | zero => simp [rangeLoop]
  | succ fuel ih =>
    have width : (false::b).length+fuel ≤ budget := by simp only [List.length_cons]; omega
    have old := ih (false::b) width
    have rounded := order_visits (false::b) a
    have count := (rangeLoop_width a (false::b) fuel).1
    have step := Nat.mul_le_mul_left fuel (show 5*(a.length+budget+1)+fuel+9 ≤
      5*(a.length+budget+1)+(fuel+1)+9 by omega)
    simp only [rangeLoop]
    split
    · change (order (false::b) a).visits+4 ≤ _
      rw [Nat.succ_mul]
      simp only [List.length_cons] at rounded
      omega
    · change (order (false::b) a).visits+(rangeLoop a fuel (false::b)).visits+
        (rangeLoop a fuel (false::b)).value.exponent+7 ≤ _
      rw [Nat.succ_mul]
      simp only [List.length_cons] at rounded
      omega

/-- Normalize a ratio already known to be at least one. Callers with an
argument below one exchange the fields and negate the resulting log. -/
def logRange (a b : Bits) : Counted LogRange :=
  let fuel := Counted.length a
  let result := rangeLoop a fuel.value b
  ⟨result.value,result.visits+fuel.visits+2⟩

theorem logRange_value (a b : Bits) (bp : 0 < decode b) (ordered : decode b ≤ decode a) :
    let out := (logRange a b).value
    decode out.denominator = 2^out.exponent * decode b ∧
      decode out.denominator ≤ decode a ∧ decode a < 2 * decode out.denominator := by
  have cap := decode_lt_pow_length a
  have twice : 2^a.length ≤ 2^(a.length+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have inflate := Nat.le_mul_of_pos_right (2^(a.length+1)) bp
  have sentinel := Nat.lt_of_lt_of_le cap (Nat.le_trans twice inflate)
  simpa only [logRange,Counted.length_value] using rangeLoop_value a b a.length ordered sentinel

theorem logRange_width (a b : Bits) :
    let out := (logRange a b).value
    out.exponent ≤ a.length ∧ out.denominator.length ≤ a.length+b.length := by
  obtain ⟨exponent,width⟩ := rangeLoop_width a b a.length
  simp only [logRange,Counted.length_value]
  exact ⟨exponent,by omega⟩

/-- The scan uses a linear number of comparisons on words whose widths
are bounded by the two original widths and the number of shifts. -/
theorem logRange_visits (a b : Bits) (B : Nat) (fits : a.length+b.length ≤ B) :
    (logRange a b).visits ≤ 4+B+B*(16*B+14) := by
  have pay := rangeLoop_visits a b a.length B (by omega)
  have budget := Nat.mul_le_mul (show a.length ≤ B by omega)
    (show 5*(a.length+B+1)+a.length+9 ≤ 16*B+14 by omega)
  simp only [logRange,Counted.length_value,Counted.length_visits]
  omega

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
