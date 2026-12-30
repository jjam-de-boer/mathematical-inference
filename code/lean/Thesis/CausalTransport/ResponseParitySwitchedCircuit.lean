import Thesis.CausalTransport.ResponseParityPolynomialCompatibility

namespace Thesis.Causality.ResponseParityMeasurement.SwitchedCircuit

open Probability QualitativeTies FiniteProbRecord

/-!
# Give the native arithmetic circuit a guaranteed fitted branch

The additional register is idempotent and hence is zero or one over
the rationals. A zero switch forces every original register to zero.
Addition, multiplication, equality and zero are homogeneous at that
assignment. The two nonzero constant instructions instead use the
switch itself and half the switch. When the switch is one, the
instructions reduce to the original circuit.

This keeps the observed law compatible even when the source
polynomial has no rational zero. The native response contrast on
the switch arm then tests whether the active branch is possible.
-/

variable {n : Nat}

def original (i : Fin n) : Fin (n + 2) := i.castAdd 2
def switch (n : Nat) : Fin (n + 2) := (0 : Fin 2).natAdd n

/-- The switch register in the compiled version of a supplied program. -/
def switchIndex (_commands : List (BoundedConstraint n)) : Fin (n + 2) := switch n
private def halfRegister (n : Nat) : Fin (n + 2) := (1 : Fin 2).natAdd n

private def gate : BoundedConstraint n → BoundedConstraint (n + 2)
  | .equal a b => .equal (original a) (original b)
  | .zero a => .zero (original a)
  | .one a => .equal (original a) (switch n)
  | .half a => .multiply (switch n) (halfRegister n) (original a)
  | .multiply a b r => .multiply (original a) (original b) (original r)
  | .add a b r => .add (original a) (original b) (original r)

private def latch (i : Fin n) : BoundedConstraint (n + 2) :=
  .multiply (switch n) (original i) (original i)

def compile (commands : List (BoundedConstraint n)) : List (BoundedConstraint (n + 2)) :=
  .multiply (switch n) (switch n) (switch n) :: .half (halfRegister n) ::
    ((List.ofFn latch) ++ commands.map gate)

def zero : BoundedRate := ⟨QProb.zero, by decide⟩
def one : BoundedRate := ⟨QProb.one, by decide⟩
private def half : BoundedRate := ⟨⟨1, 2, by decide⟩, by decide⟩

private theorem zero_mul (rate : QProb) : (QProb.zero.mul rate).Equiv QProb.zero := by
  simp only [QProb.Equiv, QProb.zero, QProb.mul, Nat.zero_mul]

private theorem switch_idempotent {value : QProb} (idem : (value.mul value).Equiv value) :
    value.Equiv QProb.zero ∨ value.Equiv QProb.one := by
  cases Nat.eq_zero_or_pos value.num with
  | inl empty =>
    exact Or.inl (by simp only [QProb.Equiv, QProb.zero, empty, Nat.zero_mul])
  | inr positive =>
    exact Or.inr (FixedMeasurementArithmetic.mul_cancel_positive positive
      (QProb.equiv_trans idem (QProb.equiv_symm (QProb.mul_one value))))

theorem switch_cases
    (commands : List (BoundedConstraint n)) (values : Fin (n + 2) → BoundedRate)
    (okay : BoundedCircuit.Solution (compile commands) values) :
    (values (switch n)).val.Equiv QProb.zero ∨ (values (switch n)).val.Equiv QProb.one :=
  switch_idempotent (okay _ List.mem_cons_self)

theorem disabled_zero (commands : List (BoundedConstraint n)) (values : Fin (n + 2) → BoundedRate)
    (okay : BoundedCircuit.Solution (compile commands) values)
    (off : (values (switch n)).val.Equiv QProb.zero) (i : Fin n) :
    (values (original i)).val.Equiv QProb.zero := by
  have product : ((values (switch n)).val.mul (values (original i)).val).Equiv (values (original i)).val :=
    okay (latch i) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))))
  exact QProb.equiv_trans (QProb.equiv_symm product)
    (QProb.equiv_trans (QProb.mul_congr off (QProb.equiv_refl _)) (zero_mul _))

theorem enabled_solution (commands : List (BoundedConstraint n)) (values : Fin (n + 2) → BoundedRate)
    (okay : BoundedCircuit.Solution (compile commands) values)
    (on : (values (switch n)).val.Equiv QProb.one) :
    BoundedCircuit.Solution commands (values ∘ original) := by
  intro req member
  have active := okay (gate req) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (List.mem_map.mpr ⟨req, member, rfl⟩))))
  cases req with
  | one i => exact QProb.equiv_trans active on
  | half i =>
    have pinned : (values (halfRegister n)).val.Equiv half.val :=
      okay _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact QProb.equiv_trans (QProb.equiv_symm active)
      (QProb.equiv_trans (QProb.mul_congr on pinned) (QProb.one_mul _))
  | _ => exact active

/-- Fill the introduced registers with the chosen binary switch and
the calibrated half. The disabled branch carries all-zero inputs. -/
def extend (enabled : Bool) (values : Fin n → BoundedRate) (i : Fin (n + 2)) : BoundedRate :=
  Fin.addCases (fun i => if enabled then values i else zero)
    (fun j : Fin 2 => if j.val = 0 then (if enabled then one else zero) else half) i

/-- The controlled input register is zero off and keeps its value on. -/
theorem extend_original (enabled : Bool) (values : Fin n → BoundedRate) (i : Fin n) :
    extend enabled values (original i) = (if enabled then values i else zero) := by
  simp only [extend, original, Fin.addCases_left]

theorem extend_switch (enabled : Bool) (values : Fin n → BoundedRate) :
    extend enabled values (switch n) = (if enabled then one else zero) := by
  rw [extend, switch, Fin.addCases_right]
  rfl

private theorem extend_half (enabled : Bool) (values : Fin n → BoundedRate) :
    extend enabled values (halfRegister n) = half := by
  rw [extend, halfRegister, Fin.addCases_right]
  rfl

theorem extend_solution (commands : List (BoundedConstraint n)) (enabled : Bool)
    (values : Fin n → BoundedRate) (source : enabled = true → BoundedCircuit.Solution commands values) :
    BoundedCircuit.Solution (compile commands) (extend enabled values) := by
  intro req member
  rcases List.mem_cons.mp member with rfl | rest
  · simp only [BoundedConstraint.holds, extend_switch]
    cases enabled <;> decide
  rcases List.mem_cons.mp rest with rfl | remaining
  · simp only [BoundedConstraint.holds, extend_half]
    exact QProb.equiv_refl _
  rcases List.mem_append.mp remaining with fixed | guarded
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp fixed
    simp only [latch, BoundedConstraint.holds, extend_original, extend_switch]
    cases enabled
    · exact zero_mul _
    · exact QProb.one_mul _
  · obtain ⟨originalReq, inside, rfl⟩ := List.mem_map.mp guarded
    cases enabled with
    | false =>
      cases originalReq <;>
        simp only [gate, BoundedConstraint.holds, extend_original, extend_switch, extend_half, Bool.false_eq_true, if_false] <;> decide
    | true =>
      have valid := source rfl originalReq inside
      cases originalReq with
      | one i =>
        simpa only [gate, BoundedConstraint.holds, extend_original, extend_switch, if_true] using valid
      | half i =>
        simp only [gate, BoundedConstraint.holds, extend_original, extend_switch, extend_half, if_true]
        exact QProb.equiv_trans (QProb.one_mul _) (QProb.equiv_symm valid)
      | _ => simpa only [gate, BoundedConstraint.holds, extend_original, if_true] using valid

end Thesis.Causality.ResponseParityMeasurement.SwitchedCircuit
