import Thesis.Probability.SparsePolynomialCircuit
import Thesis.Causality.PolynomialToQualitativeTies
import Thesis.Causality.QualitativeTieEncoding

namespace Thesis.Causality.QualitativeTies.SparsePolynomialToTies
open Probability FiniteBinaryEncoding

/-!
# Sparse arithmetic reduces to the existing causal ties

The circuit uses ordinary signed rational registers. The proved clearing
translation supplies a shared positive denominator and turns the register
equalities into bounded arithmetic. Its small selector edges can remain
disconnected because ties equate the reference probability of a register
wherever that same value is used. The two compilers never search for a
Pell witness, a rational root, or an urn. Those witnesses enter only the
semantic proof. The emitted graph and judgment list are both explicit.
-/

private def build (problem : SparseZeroProblem) : Instance :=
  BoundedArithmeticTies.compile (BoundedMonomialEquations.compile
    (RationalEquationClearing.compile (SparsePolynomialCircuit.compile problem)))

def compile (problem : SparseZeroProblem) : ExplicitInstance := (build problem).explicit

theorem compile_correct (problem : SparseZeroProblem) :
    (compile problem).toInstance.Realizable ↔ problem.Solvable := by
  rw [compile, Instance.explicit_roundtrip]
  exact (BoundedArithmeticTies.compile_correct _).trans
    ((BoundedMonomialEquations.compile_correct _).trans
      ((RationalEquationClearing.compile_correct _).trans (SparsePolynomialCircuit.compile_correct _)))

theorem compile_dimensions (problem : SparseZeroProblem) :
    (compile problem).count ≤ 400 * (problem.encode.length + 2) ∧
    (compile problem).ties.length ≤ 400 * (problem.encode.length + 2) := by
  let system := SparsePolynomialCircuit.compile problem
  let monomial := RationalEquationClearing.compile system
  let program := BoundedMonomialEquations.compile monomial
  obtain ⟨registers, equations⟩ := SparsePolynomialCircuit.compile_dimensions problem
  change system.count ≤ _ at registers
  change system.equations.length ≤ _ at equations
  obtain ⟨values, anchors, constraints⟩ := RationalEquationClearing.compile_dimensions system
  change monomial.count = _ at values
  change monomial.requirements.length = _ at anchors
  change monomial.equations.length = _ at constraints
  have vertices := BoundedMonomialEquations.compile_graph_count monomial
  have programLength := BoundedMonomialEquations.compile_length monomial
  have ties := (BoundedArithmeticTies.compile_dimensions program).2
  change (build problem).count = _ at vertices
  change program.length = _ at programLength
  change (build problem).ties.length ≤ _ at ties
  change (build problem).count ≤ _ ∧ (build problem).ties.length ≤ _
  constructor <;> omega

theorem outputBits_polynomial (problem : SparseZeroProblem) :
    (compile problem).encode.length ≤ 1000000 * (problem.encode.length + 2) ^ 2 := by
  rw [ExplicitInstance.encode_length]
  let output := compile problem
  let b := problem.encode.length + 2
  obtain ⟨nodes, ties⟩ := compile_dimensions problem
  change output.count ≤ 400 * b at nodes
  change output.ties.length ≤ 400 * b at ties
  have name : nameWidth output.count ≤ 401 * b := by
    have logs := Nat.log2_le_self output.count
    unfold nameWidth
    have positive : 1 ≤ b := by dsimp [b]; omega
    omega
  have fields : nameWidth output.count + 2 ≤ 1210 * b ∧ 3 * nameWidth output.count + 5 ≤ 1210 * b := by
    have minB : 2 ≤ b := Nat.le_add_left _ _
    constructor <;> omega
  have bSq : b ≤ b ^ 2 := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 2 by decide))
  have header : 3 + output.count ≤ 402 * b ^ 2 := by
    have minB : 2 ≤ b := Nat.le_add_left _ _
    exact Nat.le_trans (by omega : 3 + output.count ≤ 402 * b) (Nat.mul_le_mul_left _ bSq)
  have pair : (400 * b) * (1210 * b) = (400 * 1210) * b ^ 2 := by rw [Nat.pow_two]; ac_rfl
  change output.bitLength ≤ 1000000 * b ^ 2
  unfold ExplicitInstance.bitLength
  calc
    _ ≤ 402 * b ^ 2 + (400 * b) * (1210 * b) + (400 * b) * (1210 * b) :=
      Nat.add_le_add (Nat.add_le_add header (Nat.mul_le_mul nodes fields.1)) (Nat.mul_le_mul ties fields.2)
    _ ≤ _ := by rw [pair, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)

/-- Use a single tape-record budget for all stages. Each circuit append
copies at most the number of gates already emitted, and each `combine`
adds a gate. Renaming at final emission may follow at most one link per
gate. The later bounded programs use a fixed number of slots per equation.
Their list indexing can take a linear scan per emitted block. Thus a
quadratic record-work bound covers the copies, lookups and all bit-input
scans. Every evaluated integer apart from those loop counts is an index,
flag or small constant. A quadratic binary-word charge also covers the
small arithmetic on those indices and the final bit serialization. -/
def bitBudget (problem : SparseZeroProblem) : Nat :=
  let output := compile problem
  let span := problem.encode.length + output.count + output.ties.length + 2
  (SparsePolynomialCircuit.assemblyVisits problem + 128 * span ^ 2 + output.encode.length) * (span + 1) ^ 2

theorem bitBudget_polynomial (problem : SparseZeroProblem) :
    bitBudget problem ≤ ((25 + 128 * 802 ^ 2 + 1000000) * 803 ^ 2) * (problem.encode.length + 2) ^ 4 := by
  let b := problem.encode.length + 2
  let span := problem.encode.length + (compile problem).count + (compile problem).ties.length + 2
  obtain ⟨hn, ht⟩ := compile_dimensions problem
  have hspan : span ≤ 802 * b := by dsimp [span, b]; omega
  have hwidth : span + 1 ≤ 803 * b := by have h : 2 ≤ b := Nat.le_add_left _ _; omega
  have powMono {a c : Nat} (h : a ≤ c) : a ^ 2 ≤ c ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul h h
  have bits := outputBits_polynomial problem
  have assembly := SparsePolynomialCircuit.assemblyVisits_bound problem
  change (SparsePolynomialCircuit.assemblyVisits problem + 128 * span ^ 2 + (compile problem).encode.length) *
    (span + 1) ^ 2 ≤ _
  calc
    _ ≤ (25 * b ^ 2 + 128 * (802 * b) ^ 2 + 1000000 * b ^ 2) * (803 * b) ^ 2 := by
      exact Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add assembly (Nat.mul_le_mul_left _ (powMono hspan))) bits)
        (powMono hwidth)
    _ = _ := by
      change (25 * b ^ 2 + 128 * (802 * b) ^ 2 + 1000000 * b ^ 2) * (803 * b) ^ 2 =
        ((25 + 128 * 802 ^ 2 + 1000000) * 803 ^ 2) * b ^ 4
      have scaling : 128 * (802 * b) ^ 2 = (128 * 802 ^ 2) * b ^ 2 := by rw [Nat.mul_pow, Nat.mul_assoc]
      rw [scaling, ← Nat.add_mul, ← Nat.add_mul, Nat.mul_pow]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl

end Thesis.Causality.QualitativeTies.SparsePolynomialToTies
