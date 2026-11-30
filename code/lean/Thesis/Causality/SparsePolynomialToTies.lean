import Thesis.Probability.SparsePolynomialCircuit
import Thesis.Causality.PolynomialToQualitativeTies
import Thesis.Causality.QualitativeTieEncoding

namespace Thesis.Causality.QualitativeTies.SparsePolynomialToTies
open Probability FiniteBinaryEncoding BitStream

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

/-- Run the circuit, clearing, instruction, and graph stages in order.
Each stage contributes its actual traversal and allocation count. Parent
entries use the constructed matching's parity-and-offset rule and do
not scan the graph. -/
def compileCounted (problem : SparseZeroProblem) : Counted ExplicitInstance :=
  let circuit := SparsePolynomialCircuit.compileCounted problem
  let cleared := RationalEquationClearing.compileCounted circuit.value
  let program := BoundedMonomialEquations.compileCounted cleared.value
  let matching := BoundedArithmeticTies.compileCounted program.value
  let explicit := matching.value.explicitCounted
    (fun i => ⟨matching.value.graph.parent i, 16⟩) (fun _ => rfl)
  ⟨explicit.value, circuit.visits + cleared.visits + program.visits + matching.visits + explicit.visits + 6⟩

theorem compileCounted_value (problem : SparseZeroProblem) :
    (compileCounted problem).value = compile problem := by
  simp only [compileCounted, compile, build, Instance.explicitCounted_value,
    BoundedMonomialEquations.compileCounted_value, BoundedArithmeticTies.compileCounted_value]
  rw [RationalEquationClearing.compileCounted_value, SparsePolynomialCircuit.compileCounted_value]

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

set_option maxHeartbeats 500000 in
theorem compileCounted_visits (problem : SparseZeroProblem) :
    (compileCounted problem).visits ≤ 30000 * (problem.encode.length + 2) ^ 2 := by
  let b := problem.encode.length + 2
  let system := SparsePolynomialCircuit.compile problem
  let monomial := RationalEquationClearing.compile system
  let program := BoundedMonomialEquations.compile monomial
  have positive : 2 ≤ b := by dsimp [b]; omega
  have encLe : problem.encode.length ≤ b := by dsimp [b]; omega
  have bSquare : b ≤ b ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have equations := (SparsePolynomialCircuit.compile_dimensions problem).2
  change system.equations.length ≤ _ at equations
  obtain ⟨_, anchors, constraints⟩ := RationalEquationClearing.compile_dimensions system
  change monomial.requirements.length = 2 at anchors
  change monomial.equations.length = system.equations.length + 1 at constraints
  have equationCap : monomial.equations.length ≤ 3 * b := by omega
  have programCount := BoundedMonomialEquations.compile_length monomial
  change program.length = _ at programCount
  have instCap : program.length ≤ 40 * b := by omega
  have nodes := (compile_dimensions problem).1
  change (build problem).count ≤ _ at nodes
  have registers := SparsePolynomialCircuit.compileCounted_visits problem
  let circuitRun := SparsePolynomialCircuit.compileCounted problem
  let clearedRun := RationalEquationClearing.compileCounted circuitRun.value
  let programRun := BoundedMonomialEquations.compileCounted clearedRun.value
  let matchingRun := BoundedArithmeticTies.compileCounted programRun.value
  have circuitValue : circuitRun.value = system := SparsePolynomialCircuit.compileCounted_value problem
  have clearedValue : clearedRun.value = monomial := by
    dsimp only [clearedRun, monomial]
    rw [RationalEquationClearing.compileCounted_value, circuitValue]
  have programSize : programRun.value.length = program.length := by
    simp only [programRun, BoundedMonomialEquations.compileCounted_value,
      BoundedMonomialEquations.compile_length, program]
    exact congrArg (fun data : MonomialSystem => 2 + data.requirements.length + 17 * data.equations.length) clearedValue
  have matchingSize : matchingRun.value.count = (build problem).count := by
    calc
      _ = (BoundedArithmeticTies.compile (BoundedMonomialEquations.compile clearedRun.value)).count := by
        simp only [matchingRun, BoundedArithmeticTies.compileCounted_value, programRun,
          BoundedMonomialEquations.compileCounted_value]
      _ = _ := by rw [clearedValue]; rfl
  have clearing := RationalEquationClearing.compileCounted_visits circuitRun.value
  change clearedRun.visits ≤ _ at clearing
  rw [circuitValue] at clearing
  have translated := BoundedMonomialEquations.compileCounted_visits clearedRun.value
  change programRun.visits ≤ _ at translated
  have exactTranslationBound := congrArg (fun data : MonomialSystem =>
    data.equations.length * (data.equations.length + 2042) + 14 * data.requirements.length + 29) clearedValue
  have translated' := Nat.le_trans translated (Nat.le_of_eq exactTranslationBound)
  change programRun.visits ≤ monomial.equations.length * (monomial.equations.length + 2042) +
    14 * monomial.requirements.length + 29 at translated'
  have built := BoundedArithmeticTies.compileCounted_visits programRun.value
  change matchingRun.visits ≤ _ at built
  rw [programSize] at built
  let explicitRun := matchingRun.value.explicitCounted
    (fun i => ⟨matchingRun.value.graph.parent i, 16⟩) (fun _ => rfl)
  have explicit := matchingRun.value.explicitCounted_visits
    (fun i => ⟨matchingRun.value.graph.parent i, 16⟩) (fun _ => rfl) 16 (fun _ => Nat.le_refl _)
  change explicitRun.visits ≤ _ at explicit
  rw [matchingSize] at explicit
  have programSquare : monomial.equations.length * (monomial.equations.length + 2042) ≤ 6135 * b ^ 2 := by
    calc
      _ ≤ (3 * b) * (2045 * b) := Nat.mul_le_mul equationCap (by omega)
      _ = _ := by rw [Nat.pow_two]; change (3 * b) * (2045 * b) = (3 * 2045) * (b * b); ac_rfl
  have graphSquare : program.length * (program.length + 172) ≤ 8480 * b ^ 2 := by
    calc
      _ ≤ (40 * b) * (212 * b) := Nat.mul_le_mul instCap (by omega)
      _ = _ := by rw [Nat.pow_two]; change (40 * b) * (212 * b) = (40 * 212) * (b * b); ac_rfl
  change circuitRun.visits + clearedRun.visits + programRun.visits + matchingRun.visits + explicitRun.visits + 6 ≤
    30000 * b ^ 2
  change circuitRun.visits ≤ 100 * b ^ 2 at registers
  change (build problem).count ≤ 400 * b at nodes
  change system.equations.length ≤ 2 * problem.encode.length at equations
  omega

/-- These are the sizes carried between gates, clearing, instruction
emission and the explicit graph. Register and slot references at every
stage use the corresponding finite index type. -/
def constructionSizes (problem : SparseZeroProblem) : List Nat :=
  let system := SparsePolynomialCircuit.compile problem
  let mono := RationalEquationClearing.compile system
  let program := BoundedMonomialEquations.compile mono
  [problem.count, system.count, system.equations.length, mono.count,
    mono.requirements.length, mono.equations.length, program.length, (compile problem).count]

theorem constructionSizes_le (problem : SparseZeroProblem) (size : Nat) (uses : size ∈ constructionSizes problem) :
    size ≤ (compile problem).count := by
  let system := SparsePolynomialCircuit.compile problem
  let mono := RationalEquationClearing.compile system
  let program := BoundedMonomialEquations.compile mono
  obtain ⟨vars, requirements, equations⟩ := RationalEquationClearing.compile_dimensions system
  change mono.count = 4 + 2 * system.count at vars
  change mono.requirements.length = 2 at requirements
  change mono.equations.length = system.equations.length + 1 at equations
  have steps := BoundedMonomialEquations.compile_length mono
  change program.length = 2 + mono.requirements.length + 17 * mono.equations.length at steps
  have graph := BoundedMonomialEquations.compile_graph_count mono
  change (compile problem).count = _ at graph
  have source := SparsePolynomialCircuit.compile_scope problem
  change problem.count ≤ system.count at source
  change size ∈ [problem.count, system.count, system.equations.length, mono.count,
    mono.requirements.length, mono.equations.length, program.length, (compile problem).count] at uses
  simp only [List.mem_cons, List.not_mem_nil, or_false] at uses
  rcases uses with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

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
