import Thesis.Causality.QualitativeTiesToPolynomial
import Thesis.Causality.QualitativeTieLocalTime

namespace Thesis.Causality.QualitativeTies.TiesToSparse
open Probability FiniteBinaryEncoding

/-!
# Sparse forward reduction

The four-square bounds and literal arithmetic are the same as in the
expression-based reduction. Each residual is squared and expanded on its
own. Concatenation represents their sum, so output terms never arise from
multiplying separate residuals. Retaining repeated terms keeps this
translation independent of a term sorting or collection algorithm.
-/

def compile (problem : Instance) : SparseZeroProblem where
  count := 18 * problem.count
  terms := (TiesToPolynomial.residuals problem).flatMap fun residual => residual.square.sparseTerms

theorem expression_agrees (problem : Instance) (values : Fin (18 * problem.count) → SignedRatio) :
    ((compile problem).expression.polynomial.evaluate values).Equiv
      ((TiesToPolynomial.compile problem).polynomial.evaluate values) := by
  have expanded := IntegerPolynomial.evaluate_sparseResiduals
    ((TiesToPolynomial.residuals problem).map IntegerPolynomial.square) values
  simpa only [compile, SparseZeroProblem.expression, TiesToPolynomial.compile,
    IntegerPolynomial.sumSquares, List.flatMap_map, Function.comp_def] using expanded

/-- The sparse representation preserves both directions of realizability
in the operational urn-game semantics. -/
theorem compile_correct (problem : Instance) : (compile problem).Solvable ↔ problem.Realizable := by
  rw [← TiesToPolynomial.compile_correct problem]
  constructor
  · rintro ⟨values, zero⟩
    exact ⟨values, SignedRatio.equiv_trans (SignedRatio.equiv_symm (expression_agrees problem values)) zero⟩
  · rintro ⟨values, zero⟩
    exact ⟨values, SignedRatio.equiv_trans (expression_agrees problem values) zero⟩

def compileExplicit (problem : ExplicitInstance) : SparseZeroProblem := compile problem.toInstance

theorem compileExplicit_correct (problem : ExplicitInstance) :
    (compileExplicit problem).Solvable ↔ problem.toInstance.Realizable := compile_correct _

private theorem sum_bound (items : List V) (cost : V → Nat) (limit : Nat)
    (bounded : ∀ item ∈ items, cost item ≤ limit) : (items.map cost).sum ≤ items.length * limit := by
  induction items with
  | nil => simp
  | cons item rest ih =>
    have step := bounded item List.mem_cons_self
    have tail := ih (fun item mem => bounded item (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem termCount_bound (problem : Instance) :
    (compile problem).terms.length ≤ (TiesToPolynomial.residuals problem).length * 256 := by
  rw [compile, List.length_flatMap]
  apply sum_bound
  intro expression member
  rw [IntegerPolynomial.sparseTerms_length]
  exact (TiesToPolynomial.residual_square_bounds problem _ member).2.1

private theorem termBits_bound (problem : Instance) (term : SparseMonomial (Fin (18 * problem.count)))
    (member : term ∈ (compile problem).terms) :
    term.bitLength (nameWidth (18 * problem.count)) ≤ 5 + 4 * (nameWidth (18 * problem.count) + 4) := by
  obtain ⟨expression, appears, inside⟩ := List.mem_flatMap.mp member
  obtain ⟨coefficients, _, degree, _⟩ := TiesToPolynomial.residual_square_bounds problem expression appears
  exact Nat.le_trans (IntegerPolynomial.sparseTerms_bits _ coefficients _ inside _)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ degree) _)

private def fragmentWork (problem : Instance) : Nat :=
  ((TiesToPolynomial.residuals problem).map fun p => p.square.expansionSize.operations).sum

private theorem fragmentWork_bound (problem : Instance) :
    fragmentWork problem ≤ (problem.ties.length + 4 * problem.count) * 65536 := by
  rw [← TiesToPolynomial.residuals_length]
  exact sum_bound _ _ _ (fun expression member => (TiesToPolynomial.residual_square_bounds problem expression member).2.2.2)

/-- The accounting follows the actual list expansion. Initial work covers
scanning the explicit graph and tie list, including a conservative linear
scan of parent entries at each lookup. `fragmentWork` charges recursively
for every small square and every factor-list copy. The output encoder
then emits the alphabet, term tags, sign bits and all binary names.
All arithmetic and indexing during these passes use words of width at
most `21 * (N+2)` for input bit length `N`. The square charges binary
digit operations, including the elementary name and coefficient arithmetic.
Rational witness evaluation is used only in the correctness proof. -/
def bitBudget (problem : ExplicitInstance) : Nat :=
  (200 * (problem.count + 1) * (problem.ties.length + 1) + fragmentWork problem.toInstance +
    (compileExplicit problem).encode.length) * (21 * (problem.bitLength + 2)) ^ 2

theorem outputBits_polynomial (problem : ExplicitInstance) :
    (compileExplicit problem).encode.length ≤ 128020 * (problem.encode.length + 2) ^ 2 := by
  rw [SparseZeroProblem.encode_length, ExplicitInstance.encode_length]
  let b := problem.bitLength + 2
  have p := problem.vertices_le_bits
  have t := problem.ties_le_bits
  have width : nameWidth (18 * problem.count) ≤ 18 * b := by
    have logs := Nat.log2_le_self (18 * problem.count)
    unfold nameWidth
    dsimp [b]
    omega
  have count : (compileExplicit problem).terms.length ≤ 1280 * b := by
    have h := termCount_bound problem.toInstance
    rw [TiesToPolynomial.residuals_length] at h
    change (compileExplicit problem).terms.length ≤ _ at h
    dsimp [ExplicitInstance.toInstance, b] at h ⊢
    omega
  have sizes : ((compileExplicit problem).terms.map fun term =>
      1 + term.bitLength (nameWidth (compileExplicit problem).count)).sum ≤
        (compileExplicit problem).terms.length * (100 * b) := by
    apply sum_bound
    intro term member
    have bound := termBits_bound problem.toInstance term member
    change term.bitLength (nameWidth (18 * problem.count)) ≤
      5 + 4 * (nameWidth (18 * problem.count) + 4) at bound
    change 1 + term.bitLength (nameWidth (18 * problem.count)) ≤ _
    have positive : 2 ≤ b := by dsimp [b]; omega
    omega
  have raw : (compileExplicit problem).bitLength ≤ (18 * problem.count + 2) + (1280 * b) * (100 * b) :=
    Nat.add_le_add_left (Nat.le_trans sizes (Nat.mul_le_mul_right _ count)) _
  have linear : 18 * problem.count + 2 ≤ 20 * b ^ 2 := by
    have le : b ≤ b ^ 2 := by
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 2 by decide))
    exact Nat.le_trans (by dsimp [b]; omega : 18 * problem.count + 2 ≤ 20 * b) (Nat.mul_le_mul_left _ le)
  calc
    _ ≤ (18 * problem.count + 2) + (1280 * b) * (100 * b) := raw
    _ ≤ 20 * b ^ 2 + (1280 * b) * (100 * b) := Nat.add_le_add_right linear _
    _ = _ := by
      have product : (1280 * b) * (100 * b) = (1280 * 100) * b ^ 2 := by
        rw [Nat.pow_two]
        ac_rfl
      rw [product, ← Nat.add_mul]

theorem bitBudget_polynomial (problem : ExplicitInstance) :
    bitBudget problem ≤ 300000000 * (problem.encode.length + 2) ^ 4 := by
  rw [ExplicitInstance.encode_length]
  let b := problem.bitLength + 2
  have vertices := problem.vertices_le_bits
  have ties := problem.ties_le_bits
  have hloops : 200 * (problem.count + 1) * (problem.ties.length + 1) ≤ 200 * b ^ 2 := by
    rw [Nat.pow_two]
    simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_left 200
      (Nat.mul_le_mul (show problem.count + 1 ≤ b by dsimp [b]; omega)
        (show problem.ties.length + 1 ≤ b by dsimp [b]; omega)))
  have hfrag : fragmentWork problem.toInstance ≤ 327680 * b ^ 2 := by
    have h := fragmentWork_bound problem.toInstance
    have hb : b ≤ b ^ 2 := by
      simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 2 by decide))
    exact Nat.le_trans (by change fragmentWork _ ≤ _ at h; dsimp [ExplicitInstance.toInstance, b] at h ⊢; omega)
      (Nat.mul_le_mul_left _ hb)
  have hout := outputBits_polynomial problem
  rw [ExplicitInstance.encode_length] at hout
  calc
    _ ≤ (200 * b ^ 2 + 327680 * b ^ 2 + 128020 * b ^ 2) * (21 * b) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add hloops hfrag) hout)
    _ ≤ _ := by
      have coefficients : (200 + 327680 + 128020) * (21 ^ 2) ≤ 300000000 := by decide
      have expanded : (200 * b ^ 2 + 327680 * b ^ 2 + 128020 * b ^ 2) * (21 * b) ^ 2 =
          ((200 + 327680 + 128020) * (21 ^ 2)) * b ^ 4 := by
        rw [← Nat.add_mul, ← Nat.add_mul, Nat.mul_pow]
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
      rw [expanded]
      exact Nat.mul_le_mul_right _ coefficients

end Thesis.Causality.QualitativeTies.TiesToSparse
