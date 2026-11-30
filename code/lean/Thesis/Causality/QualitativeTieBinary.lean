import Thesis.Causality.QualitativeTieComplexity
import Thesis.Probability.SparsePolynomialCodec

namespace Thesis.Causality.QualitativeTies
open Probability BitStream

/-!
# Both reductions on raw bitstrings

A word is accepted by the source language exactly when its complete
decoding succeeds and the resulting instance is realizable over the
rationals. An invalid word maps to a fixed unsatisfiable instance in the
target format. This convention makes each reduction a total function
and keeps an invalid encoding distinct from an encoded yes-instance.
-/

def tieLanguage (input : Bits) : Prop :=
  ∃ problem : ExplicitInstance, ExplicitInstance.decode input = some problem ∧ problem.toInstance.Realizable

def sparseLanguage (input : Bits) : Prop :=
  ∃ problem : SparseZeroProblem, SparseZeroProblem.decode input = some problem ∧ problem.Solvable

private def polynomialNo : SparseZeroProblem := ⟨0, [⟨⟨false, [true]⟩, []⟩]⟩

private theorem polynomialNo_refuted : ¬ polynomialNo.Solvable := by
  rintro ⟨values, zero⟩
  have impossible : (1 : Int) = 0 := by
    simp [polynomialNo, SparseZeroProblem.expression, IntegerPolynomial.sum,
      SparseMonomial.expression, SparseMonomial.factorProduct, SignedBinary.decode,
      BinaryNatural.decode, IntegerPolynomial.evaluate, SignedRatio.Equiv,
      SignedRatio.zero, SignedRatio.add, SignedRatio.mul] at zero
  exact (by decide : (1 : Int) ≠ 0) impossible

private def tieNo : Instance where
  count := 1
  graph := {
    parent := fun _ => none
    parentEarlier := fun impossible => by cases impossible
    parentRoot := fun impossible => by cases impossible
    uniqueChild := fun impossible _ => by cases impossible
  }
  ties := [⟨.set 0 false, ⟨0, false⟩, ⟨0, true⟩⟩]

private theorem tieNo_refuted : ¬ tieNo.Realizable := by
  intro possible
  obtain ⟨rates, ties⟩ := tieNo.realizable_iff_rates.mp possible
  have failed := ties _ List.mem_cons_self
  change QProb.Equiv QProb.one QProb.zero at failed
  exact (by decide : ¬ QProb.Equiv QProb.one QProb.zero) failed

/-- The forward path shares the decoder, layout and serializer results
with their counters. Its value projection is the ordinary reduction. -/
def reduceToSparseCounted (input : Bits) : Writer.Write :=
  let decoded := ExplicitInstance.decodeCounted input
  match decoded.value with
  | none =>
    let output := polynomialNo.encodeCounted
    ⟨output.value, decoded.visits + output.visits + 3⟩
  | some problem =>
    let compiled := TiesToSparse.compileExplicitCounted problem
    let output := compiled.value.encodeCounted
    ⟨output.value, decoded.visits + compiled.visits + output.visits + 5⟩

def reduceToSparse (input : Bits) : Bits := (reduceToSparseCounted input).value

theorem reduceToSparse_eq (input : Bits) :
    reduceToSparse input = (match ExplicitInstance.decode input with
      | none => polynomialNo.encode
      | some problem => (TiesToSparse.compileExplicit problem).encode) := by
  unfold reduceToSparse reduceToSparseCounted ExplicitInstance.decode
  dsimp only
  cases (ExplicitInstance.decodeCounted input).value <;>
    simp only [SparseZeroProblem.encodeCounted_value, TiesToSparse.compileExplicitCounted_value]

private def forwardVisitBound (bits : Nat) : Nat :=
  ExplicitInstance.decodeVisitBound bits + bits * (2 * bits + 67079) + 268215 * bits + 13 +
    92 * (128020 * (bits + 2) ^ 2 + 1) + 5

/-- Structural work of the full forward path, including output assembly,
on both valid and invalid input. Numeric operations are priced at the
word level here, prior to their refinement to Boolean digit operations. -/
theorem reduceToSparseCounted_visits (input : Bits) :
    (reduceToSparseCounted input).visits ≤ forwardVisitBound input.length := by
  have decodeWork := ExplicitInstance.decodeCounted_visits input
  unfold reduceToSparseCounted forwardVisitBound
  dsimp only
  cases found : (ExplicitInstance.decodeCounted input).value with
  | none =>
    have noWork : polynomialNo.encodeCounted.visits ≤ 100 := by decide
    have positive : 1 ≤ (input.length + 2) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_pos (by omega) (by omega)
    have cost := Nat.mul_le_mul_left 128020 positive
    change (ExplicitInstance.decodeCounted input).visits + polynomialNo.encodeCounted.visits + 3 ≤ _
    omega
  | some problem =>
    have same : input = problem.encode := (ExplicitInstance.decode_iff input problem).mp found
    have n := problem.vertices_le_bits
    have t := problem.ties_le_bits
    rw [← ExplicitInstance.encode_length, ← same] at n t
    have compiler := TiesToSparse.compileExplicitCounted_visits problem
    have shape : (TiesToSparse.compileExplicitCounted problem).visits ≤
        input.length * (2 * input.length + 67079) + 268215 * input.length + 13 := by
      refine Nat.le_trans compiler (Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _)
      · exact Nat.mul_le_mul t (Nat.add_le_add_right (Nat.mul_le_mul_left 2 n) _)
      · exact Nat.mul_le_mul_left _ n
    have writer := (TiesToSparse.compileExplicitCounted problem).value.encodeCounted_visits
    rw [TiesToSparse.compileExplicitCounted_value] at writer
    have output := TiesToSparse.outputBits_polynomial problem
    rw [← same] at output
    change (ExplicitInstance.decodeCounted input).visits + (TiesToSparse.compileExplicitCounted problem).visits +
      (TiesToSparse.compileExplicitCounted problem).value.encodeCounted.visits + 5 ≤ _
    rw [TiesToSparse.compileExplicitCounted_value]
    have writerBound := Nat.mul_le_mul_left 92 (Nat.add_le_add_right output 1)
    omega

def reduceToTiesCounted (input : Bits) : Writer.Write :=
  let decoded := SparseZeroProblem.decodeCounted input
  match decoded.value with
  | none =>
    let output := tieNo.explicit.encodeCounted
    ⟨output.value, decoded.visits + output.visits + 3⟩
  | some polynomial =>
    let compiled := SparsePolynomialToTies.compileCounted polynomial
    let output := compiled.value.encodeCounted
    ⟨output.value, decoded.visits + compiled.visits + output.visits + 5⟩

def reduceToTies (input : Bits) : Bits := (reduceToTiesCounted input).value

theorem reduceToTies_eq (input : Bits) :
    reduceToTies input = (match SparseZeroProblem.decode input with
      | none => tieNo.explicit.encode
      | some polynomial => (SparsePolynomialToTies.compile polynomial).encode) := by
  unfold reduceToTies reduceToTiesCounted SparseZeroProblem.decode
  dsimp only
  cases (SparseZeroProblem.decodeCounted input).value <;>
    simp only [ExplicitInstance.encodeCounted_value, SparsePolynomialToTies.compileCounted_value]

private def reverseVisitBound (bits : Nat) : Nat :=
  (nameReserve bits + 36) * bits + 12 + 30000 * (bits + 2) ^ 2 +
    156 * (1000000 * (bits + 2) ^ 2 + 1) + 5

/-- Construction, shared gate emission, both bounded translations and
serialization are included in the counted reverse run. The cost bound
uses the original length even when the decoder fails. -/
theorem reduceToTiesCounted_visits (input : Bits) :
    (reduceToTiesCounted input).visits ≤ reverseVisitBound input.length := by
  have decodeWork := SparseZeroProblem.decodeCounted_visits input
  unfold reduceToTiesCounted reverseVisitBound
  dsimp only
  cases found : (SparseZeroProblem.decodeCounted input).value with
  | none =>
    have noWork : tieNo.explicit.encodeCounted.visits ≤ 1000 := by decide
    have positive : 1 ≤ (input.length + 2) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_pos (by omega) (by omega)
    have cost := Nat.mul_le_mul_left 1000000 positive
    change (SparseZeroProblem.decodeCounted input).visits + tieNo.explicit.encodeCounted.visits + 3 ≤ _
    omega
  | some polynomial =>
    have same : input = polynomial.encode := (SparseZeroProblem.decode_iff input polynomial).mp found
    have compiler := SparsePolynomialToTies.compileCounted_visits polynomial
    have output := SparsePolynomialToTies.outputBits_polynomial polynomial
    rw [← same] at compiler output
    have writer := (SparsePolynomialToTies.compile polynomial).encodeCounted_visits
    have writerBound := Nat.mul_le_mul_left 156 (Nat.add_le_add_right output 1)
    change (SparseZeroProblem.decodeCounted input).visits + (SparsePolynomialToTies.compileCounted polynomial).visits +
      (SparsePolynomialToTies.compileCounted polynomial).value.encodeCounted.visits + 5 ≤ _
    rw [SparsePolynomialToTies.compileCounted_value]
    omega

theorem sparseLanguage_encode (problem : SparseZeroProblem) :
    sparseLanguage problem.encode ↔ problem.Solvable := by
  constructor
  · rintro ⟨decoded, accepted, solution⟩
    rw [SparseZeroProblem.decode_encode] at accepted
    cases accepted
    exact solution
  · intro solution
    exact ⟨problem, SparseZeroProblem.decode_encode _, solution⟩

theorem tieLanguage_encode (problem : ExplicitInstance) :
    tieLanguage problem.encode ↔ problem.toInstance.Realizable := by
  constructor
  · rintro ⟨decoded, accepted, solution⟩
    rw [ExplicitInstance.decode_encode] at accepted
    cases accepted
    exact solution
  · intro solution
    exact ⟨problem, ExplicitInstance.decode_encode _, solution⟩

theorem reduceToSparse_correct (input : Bits) :
    sparseLanguage (reduceToSparse input) ↔ tieLanguage input := by
  cases parsed : ExplicitInstance.decode input with
  | none =>
    rw [reduceToSparse_eq, parsed, sparseLanguage_encode]
    constructor
    · exact fun impossible => (polynomialNo_refuted impossible).elim
    · rintro ⟨problem, accepted, _⟩
      rw [parsed] at accepted
      cases accepted
  | some problem =>
    rw [reduceToSparse_eq, parsed, sparseLanguage_encode, TiesToSparse.compileExplicit_correct]
    constructor
    · exact fun solution => ⟨problem, parsed, solution⟩
    · rintro ⟨decoded, accepted, solution⟩
      rw [parsed] at accepted
      cases accepted
      exact solution

theorem reduceToTies_correct (input : Bits) :
    tieLanguage (reduceToTies input) ↔ sparseLanguage input := by
  cases parsed : SparseZeroProblem.decode input with
  | none =>
    rw [reduceToTies_eq, parsed, tieLanguage_encode, Instance.explicit_roundtrip]
    constructor
    · exact fun impossible => (tieNo_refuted impossible).elim
    · rintro ⟨problem, accepted, _⟩
      rw [parsed] at accepted
      cases accepted
  | some problem =>
    rw [reduceToTies_eq, parsed, tieLanguage_encode, SparsePolynomialToTies.compile_correct]
    constructor
    · exact fun solution => ⟨problem, parsed, solution⟩
    · rintro ⟨decoded, accepted, solution⟩
      rw [parsed] at accepted
      cases accepted
      exact solution

end Thesis.Causality.QualitativeTies
