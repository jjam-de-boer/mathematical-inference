import Thesis.Causality.QualitativeTieRateCodec

namespace Thesis.Causality.QualitativeTies
open Probability BitStream

/-!
# Bit cost of the serialized causal-tie programs

The three computations return their results and accumulate charges in
the same recursions. Reading, copying, and constructing lists are charged
by the cells actually visited. The numerical primitives act on binary
magnitude words. Carries, borrows, magnitude comparison, trimming, and
schoolbook multiplication have proved digit costs in
BinaryWordExecution; signed fraction operations charge their actual
cross products and sums separately.

For bookkeeping and references we use a uniform padded word capacity.
It allows words for raw lengths and name indices, fixed template
constants, addresses into the constructed lists, and accumulated counters.
Unary declarations bound the read-side name indices. Emitted register
and graph indices are finite indices in the bounded-size compiler stages.
Coefficient and exponent digit strings are stored as lists and the
reverse compiler uses their digits as instructions. It never places
their decoded values in bookkeeping words. Rates in the local kernel
are already charged on their actual operands, and the constants in that
bound come from finitely many normalized kernel executions.

This is a bit-cost model for the specified list and arithmetic operations.
It concerns digit operations and structural accesses, not elapsed time
or the behavior of a particular Lean compiler or allocator.
-/

/-- A padded word can hold an index into the raw input, a constructed
cell, or an accumulated work count. Small template constants and
temporary tags have a fixed extra allowance. -/
def bookkeepingWidth (inputLength visits : Nat) : Nat :=
  64 * (inputLength + visits + 257)

theorem bookkeepingWidth_fits (inputLength visits index : Nat)
    (enclosed : index ≤ inputLength + visits + 256) :
    (BinaryNatural.encode index).length + 1 ≤ bookkeepingWidth inputLength visits := by
  have digits := BinaryNatural.encode_length_le index
  unfold bookkeepingWidth
  omega

/-- The forward allocator uses eighteen consecutive positions per
source vertex. The unary declaration of the result pays for them all,
so the same word capacity works during construction and serialization. -/
theorem forward_name_capacity (input : Bits) (problem : ExplicitInstance)
    (decoded : ExplicitInstance.decode input = some problem) (i : Nat)
    (allocated : i ≤ 18 * problem.count) :
    (BinaryNatural.encode i).length + 1 ≤ bookkeepingWidth input.length (reduceToSparseCounted input).visits := by
  have count : (TiesToSparse.compileExplicit problem).count = 18 * problem.count := rfl
  have paid := (TiesToSparse.compileExplicit problem).encodeCounted_declared
  unfold ExplicitInstance.decode at decoded
  have whole : (reduceToSparseCounted input).visits =
      (ExplicitInstance.decodeCounted input).visits + (TiesToSparse.compileExplicitCounted problem).visits +
        (TiesToSparse.compileExplicit problem).encodeCounted.visits + 5 := by
    unfold reduceToSparseCounted
    dsimp only
    rw [decoded]
    simp only [TiesToSparse.compileExplicitCounted_value]
  rw [count] at paid
  exact bookkeepingWidth_fits _ _ _ (Nat.le_trans allocated (by rw [whole]; omega))

/-- The reverse allocator reuses the final graph's unary declaration
as a bound on every earlier finite register or instruction index.
This check never evaluates any of the registers. -/
theorem reverse_name_capacity (input : Bits) (polynomial : SparseZeroProblem)
    (decoded : SparseZeroProblem.decode input = some polynomial) (stage i : Nat)
    (available : stage ∈ SparsePolynomialToTies.constructionSizes polynomial) (allocated : i ≤ stage) :
    (BinaryNatural.encode i).length + 1 ≤ bookkeepingWidth input.length (reduceToTiesCounted input).visits := by
  have stageBound := SparsePolynomialToTies.constructionSizes_le polynomial stage available
  have paid := (SparsePolynomialToTies.compile polynomial).encodeCounted_declared
  unfold SparseZeroProblem.decode at decoded
  have whole : (reduceToTiesCounted input).visits =
      (SparseZeroProblem.decodeCounted input).visits + (SparsePolynomialToTies.compileCounted polynomial).visits +
        (SparsePolynomialToTies.compile polynomial).encodeCounted.visits + 5 := by
    unfold reduceToTiesCounted
    dsimp only
    rw [decoded]
    simp only [SparsePolynomialToTies.compileCounted_value]
  exact bookkeepingWidth_fits _ _ _ (Nat.le_trans (Nat.le_trans allocated stageBound) (by rw [whole]; omega))

/-- Conservative bit charge for a run. Fraction charges may already be
digit costs. Pricing those charges once more at the bookkeeping tariff
only enlarges the bound. Keeping the upper bound at this common scale
makes the raw composition independent of the mix of scalar instructions. -/
def bitCharge (inputLength visits : Nat) : Nat :=
  visits * BinaryWord.tariff (bookkeepingWidth inputLength visits)

theorem bitCharge_mono (inputLength : Nat) {done limit : Nat} (h : done ≤ limit) :
    bitCharge inputLength done ≤ bitCharge inputLength limit := by
  apply Nat.mul_le_mul h
  unfold BinaryWord.tariff bookkeepingWidth
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left h _) _)) _

/-- Price the very same result-producing computation in the binary-word
model. The recorded execution is shared with its output projection. -/
def bitExecution (input : Bits) (run : Counted Bits) : Counted Bits :=
  let size := Counted.length input
  ⟨run.value, bitCharge size.value (run.visits + size.visits + 8)⟩

theorem bitExecution_visits (input : Bits) (run : Counted Bits) (visits : Nat) (fit : run.visits ≤ visits) :
    (bitExecution input run).visits ≤ bitCharge input.length (visits + input.length + 9) := by
  simp only [bitExecution, Counted.length_value, Counted.length_visits]
  apply bitCharge_mono
  omega

def forwardBitExecution (input : Bits) : Counted Bits :=
  bitExecution input (reduceToSparseCounted input)

def reverseBitExecution (input : Bits) : Counted Bits :=
  bitExecution input (reduceToTiesCounted input)

def localBitExecution (input : Bits) : Counted Bits :=
  bitExecution input (decideLocalBitsCounted input)

/-- Each budget is an explicit polynomial in the original bit length.
The same formula bounds short rejected inputs and accepted instances. -/
theorem forwardBitExecution_correct (input : Bits) :
    (sparseLanguage (forwardBitExecution input).value ↔ tieLanguage input) ∧
    (forwardBitExecution input).visits ≤ bitCharge input.length (forwardVisitBound input.length + input.length + 9) :=
  ⟨reduceToSparse_correct input, bitExecution_visits _ _ _ (reduceToSparseCounted_visits input)⟩

theorem reverseBitExecution_correct (input : Bits) :
    (tieLanguage (reverseBitExecution input).value ↔ sparseLanguage input) ∧
    (reverseBitExecution input).visits ≤ bitCharge input.length (reverseVisitBound input.length + input.length + 9) :=
  ⟨reduceToTies_correct input, bitExecution_visits _ _ _ (reduceToTiesCounted_visits input)⟩

theorem localBitExecution_correct :
    ∃ cap, ∀ input : Bits, (localBitExecution input).value = decideLocalBits input ∧ LocalSerializedSpec input ∧
      (localBitExecution input).visits ≤ bitCharge input.length (localVisitBound cap input.length + input.length + 9) := by
  obtain ⟨cap, time⟩ := decideLocalBitsCounted_visits
  exact ⟨cap, fun input => ⟨rfl, decideLocalBits_spec input, bitExecution_visits _ _ _ (time input)⟩⟩

/-- Binary interface and polynomial accounting for both total reductions
and the checked local procedure. The local output's semantic cases are
given by decideLocalBits_spec, including direct realization by the
decoded table and a distinct result outside the local domain. -/
theorem binary_execution_boundary :
    ∃ cap, ∀ input : Bits,
      ((sparseLanguage (forwardBitExecution input).value ↔ tieLanguage input) ∧
        (forwardBitExecution input).visits ≤ bitCharge input.length (forwardVisitBound input.length + input.length + 9)) ∧
      ((tieLanguage (reverseBitExecution input).value ↔ sparseLanguage input) ∧
        (reverseBitExecution input).visits ≤ bitCharge input.length (reverseVisitBound input.length + input.length + 9)) ∧
      ((localBitExecution input).value = decideLocalBits input ∧ LocalSerializedSpec input ∧
        (localBitExecution input).visits ≤ bitCharge input.length (localVisitBound cap input.length + input.length + 9)) := by
  obtain ⟨cap, localCorrect⟩ := localBitExecution_correct
  exact ⟨cap, fun input => ⟨forwardBitExecution_correct input, reverseBitExecution_correct input, localCorrect input⟩⟩

end Thesis.Causality.QualitativeTies
