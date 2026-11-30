import Thesis.Probability.BitStreamFields
import Thesis.Probability.BitStreamWriter
import Thesis.Probability.SparseIntegerPolynomial

namespace Thesis.Probability
open BitStream FiniteBinaryEncoding

/-!
# Reading a sparse integer polynomial from bits

Both digit fields use tagged lists. The decoder preserves their precise
lengths and order, including high zero digits and the negative sign on a
zero magnitude. It also preserves repeated monomials and repeated factors.
It never evaluates a magnitude or exponent when decoding the sparse input.
-/

private def sparseFactorCodec (count : Nat) : Codec (Fin count × BinaryNatural) :=
  (nameCodec count).product Codec.bit.sequence

private def sparseMonomialCodec (count : Nat) : Codec (SparseMonomial (Fin count)) :=
  (Codec.bit.product (Codec.bit.sequence.product (sparseFactorCodec count).sequence)).relabel
    (fun (sign, digits, factors) => ⟨⟨sign, digits⟩, factors⟩)
    (fun term => (term.coefficient.negative, term.coefficient.magnitude, term.factors))
    (fun _ => rfl) (fun _ => rfl)

private theorem sparseMonomialCodec_encode {count : Nat} (term : SparseMonomial (Fin count)) :
    (sparseMonomialCodec count).encode term = term.encode := rfl

def SparseZeroProblem.codec : Codec SparseZeroProblem :=
  (Codec.unary.sigma fun count => (sparseMonomialCodec count).sequence).relabel
    (fun data => ⟨data.1, data.2⟩) (fun problem => ⟨problem.count, problem.terms⟩)
    (fun _ => rfl) (fun _ => rfl)

theorem SparseZeroProblem.codec_encode (problem : SparseZeroProblem) :
    codec.encode problem = problem.encode := by
  change (List.replicate problem.count true ++ [false]) ++
    sequence (sparseMonomialCodec problem.count).encode problem.terms = _
  have same : (sparseMonomialCodec problem.count).encode = SparseMonomial.encode := by
    funext term
    exact sparseMonomialCodec_encode term
  rw [same, List.append_assoc]
  rfl

def SparseZeroProblem.decodeCounted (input : Bits) : Counted (Option SparseZeroProblem) :=
  let parsed := codec.read input
  ⟨parsed.complete, parsed.visits + 2⟩

def SparseZeroProblem.decode (input : Bits) : Option SparseZeroProblem := (decodeCounted input).value

private theorem SparseZeroProblem.decode_eq (input : Bits) : decode input = codec.decode input := rfl

/-- Success is exactly membership in the range of the existing encoder.
The parser must consume the entire input, including the final terminator. -/
theorem SparseZeroProblem.decode_iff (input : Bits) (problem : SparseZeroProblem) :
    decode input = some problem ↔ input = problem.encode := by
  rw [decode_eq, codec.decode_iff, codec_encode]

@[simp] theorem SparseZeroProblem.decode_encode (problem : SparseZeroProblem) :
    decode problem.encode = some problem := (decode_iff _ _).mpr rfl

private theorem sparseMonomialCodec_pays (count bound : Nat) (fits : count ≤ bound) :
    (sparseMonomialCodec count).read.Pays (nameReserve bound + 15) 16 := by
  have digitCost : Codec.bit.sequence.read.Pays 5 1 := Reader.sequence_pays _ _ _ Reader.bit_pays
  have factorCost : (sparseFactorCodec count).read.Pays 5 (nameReserve bound + 6) :=
    Codec.product_pays _ _ ((nameCodec_pays count bound fits).raise (by decide) (Nat.le_refl _)) digitCost
  have factorsCost : (sparseFactorCodec count).sequence.read.Pays (nameReserve bound + 15) 1 := by
    have paid := Reader.sequence_pays _ _ _ factorCost
    exact paid.raise (by omega) (Nat.le_refl _)
  have wideDigits : Codec.bit.sequence.read.Pays (nameReserve bound + 15) 1 :=
    digitCost.raise (by omega) (Nat.le_refl _)
  have bodyCost := Codec.product_pays _ _ wideDigits factorsCost
  have wideBit : Codec.bit.read.Pays (nameReserve bound + 15) 1 :=
    Reader.bit_pays.raise (by omega) (Nat.le_refl _)
  have fieldsCost := Codec.product_pays _ _ wideBit bodyCost
  exact (Codec.relabel_pays _ _ _ _ _ fieldsCost).raise (Nat.le_refl _) (by decide)

/-- Structural visits taken by the actual parser, including an unsuccessful
parse. All arithmetic is on list sizes, name indices or the counter; raw
coefficient and exponent fields remain bit lists. -/
theorem SparseZeroProblem.codec_visits (input : Bits) :
    (codec.read input).visits ≤ (nameReserve input.length + 36) * input.length + 10 := by
  unfold codec
  apply Nat.le_trans (Reader.relabel_visits_le ..)
  have bodyPaid (count : Nat) (fits : count ≤ input.length) :
      (sparseMonomialCodec count).sequence.read.Pays (nameReserve input.length + 34) 1 := by
    have budget := Reader.sequence_pays _ _ _ (sparseMonomialCodec_pays count input.length fits)
    exact budget
  have paid := Codec.unary_sigma_visits (fun count => (sparseMonomialCodec count).sequence)
    input _ _ bodyPaid
  simp only [Nat.add_mul] at paid ⊢
  omega

theorem SparseZeroProblem.decodeCounted_visits (input : Bits) :
    (decodeCounted input).visits ≤ (nameReserve input.length + 36) * input.length + 12 :=
  Nat.add_le_add_right (codec_visits input) 2

private def writeFactor (factor : Fin n × BinaryNatural) : Writer.Write :=
  Writer.join (Writer.nameField factor.1) (Writer.binaryDigits factor.2)

private def writeMonomial (term : SparseMonomial (Fin n)) : Writer.Write :=
  Writer.cons term.coefficient.negative
    (Writer.join (Writer.binaryDigits term.coefficient.magnitude) (Writer.sequence writeFactor term.factors))

private theorem writeFactor_value (factor : Fin n × BinaryNatural) :
    (writeFactor factor).value = name factor.1 ++ sequence List.singleton factor.2 := by
  unfold writeFactor
  rw [Writer.join_value, Writer.nameField_value, Writer.binaryDigits_value]

private theorem writeMonomial_value (term : SparseMonomial (Fin n)) : (writeMonomial term).value = term.encode := by
  unfold writeMonomial SparseMonomial.encode
  simp only [Writer.cons, Writer.join_value, Writer.binaryDigits_value, Writer.sequence_value, writeFactor_value]

private theorem writeFactor_linear (factor : Fin n × BinaryNatural) : (writeFactor factor).Linear 14 :=
  Writer.join_linear (Writer.nameField_linear factor.1) (Writer.binaryDigits_linear factor.2)

private theorem writeMonomial_linear (term : SparseMonomial (Fin n)) : (writeMonomial term).Linear 40 := by
  have factors := Writer.sequence_linear_of_fields writeFactor term.factors 14 (fun factor _ => writeFactor_linear factor)
  have coeff := (Writer.binaryDigits_linear term.coefficient.magnitude).raise (show 5 ≤ 18 by decide)
  exact Writer.cons_linear _ (Writer.join_linear coeff factors) (by decide)

def SparseZeroProblem.encodeCounted (problem : SparseZeroProblem) : Writer.Write :=
  Writer.join (Writer.replicate problem.count true) (Writer.cons false (Writer.sequence writeMonomial problem.terms))

theorem SparseZeroProblem.encodeCounted_value (problem : SparseZeroProblem) :
    (problem.encodeCounted).value = problem.encode := by
  unfold encodeCounted encode
  simp only [Writer.join_value, Writer.replicate_value, Writer.cons, Writer.sequence_value, writeMonomial_value]

theorem SparseZeroProblem.encodeCounted_visits (problem : SparseZeroProblem) :
    (problem.encodeCounted).visits ≤ 92 * (problem.encode.length + 1) := by
  have terms := Writer.sequence_linear_of_fields writeMonomial problem.terms 40 (fun term _ => writeMonomial_linear term)
  have alphabet := (Writer.replicate_linear problem.count true).raise (show 1 ≤ 44 by decide)
  have paid := Writer.join_linear alphabet (Writer.cons_linear false terms (by decide))
  change problem.encodeCounted.Linear 92 at paid
  unfold Counted.Linear at paid
  rw [encodeCounted_value] at paid
  exact paid

/-- Emitting the unary declaration pays for every declared name even
when that name has no other occurrence in the output. -/
theorem SparseZeroProblem.encodeCounted_declared (problem : SparseZeroProblem) :
    problem.count ≤ (problem.encodeCounted).visits := by
  simp only [encodeCounted, Writer.join_visits, Writer.replicate_visits]
  omega

end Thesis.Probability
