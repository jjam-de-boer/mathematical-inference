import Thesis.Probability.BitStreamFields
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

def SparseZeroProblem.decode : Bits → Option SparseZeroProblem := codec.decode

/-- Success is exactly membership in the range of the existing encoder.
The parser must consume the entire input, including the final terminator. -/
theorem SparseZeroProblem.decode_iff (input : Bits) (problem : SparseZeroProblem) :
    decode input = some problem ↔ input = problem.encode := by
  rw [decode, codec.decode_iff, codec_encode]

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

end Thesis.Probability
