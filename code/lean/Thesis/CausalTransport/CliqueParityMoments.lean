import Thesis.CausalTransport.CliqueParityFitting
import Thesis.Probability.FiniteSignedProduct
import Thesis.Probability.RationalMonomial

namespace Thesis.Causality.CliqueParityMoments

open Probability FiniteProbRecord
open Probability.RationalMonomial (product product_congr)
open ParitySourceFactorization (xorOn xorOn_congr xorOn_xor xorOn_swap and_xorOn xorOn_append)

/-!
# Signed parity moments of finite Boolean laws

A moment is the mean of the sign of a selected parity. For an independent
clique-bit readout, a source contributes its signed mean when its mask
meets the selected vertices in odd cardinality. A two-vertex mask hence
contributes exactly when the selected set cuts its edge.
-/

abbrev Word (count : Nat) := Fin count → Bool

def masks (count : Nat) : List (Word count) :=
  FiniteProduct.enumeration count (fun _ => Bool) (fun _ => [false, true])

theorem mem_masks {count : Nat} (mask : Word count) : mask ∈ masks count := by
  have complete : ∀ value : Bool, value ∈ [false, true] := by decide +kernel
  exact FiniteProduct.enumeration_complete _ _ _ (fun _ value => complete value) mask

def selectedParity {count : Nat} (mask bits : Word count) : Bool :=
  xorOn (List.finRange count) (fun vertex => mask vertex && bits vertex)

def moment {count : Nat} (law : FiniteProbRecord (Word count)) (mask : Word count) : SignedRatio :=
  ⟨law.signedMass (fun sample => characterSign (selectedParity mask sample)), law.den, law.den_pos⟩

def mean (law : FiniteProbRecord Bool) : SignedRatio :=
  ⟨law.signedMass characterSign, law.den, law.den_pos⟩

theorem product_num (count : Nat) (vals : Fin count → SignedRatio) :
    (product count vals).num = FiniteProduct.iProduct count (fun i => (vals i).num) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [RationalMonomial.product, SignedRatio.mul, FiniteProduct.iProduct, ih]

theorem product_den (count : Nat) (vals : Fin count → SignedRatio) :
    (product count vals).den = FiniteProduct.natProduct count (fun i => (vals i).den) := by
  induction count with
  | zero => rfl
  | succ count ih => simp only [RationalMonomial.product, SignedRatio.mul, FiniteProduct.natProduct, ih]

theorem sign_xorOn (count : Nat) (bits : Word count) :
    characterSign (xorOn (List.finRange count) bits) =
      FiniteProduct.iProduct count (fun i => characterSign (bits i)) := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [List.finRange_succ_last, xorOn_append]
    change characterSign (Bool.xor (xorOn ((List.finRange count).map Fin.castSucc) bits)
      (Bool.xor (bits (Fin.last count)) false)) = _
    have mapped : xorOn ((List.finRange count).map Fin.castSucc) bits =
        xorOn (List.finRange count) (fun i => bits i.castSucc) := by
      unfold xorOn
      rw [List.foldr_map]
    rw [mapped, Bool.xor_false, characterSign_xor, ih]
    exact Int.mul_comm _ _

private theorem product_signedMean (count : Nat) (factors : Fin count → FiniteProbRecord Bool)
    (integrand : Fin count → Bool → Int) :
    let prior := FiniteProduct.record count (fun _ => Bool) factors
    SignedRatio.Equiv
      ⟨prior.signedMass (fun sample => FiniteProduct.iProduct count (fun i => integrand i (sample i))),
        prior.den, prior.den_pos⟩
      (product count (fun i => ⟨(factors i).signedMass (integrand i), (factors i).den, (factors i).den_pos⟩)) := by
  have mass := FiniteProduct.record_signedMass_rectangular count _ factors integrand
  have den (cols : Nat) (records : Fin cols → FiniteProbRecord Bool) :
      (FiniteProduct.record cols (fun _ => Bool) records).den =
        FiniteProduct.natProduct cols (fun i => (records i).den) := by
    induction cols with
    | zero => rfl
    | succ cols ih =>
      change (records (Fin.last cols)).den * (FiniteProduct.record cols (fun _ => Bool)
        (fun i => records i.castSucc)).den = _
      rw [ih]
      rfl
  dsimp only
  unfold SignedRatio.Equiv
  simp only [mass, product_num, product_den, den]

private theorem mean_mask (law : FiniteProbRecord Bool) (selected : Bool) :
    SignedRatio.Equiv
      ⟨law.signedMass (fun bit => characterSign (selected && bit)), law.den, law.den_pos⟩
      (if selected then mean law else SignedRatio.one) := by
  cases selected
  · simp only [Bool.false_and, characterSign, Bool.false_eq_true, if_false, signedMass_const, SignedRatio.Equiv,
      SignedRatio.one, Int.natCast_one, Int.mul_one, Int.one_mul]
  · exact SignedRatio.equiv_refl _

/-- Compute a parity moment as a product of the selected source means. -/
theorem moment_readout {count sources : Nat} (incident : Fin sources → Word count)
    (offset : Word count) (factors : Fin sources → FiniteProbRecord Bool) (mask : Word count) :
    let prior := FiniteProduct.record sources (fun _ => Bool) factors
    let read (sample : Word sources) (vertex : Fin count) :=
      Bool.xor (offset vertex)
        (xorOn (List.finRange sources) (fun i => incident i vertex && sample i))
    SignedRatio.Equiv (moment (prior.map read) mask)
      (SignedRatio.mul ⟨characterSign (selectedParity mask offset), 1, by decide⟩
        (product sources (fun i => if selectedParity mask (incident i) then mean (factors i) else SignedRatio.one))) := by
  let prior := FiniteProduct.record sources (fun _ => Bool) factors
  let read (sample : Word sources) (vertex : Fin count) :=
    Bool.xor (offset vertex)
      (xorOn (List.finRange sources) (fun i => incident i vertex && sample i))
  have parity (sample : Word sources) : selectedParity mask (read sample) =
      Bool.xor (selectedParity mask offset)
        (xorOn (List.finRange sources) (fun i => selectedParity mask (incident i) && sample i)) := by
    unfold selectedParity
    have split :
        (fun vertex => mask vertex && read sample vertex) =
          fun vertex => Bool.xor (mask vertex && offset vertex)
            (xorOn (List.finRange sources) (fun i => mask vertex && (incident i vertex && sample i))) := by
      funext vertex
      unfold read
      cases selected : mask vertex
      · simp only [Bool.false_and, Bool.false_xor, ParitySourceFactorization.xorOn_false]
      · simp only [Bool.true_and]
    rw [split, xorOn_xor, xorOn_swap]
    apply congrArg (Bool.xor _)
    apply xorOn_congr
    intro i _
    rw [Bool.and_comm (xorOn ..) (sample i), and_xorOn]
    apply xorOn_congr
    intro vertex _
    cases mask vertex <;> cases incident i vertex <;> cases sample i <;> rfl
  change SignedRatio.Equiv (moment (prior.map read) mask) _
  let integrated : SignedRatio :=
    ⟨prior.signedMass (fun sample => FiniteProduct.iProduct sources
      (fun i => characterSign (selectedParity mask (incident i) && sample i))), prior.den, prior.den_pos⟩
  have raw : SignedRatio.Equiv (moment (prior.map read) mask)
      (SignedRatio.mul ⟨characterSign (selectedParity mask offset), 1, by decide⟩ integrated) := by
    change (prior.map read).signedMass (fun sample => characterSign (selectedParity mask sample)) *
      ((1 * prior.den : Nat) : Int) = (characterSign (selectedParity mask offset) * integrated.num) * (prior.den : Int)
    rw [signedMass_map, Nat.one_mul]
    dsimp only [integrated]
    have agrees := signedAtomMass_congr prior.atoms
      (fun sample => characterSign (selectedParity mask (read sample)))
      (fun sample => characterSign (selectedParity mask offset) *
        FiniteProduct.iProduct sources (fun i => characterSign (selectedParity mask (incident i) && sample i)))
      (fun sample => by dsimp only; rw [parity, characterSign_xor, sign_xorOn])
    unfold signedMass
    rw [agrees, signedAtomMass_mul_left]
  refine SignedRatio.equiv_trans raw (SignedRatio.mul_congr (SignedRatio.equiv_refl _) ?_)
  refine SignedRatio.equiv_trans (product_signedMean sources factors
    (fun i bit => characterSign (selectedParity mask (incident i) && bit))) ?_
  exact product_congr sources _ _ (fun i => mean_mask (factors i) (selectedParity mask (incident i)))

end Thesis.Causality.CliqueParityMoments
