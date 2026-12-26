import Thesis.Examples.OppositeBowPointIdentification.RationalConstraints
import Thesis.Examples.OppositeBowPointIdentification.EdgeModel
import Thesis.Probability.FiniteRecordAlmostSure
import Thesis.Probability.FiniteSignedProduct
import Thesis.Probability.FiniteProductGrouping

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability FiniteProbRecord

/-!
# Signed moments for independent grouped inputs

The formulas below use integer-valued integrands while the actual
probability records retain natural weights. Equality on positive support
is used only for the observed or forced Boolean events. Signed product
identities integrate the resulting total readouts, including all
zero-weight labels in the original records.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:65 " +ₛ " => SignedRatio.add
local infixl:70 " *ₛ " => SignedRatio.mul

def expect (record : FiniteProbRecord Ω) (f : Ω → Int) : SignedRatio :=
  ⟨record.signedMass f, record.den, record.den_pos⟩

def signMean (record : FiniteProbRecord Ω) (bit : Event Ω) : SignedRatio :=
  signed (record.probVal bit)

def indicator (bit : Bool) : Int := if bit then 1 else 0

theorem expect_congr (record : FiniteProbRecord Ω) {f g : Ω → Int}
    (same : ∀ value, f value = g value) : expect record f = expect record g := by
  rw [show f = g from funext same]

theorem expect_sign (record : FiniteProbRecord Ω) (bit : Event Ω) :
    expect record (fun value => characterSign (bit value)) ≈ₛ signMean record bit := by
  have split := eventMass_add_complement record.atoms bit
  rw [record.total_mass] at split
  have numerator : record.signedMass (fun value => characterSign (bit value)) =
      (record.den : Int) - 2 * eventMass record.atoms bit := by
    rw [record.signedMass_character]
    omega
  simp only [expect, signMean, signed, probVal, SignedRatio.Equiv, numerator]

theorem expect_indicator (record : FiniteProbRecord Ω) (bit : Event Ω) :
    expect record (fun value => indicator (bit value)) ≈ₛ asSigned (record.probVal bit) := by
  have mass (atoms : List (Ω × Nat)) :
      signedAtomMass atoms (fun value => indicator (bit value)) = eventMass atoms bit := by
    induction atoms with
    | nil => rfl
    | cons atom atoms ih =>
      cases selected : bit atom.1 <;>
        simp only [signedAtomMass, List.map_cons, List.sum_cons, indicator, selected, eventMass,
          Bool.false_eq_true, if_false, if_true, Int.mul_zero, Int.mul_one,
          Int.zero_add, Int.natCast_add] at ih ⊢ <;> rw [ih]
  simp only [expect, asSigned, signedMass, probVal, SignedRatio.Equiv, mass]

theorem expect_const (record : FiniteProbRecord Ω) (value : Int) :
    expect record (fun _ => value) ≈ₛ ⟨value, 1, by decide⟩ := by
  simp only [expect, SignedRatio.Equiv, signedMass_const, Int.natCast_one, Int.mul_one, Int.mul_comm]

theorem expect_add (record : FiniteProbRecord Ω) (f g : Ω → Int) :
    expect record (fun value => f value + g value) ≈ₛ expect record f +ₛ expect record g := by
  change SignedRatio.Equiv
    ⟨signedAtomMass record.atoms (fun value => f value + g value), record.den, record.den_pos⟩ _
  rw [signedAtomMass_add]
  exact SignedRatio.equiv_symm (SignedRatio.add_mk_same_den ..)

theorem expect_scale (record : FiniteProbRecord Ω) (factor : Int) (f : Ω → Int) :
    expect record (fun value => factor * f value) ≈ₛ ⟨factor, 1, by decide⟩ *ₛ expect record f := by
  simp only [expect, SignedRatio.mul, SignedRatio.Equiv, signedMass_mul_left, Nat.one_mul]

theorem signed_congr {p q : QProb} (same : QProb.Equiv p q) : signed p ≈ₛ signed q := by
  have lifted : (p.num : Int) * q.den = (q.num : Int) * p.den := by
    simpa only [Int.natCast_mul] using congrArg Int.ofNat same
  simp only [signed, SignedRatio.Equiv, Int.sub_mul, Int.mul_assoc, lifted]
  rw [Int.mul_comm (p.den : Int)]

theorem signed_neg_complement (record : FiniteProbRecord Ω) (f : Event Ω) :
    signMean record (fun value => !f value) ≈ₛ SignedRatio.neg (signMean record f) := by
  have split := eventMass_add_complement record.atoms f
  rw [record.total_mass] at split
  have numerator : (record.den : Int) - 2 * eventMass record.atoms (fun value => !f value) =
      -((record.den : Int) - 2 * eventMass record.atoms f) := by omega
  simp only [signMean, signed, SignedRatio.neg, SignedRatio.Equiv, probVal, numerator]

private def ratioProduct : (n : Nat) → (Fin n → SignedRatio) → SignedRatio
  | 0, _ => SignedRatio.one
  | n + 1, f => f (Fin.last n) *ₛ ratioProduct n (fun i => f i.castSucc)

private theorem ratioProduct_num (n : Nat) (f : Fin n → SignedRatio) :
    (ratioProduct n f).num = FiniteProduct.iProduct n (fun i => (f i).num) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratioProduct, FiniteProduct.iProduct]
    change (f (Fin.last n)).num * (ratioProduct n (fun i => f i.castSucc)).num = _
    rw [ih]

private theorem ratioProduct_den (n : Nat) (f : Fin n → SignedRatio) :
    (ratioProduct n f).den = FiniteProduct.natProduct n (fun i => (f i).den) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ratioProduct, FiniteProduct.natProduct]
    change (f (Fin.last n)).den * (ratioProduct n (fun i => f i.castSucc)).den = _
    rw [ih]

private theorem denominator_eq (n : Nat) (Value : Fin n → Type u)
    (factors : (i : Fin n) → FiniteProbRecord (Value i)) :
    FiniteProduct.denominator n Value factors = FiniteProduct.natProduct n (fun i => (factors i).den) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [FiniteProduct.denominator, FiniteProduct.natProduct, ih]

private theorem expect_rectangular (n : Nat) (Value : Fin n → Type u)
    (factors : (i : Fin n) → FiniteProbRecord (Value i)) (f : (i : Fin n) → Value i → Int) :
    expect (FiniteProduct.record n Value factors)
      (fun draw => FiniteProduct.iProduct n (fun i => f i (draw i))) ≈ₛ
    ratioProduct n (fun i => expect (factors i) (f i)) := by
  unfold SignedRatio.Equiv
  rw [ratioProduct_num, ratioProduct_den]
  dsimp only [expect]
  rw [FiniteProduct.record_signedMass_rectangular]
  change _ = _ * (FiniteProduct.denominator n Value factors : Int)
  rw [denominator_eq]

private theorem mul_neutral {x unit : SignedRatio} (same : unit ≈ₛ SignedRatio.one) :
    unit *ₛ x ≈ₛ x :=
  SignedRatio.equiv_trans (SignedRatio.mul_congr same (SignedRatio.equiv_refl x)) (SignedRatio.one_mul _)

/-- The three factors AB, BC, DA contribute separately. No function of
the CD input enters this signed integral. -/
theorem expect_arm (original : ProjectedHiddenDAGModel graph)
    (f : EdgeValue original 0 → Int) (g : EdgeValue original 1 → Int)
    (h : EdgeValue original 3 → Int) :
    expect (grouped original).prior (fun draw => h (draw (3 : Fin 4)) *
      (g (draw (1 : Fin 4)) * f (draw (0 : Fin 4)))) ≈ₛ
    expect ((grouped original).factor (3 : Fin 4)) h *ₛ
      (expect ((grouped original).factor (1 : Fin 4)) g *ₛ
        expect ((grouped original).factor (0 : Fin 4)) f) := by
  let factor := (grouped original).factor
  let functions : (i : Fin 4) → EdgeValue original i → Int :=
    Fin.cases f (Fin.cases g (Fin.cases (fun _ => 1) (Fin.cases h (fun i => Fin.elim0 i))))
  have integrated := expect_rectangular 4 (EdgeValue original) factor functions
  change expect (grouped original).prior (fun draw => h (draw (3 : Fin 4)) *
    (1 * (g (draw (1 : Fin 4)) * (f (draw (0 : Fin 4)) * 1)))) ≈ₛ _ at integrated
  simp only [Int.one_mul, Int.mul_one] at integrated
  refine SignedRatio.equiv_trans integrated ?_
  exact SignedRatio.mul_congr (SignedRatio.equiv_refl _)
    (SignedRatio.equiv_trans (mul_neutral (expect_const (factor (2 : Fin 4)) 1))
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (SignedRatio.mul_one _)))

/-- A sign character factors when its two readouts use disjoint groups
of sources. Readouts may each involve several source coordinates. -/
theorem grouped_xor {S : ObservedSignature} (model : FiniteLatentSCM S)
    (owner : Fin model.latent.count → Fin 2)
    (left : FiniteProductGrouping.Block model.latent.Value owner 0 → Bool)
    (right : FiniteProductGrouping.Block model.latent.Value owner 1 → Bool) :
    signMean model.prior (fun draw => Bool.xor
        (left (FiniteProductGrouping.encode owner draw 0))
        (right (FiniteProductGrouping.encode owner draw 1))) ≈ₛ
      signMean model.prior (fun draw => left (FiniteProductGrouping.encode owner draw 0)) *ₛ
      signMean model.prior (fun draw => right (FiniteProductGrouping.encode owner draw 1)) := by
  let prior := FiniteProductGrouping.prior owner model.factor
  let factor := FiniteProductGrouping.factor owner model.factor
  have transport (test : Event (FiniteProductGrouping.GroupedAssignment model.latent.Value owner)) :
      signMean prior test ≈ₛ signMean model.prior (fun draw => test (FiniteProductGrouping.encode owner draw)) := by
    apply signed_congr
    have replay := FiniteProductGrouping.decoded_probVal owner model.factor model.prior model.product_law
      model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq
      (fun draw => test (FiniteProductGrouping.encode owner draw))
    exact QProb.equiv_trans (prior.probVal_congr _ _ (fun blocks =>
      congrArg test (FiniteProductGrouping.encode_decode owner blocks).symm)) replay
  let f : (i : Fin 2) → FiniteProductGrouping.Block model.latent.Value owner i → Int :=
    Fin.cases (fun x => characterSign (left x))
      (Fin.cases (fun y => characterSign (right y)) (fun i => Fin.elim0 i))
  have integrated := expect_rectangular 2 (FiniteProductGrouping.Block model.latent.Value owner) factor f
  change expect prior (fun draw => characterSign (right (draw 1)) *
    (characterSign (left (draw 0)) * 1)) ≈ₛ _ at integrated
  simp only [Int.mul_one] at integrated
  have separate := SignedRatio.equiv_trans integrated
    (SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (SignedRatio.mul_one _))
      (SignedRatio.mul_comm ..))
  have signXor := expect_sign prior (fun draw => Bool.xor (left (draw 0)) (right (draw 1)))
  simp only [characterSign_xor, Int.mul_comm] at signXor separate
  have signLeft := SignedRatio.equiv_trans
    (expect_sign (factor 0) left) (by
      apply signed_congr
      exact QProb.equiv_symm (FiniteProduct.record_coordinate_probVal_dependent 2 _ factor 0 left))
  have signRight := SignedRatio.equiv_trans
    (expect_sign (factor 1) right) (by
      apply signed_congr
      exact QProb.equiv_symm (FiniteProduct.record_coordinate_probVal_dependent 2 _ factor 1 right))
  exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (transport _))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm signXor)
      (SignedRatio.equiv_trans separate (SignedRatio.mul_congr
        (SignedRatio.equiv_trans signLeft (transport _))
        (SignedRatio.equiv_trans signRight (transport _)))))

end Thesis.Causality.Examples.OppositeBowPointIdentification
