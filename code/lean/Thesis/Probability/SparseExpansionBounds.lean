import Thesis.Probability.SparseIntegerPolynomial

namespace Thesis.Probability.IntegerPolynomial

/-!
# Structural bounds for emitting small sparse fragments

Expansion costs are charged at each recursive call. In a product the
right expansion is charged once per term on the left, even if an evaluator
reuses it. Each term multiplication copies its factor list and multiplies
two coefficients. The causal compiler only uses coefficients of magnitude
at most one, so the latter operation has constant bit cost. Binary names
are retained as names throughout expansion and are serialized afterward.
-/

structure ExpansionSize where
  terms : Nat
  degree : Nat
  operations : Nat

def expansionSize : IntegerPolynomial V → ExpansionSize
  | .constant _ => ⟨1, 0, 12⟩
  | .variable _ => ⟨1, 1, 12⟩
  | .add first second =>
    let a := expansionSize first
    let b := expansionSize second
    ⟨a.terms + b.terms, max a.degree b.degree, 4 + a.operations + b.operations + 4 * a.terms⟩
  | .mul first second =>
    let a := expansionSize first
    let b := expansionSize second
    ⟨a.terms * b.terms, a.degree + b.degree,
      4 + a.operations + a.terms * (b.operations + b.terms * (24 + 4 * (a.degree + b.degree)))⟩
  | .neg value =>
    let a := expansionSize value
    ⟨a.terms, a.degree, 4 + a.operations + 4 * a.terms⟩

theorem sparseTerms_length (value : IntegerPolynomial V) : value.sparseTerms.length = value.expansionSize.terms := by
  have crossLength (a b : List (SparseMonomial V)) :
      (a.flatMap fun first => b.map first.multiply).length = a.length * b.length := by
    induction a with
    | nil => simp
    | cons term rest ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  induction value with
  | constant => rfl
  | «variable» => rfl
  | add a b ih₁ ih₂ => simp [sparseTerms, expansionSize, ih₁, ih₂]
  | mul a b ih₁ ih₂ => simp [sparseTerms, expansionSize, crossLength, ih₁, ih₂]
  | neg a ih => simp [sparseTerms, expansionSize, ih]

/-- Also retain the factor encoding invariant. Repeated variables, rather
than a newly constructed large exponent, represent powers in the forward
translation. -/
theorem sparseTerms_factors (value : IntegerPolynomial V) (term : SparseMonomial V)
    (member : term ∈ value.sparseTerms) : term.factors.length ≤ value.expansionSize.degree ∧
      ∀ factor ∈ term.factors, factor.2 = [true] := by
  induction value generalizing term with
  | constant value =>
    simp only [sparseTerms, List.mem_singleton] at member
    cases member
    exact ⟨Nat.le_refl _, by simp⟩
  | «variable» index =>
    simp only [sparseTerms, List.mem_singleton] at member
    cases member
    exact ⟨Nat.le_refl _, by simp⟩
  | add a b ih₁ ih₂ =>
    rcases List.mem_append.mp member with member | member
    · have h := ih₁ _ member
      exact ⟨Nat.le_trans h.1 (Nat.le_max_left ..), h.2⟩
    · have h := ih₂ _ member
      exact ⟨Nat.le_trans h.1 (Nat.le_max_right ..), h.2⟩
  | mul a b ih₁ ih₂ =>
    obtain ⟨left, memLeft, found⟩ := List.mem_flatMap.mp member
    obtain ⟨right, memRight, rfl⟩ := List.mem_map.mp found
    have h₁ := ih₁ _ memLeft
    have h₂ := ih₂ _ memRight
    exact ⟨by simpa only [SparseMonomial.multiply, List.length_append, expansionSize] using Nat.add_le_add h₁.1 h₂.1,
      fun factor mem => (List.mem_append.mp mem).elim (h₁.2 factor) (h₂.2 factor)⟩
  | neg a ih =>
    obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp member
    exact ih source sourceMem

def UnitConstants : IntegerPolynomial V → Prop
  | .constant value => value.natAbs ≤ 1
  | .variable _ => True
  | .add a b | .mul a b => UnitConstants a ∧ UnitConstants b
  | .neg a => UnitConstants a

private theorem encoded_magnitude_small (value : Int) (bounded : value.natAbs ≤ 1) :
    (SignedBinary.encode value).magnitude.length ≤ 1 := by
  have cases : value = 0 ∨ value = 1 ∨ value = -1 := by omega
  rcases cases with rfl | rfl | rfl
  · simp [SignedBinary.encode]
  · simp [SignedBinary.encode]
  · change (BinaryNatural.encode 1).length ≤ 1
    simp

private theorem decoded_magnitude_small (bits : SignedBinary) (bounded : bits.magnitude.length ≤ 1) :
    bits.decode.natAbs ≤ 1 := by
  obtain ⟨negative, bits⟩ := bits
  cases bits with
  | nil => cases negative <;> decide
  | cons bit rest =>
    have empty : rest = [] := by simpa using bounded
    subst rest
    cases negative <;> cases bit <;> decide

theorem sparseTerms_coefficient (value : IntegerPolynomial V) (bounded : value.UnitConstants)
    (term : SparseMonomial V) (member : term ∈ value.sparseTerms) : term.coefficient.magnitude.length ≤ 1 := by
  induction value generalizing term with
  | constant coefficient =>
    simp only [sparseTerms, List.mem_singleton] at member
    cases member
    exact encoded_magnitude_small _ bounded
  | «variable» index =>
    simp only [sparseTerms, List.mem_singleton] at member
    cases member
    exact Nat.le_refl 1
  | add a b ih₁ ih₂ =>
    rcases List.mem_append.mp member with member | member
    · exact ih₁ bounded.1 _ member
    · exact ih₂ bounded.2 _ member
  | mul a b ih₁ ih₂ =>
    obtain ⟨left, memLeft, found⟩ := List.mem_flatMap.mp member
    obtain ⟨right, memRight, rfl⟩ := List.mem_map.mp found
    apply encoded_magnitude_small
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (decoded_magnitude_small _ (ih₁ bounded.1 _ memLeft))
      (decoded_magnitude_small _ (ih₂ bounded.2 _ memRight))
  | neg a ih =>
    obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp member
    exact ih bounded source sourceMem

theorem sparseTerms_bits (value : IntegerPolynomial V) (bounded : value.UnitConstants)
    (term : SparseMonomial V) (member : term ∈ value.sparseTerms) (nameWidth : Nat) :
    term.bitLength nameWidth ≤ 5 + value.expansionSize.degree * (nameWidth + 4) := by
  have h := sparseTerms_factors value term member
  have coeff := sparseTerms_coefficient value bounded term member
  have sum : ∀ (factors : List (V × BinaryNatural)), (∀ factor ∈ factors, factor.2 = [true]) →
      (factors.map fun factor => nameWidth + 2 * factor.2.length + 2).sum = factors.length * (nameWidth + 4) := by
    intro factors valid
    induction factors with
    | nil => simp
    | cons factor rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, valid factor List.mem_cons_self,
        List.length_nil, ih (fun f mem => valid f (List.mem_cons_of_mem _ mem)), Nat.add_mul, Nat.one_mul]
      omega
  unfold SparseMonomial.bitLength
  rw [sum _ h.2]
  have degree := Nat.mul_le_mul_right (nameWidth + 4) h.1
  omega

end Thesis.Probability.IntegerPolynomial
