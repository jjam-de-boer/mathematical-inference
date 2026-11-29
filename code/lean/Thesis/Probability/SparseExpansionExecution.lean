import Thesis.Probability.SparseExpansionBounds
import Thesis.Probability.CountedList

namespace Thesis.Probability.IntegerPolynomial
open BitStream

/-!
# Traversal and copy counts for sparse expansion

Each call produces the actual list it charges. In a product it traverses
the right expression for every emitted left term. It copies the left
factor suffix when multiplying two terms, then copies the resulting
monomial list when concatenating the rows. The bit-cost application uses
unit constants, for which all coefficient operations have fixed-size
operands by the existing coefficient invariant.
-/

private def multiplyCounted (left right : SparseMonomial V) : Counted (SparseMonomial V) :=
  let product := SignedBinary.encode (left.coefficient.decode * right.coefficient.decode)
  let factors := Counted.append left.factors right.factors
  ⟨⟨product, factors.value⟩, factors.visits + 8⟩

private theorem multiplyCounted_value (left right : SparseMonomial V) :
    (multiplyCounted left right).value = left.multiply right := by
  unfold multiplyCounted SparseMonomial.multiply
  simp only [Counted.append_value]

private theorem multiplyCounted_visits (left right : SparseMonomial V) :
    (multiplyCounted left right).visits = 2 * left.factors.length + 9 := by
  exact congrArg (· + 8) (Counted.append_visits ..)

def sparseTermsCounted : IntegerPolynomial V → Counted (List (SparseMonomial V))
  | .constant value => ⟨[⟨SignedBinary.encode value, []⟩], 6⟩
  | .variable node => ⟨[⟨⟨false, [true]⟩, [(node, [true])]⟩], 6⟩
  | .add a b =>
    let first := sparseTermsCounted a
    let second := sparseTermsCounted b
    let joined := Counted.append first.value second.value
    ⟨joined.value, first.visits + second.visits + joined.visits + 1⟩
  | .neg a =>
    let value := sparseTermsCounted a
    let flipped := Counted.map (fun term => ⟨term.negate, 1⟩) value.value
    ⟨flipped.value, value.visits + flipped.visits + 1⟩
  | .mul a b =>
    let first := sparseTermsCounted a
    let combined := Counted.flatMap (fun term =>
      let second := sparseTermsCounted b
      let row := Counted.map (multiplyCounted term) second.value
      ⟨row.value, second.visits + row.visits⟩) first.value
    ⟨combined.value, first.visits + combined.visits + 1⟩

theorem sparseTermsCounted_value (value : IntegerPolynomial V) : value.sparseTermsCounted.value = value.sparseTerms := by
  induction value with
  | constant => rfl
  | «variable» => rfl
  | add a b left right => simp only [sparseTermsCounted, sparseTerms, Counted.append_value, left, right]
  | neg a ih => simp only [sparseTermsCounted, sparseTerms, Counted.map_value, ih]
  | mul a b left right =>
    simp only [sparseTermsCounted, sparseTerms, Counted.flatMap_value, Counted.map_value,
      multiplyCounted_value, left, right]

private theorem expansion_terms_positive (value : IntegerPolynomial V) : 0 < value.expansionSize.terms := by
  induction value with
  | constant => exact Nat.zero_lt_succ 0
  | «variable» => exact Nat.zero_lt_succ 0
  | add a b ha hb =>
    change 0 < a.expansionSize.terms + b.expansionSize.terms
    omega
  | neg a ih => exact ih
  | mul a b left right => exact Nat.mul_pos left right

theorem sparseTermsCounted_visits (value : IntegerPolynomial V) :
    value.sparseTermsCounted.visits ≤ value.expansionSize.operations := by
  induction value with
  | constant => exact (by decide : 6 ≤ 12)
  | «variable» => exact (by decide : 6 ≤ 12)
  | add a b left right =>
    simp only [sparseTermsCounted, expansionSize, Counted.append_visits,
      sparseTermsCounted_value, sparseTerms_length]
    omega
  | neg a ih =>
    let flip := fun (term : SparseMonomial V) => (⟨term.negate, 1⟩ : Counted _)
    have mapped := Counted.map_visits flip a.sparseTermsCounted.value 1 (fun _ _ => Nat.le_refl _)
    rw [sparseTermsCounted_value, sparseTerms_length] at mapped
    change a.sparseTermsCounted.visits + (Counted.map flip a.sparseTermsCounted.value).visits + 1 ≤ _
    rw [sparseTermsCounted_value]
    simp only [expansionSize]
    omega
  | mul a b left right =>
    let row (term : SparseMonomial V) : Counted (List (SparseMonomial V)) :=
      let second := b.sparseTermsCounted
      let products := Counted.map (multiplyCounted term) second.value
      ⟨products.value, second.visits + products.visits⟩
    let limit := b.expansionSize.operations + b.expansionSize.terms *
      (24 + 4 * (a.expansionSize.degree + b.expansionSize.degree))
    have rows : (Counted.flatMap row a.sparseTermsCounted.value).visits ≤ 1 + a.expansionSize.terms * limit := by
      have combined := Counted.flatMap_visits row a.sparseTermsCounted.value limit (by
        intro term present
        rw [sparseTermsCounted_value] at present
        have fields := (sparseTerms_factors a term present).1
        have products := Counted.map_visits (multiplyCounted term) b.sparseTermsCounted.value
          (2 * a.expansionSize.degree + 9) (fun factor _ => by rw [multiplyCounted_visits]; omega)
        rw [sparseTermsCounted_value, sparseTerms_length] at products
        have outputLength : (row term).value.length = b.expansionSize.terms := by
          show (Counted.map (multiplyCounted term) b.sparseTermsCounted.value).value.length = _
          rw [Counted.map_value, List.length_map, sparseTermsCounted_value, sparseTerms_length]
        have atLeastOne := expansion_terms_positive b
        have padding : 4 ≤ b.expansionSize.terms * 4 := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right 4 atLeastOne
        have advance : b.expansionSize.terms * ((2 * a.expansionSize.degree + 9 + 2) + 2 + 4) ≤
            b.expansionSize.terms * (24 + 4 * (a.expansionSize.degree + b.expansionSize.degree)) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [outputLength]
        change b.sparseTermsCounted.visits + (Counted.map (multiplyCounted term) b.sparseTermsCounted.value).visits +
          2 * b.expansionSize.terms + 3 ≤ limit
        unfold limit
        rw [sparseTermsCounted_value]
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm b.expansionSize.terms 2] at advance
        omega)
      rw [sparseTermsCounted_value, sparseTerms_length] at combined
      rwa [sparseTermsCounted_value]
    change a.sparseTermsCounted.visits + (Counted.flatMap row a.sparseTermsCounted.value).visits + 1 ≤
      4 + a.expansionSize.operations + a.expansionSize.terms * limit
    omega

end Thesis.Probability.IntegerPolynomial
