import Thesis.Probability.FiniteDenominatorClearing
import Thesis.Probability.IntegerPolynomialSolvability
import Thesis.Probability.RationalPolynomial

namespace Thesis.Probability.RationalPolynomial

/-!
# Clear the coefficient denominators of a rational polynomial

Clear the entire list of coefficients with one positive integer. The
monomial powers and the rational input variables are unchanged. The
output is an integer expression whose value is the original polynomial
times that integer. This preserves both zero and nonzero evaluations.
-/

private def powerExpression {V : Type} (value : IntegerPolynomial V) : Nat → IntegerPolynomial V
  | 0 => .constant 1
  | n + 1 => .mul value (powerExpression value n)

private theorem evaluate_powerExpression {V : Type} (value : IntegerPolynomial V)
    (n : Nat) (valuation : V → SignedRatio) :
    (powerExpression value n).evaluate valuation = RationalMonomial.power (value.evaluate valuation) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [powerExpression, IntegerPolynomial.evaluate, RationalMonomial.power, ih]

private def productExpression {V : Type} :
    (n : Nat) → (Fin n → IntegerPolynomial V) → IntegerPolynomial V
  | 0, _ => .constant 1
  | n + 1, entries => .mul (entries (Fin.last n)) (productExpression n (fun i => entries i.castSucc))

private theorem evaluate_productExpression {V : Type} (n : Nat) (entries : Fin n → IntegerPolynomial V)
    (valuation : V → SignedRatio) :
    (productExpression n entries).evaluate valuation =
      RationalMonomial.product n (fun index => (entries index).evaluate valuation) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [productExpression, IntegerPolynomial.evaluate, RationalMonomial.product, ih]

private def monomialExpression (powers : RationalMonomial.Powers variables) : IntegerPolynomial (Fin variables) :=
  productExpression variables fun i => powerExpression (.variable i) (powers i)

private theorem evaluate_monomialExpression (powers : RationalMonomial.Powers variables)
    (values : Fin variables → SignedRatio) :
    (monomialExpression powers).evaluate values = RationalMonomial.evaluate powers values := by
  simp only [monomialExpression, evaluate_productExpression, evaluate_powerExpression,
    IntegerPolynomial.evaluate, RationalMonomial.evaluate]

private def coefficients (polynomial : Polynomial variables) (i : Fin polynomial.length) : SignedRatio :=
  (polynomial.get i).coefficient

private def scaledTerms (polynomial : Polynomial variables)
    (cleared : FiniteDenominatorClearing.Cleared (coefficients polynomial)) : List (IntegerPolynomial (Fin variables)) :=
  List.ofFn (fun i => .mul (.constant (cleared.numerator i)) (monomialExpression (polynomial.get i).powers))

private theorem evaluate_scaledTerm (polynomial : Polynomial variables)
    (cleared : FiniteDenominatorClearing.Cleared (coefficients polynomial))
    (i : Fin polynomial.length) (values : Fin variables → SignedRatio) :
    ((IntegerPolynomial.mul (.constant (cleared.numerator i))
      (monomialExpression (polynomial.get i).powers)).evaluate values).Equiv
      (SignedRatio.mul ⟨cleared.denominator, 1, Nat.zero_lt_one⟩ ((polynomial.get i).evaluate values)) := by
  rw [IntegerPolynomial.evaluate, evaluate_monomialExpression]
  let scale : SignedRatio := ⟨cleared.denominator, 1, Nat.zero_lt_one⟩
  have coefficient : (SignedRatio.mul scale (coefficients polynomial i)).Equiv
      ⟨cleared.numerator i, 1, Nat.zero_lt_one⟩ := by
    have h := cleared.represents i
    change (cleared.denominator : Int) * (coefficients polynomial i).num * 1 =
      cleared.numerator i * ((1 * (coefficients polynomial i).den : Nat) : Int)
    rw [Int.mul_one, Nat.one_mul]
    exact (Int.mul_comm _ _).trans (SignedRatio.equiv_symm h)
  exact SignedRatio.equiv_trans
    (SignedRatio.mul_congr (SignedRatio.equiv_symm coefficient) (SignedRatio.equiv_refl _))
    (SignedRatio.mul_assoc _ _ _)

private theorem multiply_sum (scale : SignedRatio) (values : List SignedRatio) :
    (SignedRatio.listSum (values.map (SignedRatio.mul scale))).Equiv (scale.mul (SignedRatio.listSum values)) := by
  induction values with
  | nil => exact SignedRatio.equiv_symm (SignedRatio.mul_zero _)
  | cons value rest ih =>
    exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _) ih)
      (SignedRatio.equiv_symm (SignedRatio.mul_add scale value (SignedRatio.listSum rest)))

structure Cleared (input : Polynomial variables) where
  denominator : Nat
  positive : 0 < denominator
  expression : IntegerPolynomial (Fin variables)
  exact_value : ∀ values, (expression.evaluate values).Equiv
    (SignedRatio.mul ⟨denominator, 1, Nat.zero_lt_one⟩ (evaluate input values))

/-- Construct the scaled integer polynomial and its evaluation certificate. -/
def clear (input : Polynomial variables) : Cleared input := by
  let cleared := FiniteDenominatorClearing.clear (coefficients input)
  refine ⟨cleared.denominator, cleared.positive, IntegerPolynomial.sum (scaledTerms input cleared), ?_⟩
  intro values
  rw [IntegerPolynomial.evaluate_sum]
  let scale : SignedRatio := ⟨cleared.denominator, 1, Nat.zero_lt_one⟩
  have same := SignedRatio.listSum_map_congr (List.finRange input.length)
    (fun i => (IntegerPolynomial.mul (.constant (cleared.numerator i))
      (monomialExpression (input.get i).powers)).evaluate values)
    (fun i => scale.mul ((input.get i).evaluate values))
    (fun i => evaluate_scaledTerm input cleared i values)
  have indexTerms : List.ofFn (fun i : Fin input.length => input.get i) = input := list_ofFn_get input
  have scaled := congrArg (fun terms : List (Term variables) =>
    (terms.map fun term => term.evaluate values).map (SignedRatio.mul scale)) indexTerms
  simp only [List.map_ofFn, Function.comp_def] at scaled
  simp only [List.finRange, List.map_ofFn, Function.comp_def] at same
  rw [scaled] at same
  rw [scaledTerms, List.map_ofFn]
  exact SignedRatio.equiv_trans same (multiply_sum scale (input.map fun term => term.evaluate values))

theorem Cleared.zero_iff {input : Polynomial variables} (cleared : Cleared input)
    (values : Fin variables → SignedRatio) :
    (cleared.expression.evaluate values).Equiv .zero ↔ (evaluate input values).Equiv .zero := by
  constructor
  · intro vanished
    have scaled := SignedRatio.equiv_trans (SignedRatio.equiv_symm (cleared.exact_value values)) vanished
    have product := (SignedRatio.equiv_zero_iff _).mp scaled
    change (cleared.denominator : Int) * (evaluate input values).num = 0 at product
    have nonzero := Int.ne_of_gt (Int.natCast_pos.mpr cleared.positive)
    exact (SignedRatio.equiv_zero_iff _).mpr ((Int.mul_eq_zero.mp product).resolve_left nonzero)
  · intro vanished
    exact SignedRatio.equiv_trans (cleared.exact_value values)
      (SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _) vanished) (SignedRatio.mul_zero _))

end Thesis.Probability.RationalPolynomial
