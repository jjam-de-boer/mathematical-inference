import Thesis.Probability.IntegerPolynomialSolvability
import Thesis.Probability.FiniteBinaryEncoding

namespace Thesis.Probability
open FiniteBinaryEncoding

/-!
# Sparse polynomial input with signed binary coefficients

An exponent or magnitude is an explicit list of low-to-high bits. The
variable names index an explicitly supplied finite alphabet. A monomial
stores only its factors, and a polynomial stores only its terms. Repeated
terms and repeated factors are allowed so that a compiler can emit local
summands directly. Their meaning is ordinary addition and multiplication,
including at zero coefficients or exponents. The semantic expression
below connects the encoding to `RationalZeroProblem`; reductions can
consume the bits directly without expanding that expression as a tree.
-/

abbrev BinaryNatural := List Bool

namespace BinaryNatural

def decode : BinaryNatural → Nat
  | [] => 0
  | bit :: tail => bit.toNat + 2 * decode tail

/-- Binary expansion consumes one low bit at a time. Zero uses the empty
list, so the representation also describes zero without a special digit. -/
def encode (value : Nat) : BinaryNatural :=
  if positive : 0 < value then (value % 2 == 1) :: encode (value / 2) else []
termination_by value
decreasing_by exact Nat.div_lt_self positive (by decide)

@[simp] theorem encode_zero : encode 0 = [] := by
  rw [encode]
  rfl

@[simp] theorem encode_one : encode 1 = [true] := by
  rw [encode]
  change true :: encode 0 = [true]
  rw [encode_zero]

theorem decode_encode (value : Nat) : decode (encode value) = value := by
  rw [encode]
  split
  · rename_i positive
    rw [decode, decode_encode (value / 2)]
    have bit : (value % 2 == 1).toNat = value % 2 := by
      by_cases odd : value % 2 = 1
      · simp only [odd]; rfl
      · have even : value % 2 = 0 := by omega
        simp only [even]; rfl
    rw [bit]
    exact Nat.mod_add_div _ _
  · simp only [decode]
    omega
termination_by value
decreasing_by exact Nat.div_lt_self (by assumption) (by decide)

/-- Horner's rule on the exponent. The same recursive result appears twice
in the expression's square. The efficient reduction shares it by a gate
name. This expression serves only to specify polynomial semantics. -/
def power (base : IntegerPolynomial V) : BinaryNatural → IntegerPolynomial V
  | [] => .constant 1
  | bit :: tail =>
    let half := power base tail
    if bit then .mul base (.mul half half) else .mul half half

end BinaryNatural

structure SignedBinary where
  negative : Bool
  magnitude : BinaryNatural
  deriving DecidableEq

def SignedBinary.decode (value : SignedBinary) : Int :=
  if value.negative then -(value.magnitude.decode : Int) else value.magnitude.decode

def SignedBinary.encode : Int → SignedBinary
  | .ofNat n => ⟨false, BinaryNatural.encode n⟩
  | .negSucc n => ⟨true, BinaryNatural.encode (n + 1)⟩

theorem SignedBinary.decode_encode (value : Int) : (SignedBinary.encode value).decode = value := by
  cases value <;> simp [SignedBinary.encode, SignedBinary.decode, BinaryNatural.decode_encode] <;> omega

structure SparseMonomial (V : Type) where
  coefficient : SignedBinary
  factors : List (V × BinaryNatural)

namespace SparseMonomial

def factorProduct : List (V × BinaryNatural) → IntegerPolynomial V
  | [] => .constant 1
  | (name, bits) :: rest => .mul (bits.power (.variable name)) (factorProduct rest)

def expression (term : SparseMonomial V) : IntegerPolynomial V :=
  .mul (.constant term.coefficient.decode) (factorProduct term.factors)

def multiply (first second : SparseMonomial V) : SparseMonomial V :=
  ⟨SignedBinary.encode (first.coefficient.decode * second.coefficient.decode), first.factors ++ second.factors⟩

def negate (term : SparseMonomial V) : SparseMonomial V :=
  ⟨⟨!term.coefficient.negative, term.coefficient.magnitude⟩, term.factors⟩

/-- Bit length with a delimiter for each list cell and terminator, using a
fixed width for identifiers in the declared variable alphabet. -/
def bitLength (indexWidth : Nat) (term : SparseMonomial V) : Nat :=
  3 + 2 * term.coefficient.magnitude.length +
    (term.factors.map fun factor => indexWidth + 2 * factor.2.length + 2).sum

/-- Signed coefficient, followed by a delimited list of name/exponent
pairs. The delimiters on the coefficient and the exponents retain their
explicit lengths, including a zero exponent. -/
def encode {count : Nat} (term : SparseMonomial (Fin count)) : List Bool :=
  term.coefficient.negative :: (sequence List.singleton term.coefficient.magnitude ++
    sequence (fun (nameIndex, exponent) => name nameIndex ++ sequence List.singleton exponent) term.factors)

private theorem sum_double (bits : List Bool) :
    (bits.map fun bit => 1 + (List.singleton bit).length).sum = 2 * bits.length := by
  induction bits with
  | nil => rfl
  | cons bit rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    change 1 + 1 + 2 * rest.length = 2 * (rest.length + 1)
    omega

theorem encode_length {count : Nat} (term : SparseMonomial (Fin count)) :
    term.encode.length = term.bitLength (nameWidth count) := by
  simp only [encode, bitLength, List.length_cons, List.length_append, sequence_length, sum_double, name_length]
  have costs : (fun factor : Fin count × BinaryNatural => 1 + (nameWidth count + (1 + 2 * factor.2.length))) =
      fun factor => nameWidth count + 2 * factor.2.length + 2 := by funext _; omega
  rw [costs]
  omega

end SparseMonomial

structure SparseZeroProblem where
  count : Nat
  terms : List (SparseMonomial (Fin count))

/-- The alphabet has one declaration per variable, so an unused variable
cannot require constructing a long list from an implicitly binary count.
Names use at least one bit. Coefficients and exponents have explicit bits. -/
def SparseZeroProblem.bitLength (problem : SparseZeroProblem) : Nat :=
  problem.count + 2 + (problem.terms.map fun term => 1 + term.bitLength (nameWidth problem.count)).sum

def SparseZeroProblem.encode (problem : SparseZeroProblem) : List Bool :=
  List.replicate problem.count true ++ false :: sequence SparseMonomial.encode problem.terms

theorem SparseZeroProblem.encode_length (problem : SparseZeroProblem) : problem.encode.length = problem.bitLength := by
  simp only [encode, List.length_append, List.length_replicate, List.length_cons, sequence_length,
    SparseMonomial.encode_length, bitLength]
  omega

def SparseZeroProblem.expression (problem : SparseZeroProblem) : RationalZeroProblem :=
  ⟨problem.count, IntegerPolynomial.sum (problem.terms.map SparseMonomial.expression)⟩

def SparseZeroProblem.Solvable (problem : SparseZeroProblem) : Prop := problem.expression.Solvable

namespace SparseMonomial
open SignedRatio

private theorem evaluate_factors_append (left right : List (V × BinaryNatural)) (values : V → SignedRatio) :
    ((factorProduct (left ++ right)).evaluate values).Equiv
      (((factorProduct left).evaluate values).mul ((factorProduct right).evaluate values)) := by
  induction left with
  | nil => exact equiv_symm (one_mul _)
  | cons factor rest ih =>
    exact equiv_trans (mul_congr (equiv_refl _) ih) (equiv_symm (mul_assoc _ _ _))

theorem evaluate_multiply (first second : SparseMonomial V) (values : V → SignedRatio) :
    ((first.multiply second).expression.evaluate values).Equiv
      ((first.expression.evaluate values).mul (second.expression.evaluate values)) := by
  unfold multiply expression
  simp only [SignedBinary.decode_encode, IntegerPolynomial.evaluate]
  apply equiv_trans (mul_congr _ (evaluate_factors_append _ _ _)) (mul_interchange _ _ _ _)
  simp [SignedRatio.Equiv, SignedRatio.mul]

theorem evaluate_negate (term : SparseMonomial V) (values : V → SignedRatio) :
    ((term.negate).expression.evaluate values).Equiv (term.expression.evaluate values).neg := by
  have coefficient : term.negate.coefficient.decode = -term.coefficient.decode := by
    obtain ⟨⟨sign, bits⟩, factors⟩ := term
    cases sign <;> simp [negate, SignedBinary.decode]
  unfold expression
  simp only [coefficient, IntegerPolynomial.evaluate]
  exact neg_mul ⟨term.coefficient.decode, 1, by decide⟩ ((factorProduct term.factors).evaluate values)

end SparseMonomial

namespace IntegerPolynomial
open SignedRatio

/-- Expand an expression as a sum of monomials. Translation of causal ties
uses this operation on one squared residual at a time. No intermediate
expression in that translation contains two distinct residuals, so this
expansion does not distribute an unbounded product of sums. -/
def sparseTerms : IntegerPolynomial V → List (SparseMonomial V)
  | .constant value => [⟨SignedBinary.encode value, []⟩]
  | .variable index => [⟨⟨false, [true]⟩, [(index, [true])]⟩]
  | .add left right => left.sparseTerms ++ right.sparseTerms
  | .neg value => value.sparseTerms.map SparseMonomial.negate
  | .mul left right => left.sparseTerms.flatMap fun a => right.sparseTerms.map a.multiply

private theorem listSum_neg (values : List SignedRatio) :
    (listSum (values.map SignedRatio.neg)).Equiv (listSum values).neg := by
  induction values with
  | nil => rfl
  | cons first rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (equiv_symm (neg_add _ _))

private def evalTerms (terms : List (SparseMonomial V)) (values : V → SignedRatio) : SignedRatio :=
  listSum (terms.map fun term => term.expression.evaluate values)

private theorem evalTerms_cross (first second : List (SparseMonomial V)) (values : V → SignedRatio) :
    (evalTerms (first.flatMap fun a => second.map a.multiply) values).Equiv
      ((evalTerms first values).mul (evalTerms second values)) := by
  have row (a : SparseMonomial V) : (evalTerms (second.map a.multiply) values).Equiv
      ((a.expression.evaluate values).mul (evalTerms second values)) := by
    simp only [evalTerms, List.map_map, Function.comp_def]
    refine equiv_trans (listSum_map_congr second _ _ (fun b => SparseMonomial.evaluate_multiply a b values)) ?_
    exact equiv_symm (by
      simpa only [List.map_map, Function.comp_def] using
        (mul_listSum (a.expression.evaluate values) (second.map fun b => b.expression.evaluate values)))
  induction first with
  | nil => exact equiv_symm (zero_mul _)
  | cons a rest ih =>
    simp only [List.flatMap_cons, evalTerms, List.map_append, List.map_cons, listSum] at *
    exact equiv_trans (listSum_append _ _) (equiv_trans (add_congr (row a) ih) (equiv_symm (add_mul _ _ _)))

theorem evaluate_sparseTerms (polynomial : IntegerPolynomial V) (values : V → SignedRatio) :
    (evalTerms polynomial.sparseTerms values).Equiv (polynomial.evaluate values) := by
  induction polynomial with
  | constant value =>
    exact equiv_trans (add_zero _) (by
      simp only [SparseMonomial.expression, SparseMonomial.factorProduct, SignedBinary.decode_encode, evaluate]
      exact mul_one _)
  | «variable» index =>
    refine equiv_trans (add_zero _) ?_
    change (one.mul (((values index).mul (one.mul one)).mul one)).Equiv (values index)
    exact equiv_trans (one_mul _) (equiv_trans (mul_one _)
      (equiv_trans (mul_congr (equiv_refl _) (one_mul _)) (mul_one _)))
  | add left right ihLeft ihRight =>
    simp only [sparseTerms, evalTerms, List.map_append, evaluate]
    exact equiv_trans (listSum_append _ _) (add_congr ihLeft ihRight)
  | neg value ih =>
    simp only [sparseTerms, evalTerms, List.map_map, Function.comp_def, evaluate]
    refine equiv_trans (listSum_map_congr _ _ _ (fun term => term.evaluate_negate values)) ?_
    have pulled := listSum_neg (value.sparseTerms.map fun term => term.expression.evaluate values)
    simp only [List.map_map, Function.comp_def] at pulled
    exact equiv_trans pulled (neg_congr ih)
  | mul left right ihLeft ihRight =>
    exact equiv_trans (evalTerms_cross _ _ _) (mul_congr ihLeft ihRight)

theorem evaluate_sparseResiduals (residuals : List (IntegerPolynomial V)) (values : V → SignedRatio) :
    ((IntegerPolynomial.sum ((residuals.flatMap fun fragment => fragment.sparseTerms).map
      SparseMonomial.expression)).evaluate values).Equiv ((IntegerPolynomial.sum residuals).evaluate values) := by
  induction residuals with
  | nil => rfl
  | cons residual rest ih =>
    simp only [List.flatMap_cons, List.map_append, evaluate_sum, List.map_cons, listSum]
    refine equiv_trans (listSum_append _ _) (add_congr ?_ ?_)
    · simpa only [evalTerms, List.map_map, Function.comp_def] using (evaluate_sparseTerms residual values)
    · simpa only [evaluate_sum] using ih

end IntegerPolynomial

end Thesis.Probability
