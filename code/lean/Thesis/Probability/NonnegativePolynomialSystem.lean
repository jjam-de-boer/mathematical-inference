import Thesis.Probability.IntegerPolynomialSolvability
import Thesis.Probability.FiniteFunctionTables
import Thesis.Probability.FourSquares

namespace Thesis.Probability

/-!
# Encode nonnegative rational polynomial systems as one zero problem

The first variables are the original rational inputs. Four square witnesses
per input express nonnegativity, including zero. A reciprocal witness for
each required nonzero polynomial expresses its nonvanishing. The sum of
squared residuals combines all equations without allowing cancellation.

The translation preserves actual witnesses in both directions. The added
variables range over the rationals with no denominator bound.
-/

structure NonnegativePolynomialSystem (variables : Nat) where
  equations : List (IntegerPolynomial (Fin variables))
  nonzeros : List (IntegerPolynomial (Fin variables))

namespace NonnegativePolynomialSystem

variable {variables : Nat}

def Satisfies (system : NonnegativePolynomialSystem variables) (values : Fin variables → SignedRatio) : Prop :=
  (∀ index, (values index).Nonnegative) ∧
  (∀ equation ∈ system.equations, (equation.evaluate values).Equiv .zero) ∧
  (∀ polynomial ∈ system.nonzeros, ¬ (polynomial.evaluate values).Equiv .zero)

private def squareSum (roots : Fin 4 → SignedRatio) : SignedRatio :=
  SignedRatio.listSum ((List.finRange 4).map fun i => (roots i).mul (roots i))

private theorem squareSum_nonnegative (roots : Fin 4 → SignedRatio) :
    (squareSum roots).Nonnegative :=
  (IntegerPolynomial.sumSquares_nonnegative ((List.finRange 4).map IntegerPolynomial.variable) roots)

private theorem exists_squareSum (value : SignedRatio) (nonnegative : value.Nonnegative) :
    ∃ roots : Fin 4 → SignedRatio, (squareSum roots).Equiv value := by
  obtain ⟨a, b, c, d, squares⟩ := FourSquareNorm.exists_natural_squares (value.num.toNat * value.den)
  let quotient (n : Nat) : SignedRatio := ⟨n, value.den, value.den_pos⟩
  let roots (i : Fin 4) : SignedRatio := [quotient a, quotient b, quotient c, quotient d][i.val]
  refine ⟨roots, ?_⟩
  let numerators : List Int := [((a*a : Nat) : Int), ((b*b : Nat) : Int), ((c*c : Nat) : Int), ((d*d : Nat) : Int)]
  have aligned : (List.finRange 4).map (fun i => (roots i).mul (roots i)) =
      numerators.map (fun num => ⟨num, value.den*value.den, Nat.mul_pos value.den_pos value.den_pos⟩) := rfl
  unfold squareSum
  rw [aligned]
  apply SignedRatio.equiv_trans (SignedRatio.listSum_mk_same_den _ _ numerators)
  have total := congrArg (fun n : Nat => (n : Int)) squares
  change numerators.sum * (value.den : Int) = value.num * (value.den * value.den : Nat)
  dsimp [numerators]
  simp only [Int.add_zero, Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg nonnegative] at total ⊢
  rw [← Int.add_assoc, ← Int.add_assoc, total, Int.mul_assoc]

private theorem finite_witnesses {W : Type} {count : Nat} {p : Fin count → W → Prop}
    (pointwise : ∀ i, ∃ witness, p i witness) : ∃ witnesses : Fin count → W, ∀ i, p i (witnesses i) := by
  induction count with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ count ih =>
    obtain ⟨first, firstFits⟩ := pointwise 0
    obtain ⟨rest, restFits⟩ := ih (p := fun i => p i.succ) (fun i => pointwise i.succ)
    exact ⟨Fin.cases first rest, fun i => Fin.cases firstFits (fun j => restFits j) i⟩

private theorem inverse_exists (value : SignedRatio) (nonzero : ¬ value.Equiv .zero) :
    ∃ inverse : SignedRatio, (value.mul inverse).Equiv .one := by
  have notZero : value.num ≠ 0 := fun h => nonzero ((SignedRatio.equiv_zero_iff _).mpr h)
  rcases Int.lt_trichotomy value.num 0 with negative | zero | positive
  · have gt : 0 < -value.num := Int.neg_pos.mpr negative
    have inverseDen : 0 < (-value.num).toNat := by omega
    refine ⟨⟨-(value.den : Int), (-value.num).toNat, inverseDen⟩, ?_⟩
    change value.num * (-(value.den : Int)) * 1 = 1 * ((value.den * (-value.num).toNat : Nat) : Int)
    rw [Int.mul_one, Int.one_mul, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt gt),
      Int.mul_neg, Int.mul_neg, Int.mul_comm (value.den : Int) value.num]
  · exact False.elim (notZero zero)
  · refine ⟨⟨value.den, value.num.toNat, by omega⟩, ?_⟩
    change value.num * (value.den : Int) * 1 = 1 * ((value.den * value.num.toNat : Nat) : Int)
    rw [Int.mul_one, Int.one_mul, Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt positive), Int.mul_comm]

private theorem nonzero_of_inverse {value inverse : SignedRatio}
    (unit : (value.mul inverse).Equiv .one) : ¬ value.Equiv .zero := by
  intro zero
  have numZero := (SignedRatio.equiv_zero_iff _).mp zero
  change value.num * inverse.num * 1 = 1 * ((value.den * inverse.den : Nat) : Int) at unit
  rw [numZero, Int.zero_mul, Int.zero_mul, Int.one_mul] at unit
  exact Nat.ne_of_gt (Nat.mul_pos value.den_pos inverse.den_pos) (Int.ofNat_inj.mp unit.symm)

private def rootCodes (variables : Nat) := (FiniteWitness.fin variables).product (FiniteWitness.fin 4)

variable (system : NonnegativePolynomialSystem variables)

private def variableCount : Nat := variables + ((rootCodes variables).card + system.nonzeros.length)

private def inputIndex (i : Fin variables) : Fin system.variableCount :=
  i.castAdd ((rootCodes variables).card + system.nonzeros.length)

private def squareIndex (i : Fin variables) (s : Fin 4) : Fin system.variableCount :=
  (((rootCodes variables).encode (i, s)).castAdd system.nonzeros.length).natAdd variables

private def inverseIndex (i : Fin system.nonzeros.length) : Fin system.variableCount :=
  (i.natAdd (rootCodes variables).card).natAdd variables

/-- Read the original rational coordinates from an extended valuation. -/
def readInputs (valuation : Fin system.variableCount → SignedRatio) : Fin variables → SignedRatio :=
  valuation ∘ system.inputIndex

private def extend (values : Fin variables → SignedRatio) (roots : Fin variables → Fin 4 → SignedRatio)
    (inverses : Fin system.nonzeros.length → SignedRatio) : Fin system.variableCount → SignedRatio :=
  Fin.addCases values (Fin.addCases
    (fun code => roots ((rootCodes variables).decode code).1 ((rootCodes variables).decode code).2) inverses)

private theorem extend_input (values : Fin variables → SignedRatio) (roots : Fin variables → Fin 4 → SignedRatio)
    (inverses : Fin system.nonzeros.length → SignedRatio) :
    system.readInputs (system.extend values roots inverses) = values := by
  funext i
  simp only [readInputs, Function.comp_def, extend, inputIndex, Fin.addCases_left]

private theorem extend_square (values : Fin variables → SignedRatio) (roots : Fin variables → Fin 4 → SignedRatio)
    (inverses : Fin system.nonzeros.length → SignedRatio) (i : Fin variables) (s : Fin 4) :
    system.extend values roots inverses (system.squareIndex i s) = roots i s := by
  simp only [extend, squareIndex, Fin.addCases_right, Fin.addCases_left, (rootCodes variables).decode_encode]

private theorem extend_inverse (values : Fin variables → SignedRatio) (roots : Fin variables → Fin 4 → SignedRatio)
    (inverses : Fin system.nonzeros.length → SignedRatio) (i : Fin system.nonzeros.length) :
    system.extend values roots inverses (system.inverseIndex i) = inverses i := by
  simp only [extend, inverseIndex, Fin.addCases_right]

private def squareEquation (i : Fin variables) : IntegerPolynomial (Fin system.variableCount) :=
  (IntegerPolynomial.variable (system.inputIndex i)).sub
    (IntegerPolynomial.sumSquares ((List.finRange 4).map fun s => .variable (system.squareIndex i s)))

private def inverseEquation (i : Fin system.nonzeros.length) : IntegerPolynomial (Fin system.variableCount) :=
  (IntegerPolynomial.mul ((system.nonzeros.get i).rename system.inputIndex)
    (.variable (system.inverseIndex i))).sub (.constant 1)

private def residuals : List (IntegerPolynomial (Fin system.variableCount)) :=
  (system.equations.map fun p => p.rename system.inputIndex) ++
    ((List.finRange variables).map system.squareEquation ++
      (List.finRange system.nonzeros.length).map system.inverseEquation)

def zeroProblem : RationalZeroProblem := ⟨system.variableCount, IntegerPolynomial.sumSquares system.residuals⟩

private theorem squareEquation_exact (valuation : Fin system.variableCount → SignedRatio) (i : Fin variables) :
    ((system.squareEquation i).evaluate valuation).Equiv .zero ↔
      (system.readInputs valuation i).Equiv (squareSum (fun s => valuation (system.squareIndex i s))) := by
  change (SignedRatio.sub _ _).Equiv .zero ↔ _
  rw [SignedRatio.sub_equiv_zero_iff]
  unfold squareSum IntegerPolynomial.sumSquares
  simp only [IntegerPolynomial.evaluate_sum, List.map_map, Function.comp_def,
    IntegerPolynomial.square, IntegerPolynomial.evaluate]
  exact Iff.rfl

private theorem inverseEquation_exact (valuation : Fin system.variableCount → SignedRatio)
    (i : Fin system.nonzeros.length) :
    ((system.inverseEquation i).evaluate valuation).Equiv .zero ↔
      (((system.nonzeros.get i).evaluate (system.readInputs valuation)).mul
        (valuation (system.inverseIndex i))).Equiv .one := by
  change (SignedRatio.sub
    ((((system.nonzeros.get i).rename system.inputIndex).evaluate valuation).mul
      (valuation (system.inverseIndex i))) SignedRatio.one).Equiv .zero ↔ _
  rw [SignedRatio.sub_equiv_zero_iff, IntegerPolynomial.evaluate_rename]
  exact Iff.rfl

/-- Reading the original variables of any zero yields an exact solution. -/
theorem solution_of_zero (valuation : Fin system.zeroProblem.count → SignedRatio)
    (zero : (system.zeroProblem.polynomial.evaluate valuation).Equiv .zero) :
    system.Satisfies (system.readInputs valuation) := by
  have rows := (IntegerPolynomial.sumSquares_zero_iff system.residuals valuation).mp zero
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have fits := rows _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_finRange i))))
    have square := (system.squareEquation_exact valuation i).mp fits
    exact (SignedRatio.nonnegative_congr square).mpr (squareSum_nonnegative _)
  · intro eq listed
    have fits := rows _ (List.mem_append_left _ (List.mem_map_of_mem listed))
    rw [IntegerPolynomial.evaluate_rename] at fits
    exact fits
  · intro p listed
    obtain ⟨i, equal⟩ := List.mem_iff_get.mp listed
    have fits := rows _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_finRange i))))
    have inverse := (system.inverseEquation_exact valuation i).mp fits
    rw [equal] at inverse
    exact nonzero_of_inverse inverse

/-- Any solution extends to a zero with the same literal input values. -/
theorem zero_of_solution (values : Fin variables → SignedRatio) (fits : system.Satisfies values) :
    ∃ valuation : Fin system.zeroProblem.count → SignedRatio,
      (system.zeroProblem.polynomial.evaluate valuation).Equiv .zero ∧ system.readInputs valuation = values := by
  obtain ⟨roots, squares⟩ := finite_witnesses fun i => exists_squareSum (values i) (fits.1 i)
  obtain ⟨inverses, reciprocal⟩ := finite_witnesses fun i : Fin system.nonzeros.length =>
    inverse_exists ((system.nonzeros.get i).evaluate values) (fits.2.2 _ (List.get_mem _ _))
  let valuation := system.extend values roots inverses
  have input := system.extend_input values roots inverses
  refine ⟨valuation, (IntegerPolynomial.sumSquares_zero_iff system.residuals valuation).mpr ?_, input⟩
  intro row listed
  rcases List.mem_append.mp listed with main | extra
  · obtain ⟨eq, eqListed, rfl⟩ := List.mem_map.mp main
    rw [IntegerPolynomial.evaluate_rename]
    change (eq.evaluate (system.readInputs valuation)).Equiv .zero
    rw [input]
    exact fits.2.1 eq eqListed
  · rcases List.mem_append.mp extra with nonnegative | unequal
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp nonnegative
      apply (system.squareEquation_exact valuation i).mpr
      rw [input]
      have same : (fun s => valuation (system.squareIndex i s)) = roots i :=
        funext (system.extend_square values roots inverses i)
      rw [same]
      exact SignedRatio.equiv_symm (squares i)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp unequal
      apply (system.inverseEquation_exact valuation i).mpr
      have inverse := system.extend_inverse values roots inverses i
      change valuation (system.inverseIndex i) = inverses i at inverse
      rw [input, inverse]
      exact reciprocal i

theorem zeroProblem_exact :
    system.zeroProblem.Solvable ↔ ∃ values, system.Satisfies values := by
  constructor
  · rintro ⟨valuation, zero⟩
    exact ⟨system.readInputs valuation, system.solution_of_zero valuation zero⟩
  · rintro ⟨values, fits⟩
    obtain ⟨valuation, zero, _⟩ := system.zero_of_solution values fits
    exact ⟨valuation, zero⟩

/-- Conjoin two systems on disjoint blocks of variables. Each operand
keeps its own nonnegativity and nonvanishing requirements. -/
def pair (left : NonnegativePolynomialSystem n) (right : NonnegativePolynomialSystem m) :
    NonnegativePolynomialSystem (n + m) :=
  ⟨(left.equations.map fun p => p.rename (Fin.castAdd m)) ++
    (right.equations.map fun p => p.rename (Fin.natAdd n)),
    (left.nonzeros.map fun p => p.rename (Fin.castAdd m)) ++
      (right.nonzeros.map fun p => p.rename (Fin.natAdd n))⟩

private theorem all_renamed {L R W : Type} (left : List (IntegerPolynomial L))
    (right : List (IntegerPolynomial R))
    (injectLeft : L → W) (injectRight : R → W) (values : W → SignedRatio) (holds : SignedRatio → Prop) :
    (∀ p ∈ (left.map fun p => p.rename injectLeft) ++ (right.map fun p => p.rename injectRight),
      holds (p.evaluate values)) ↔
      (∀ p ∈ left, holds (p.evaluate (values ∘ injectLeft))) ∧
      (∀ p ∈ right, holds (p.evaluate (values ∘ injectRight))) := by
  constructor
  · intro all
    exact ⟨fun p listed => by
      rw [← IntegerPolynomial.evaluate_rename]
      exact all _ (List.mem_append_left _ (List.mem_map_of_mem listed)), fun p listed => by
      rw [← IntegerPolynomial.evaluate_rename]
      exact all _ (List.mem_append_right _ (List.mem_map_of_mem listed))⟩
  · rintro ⟨leftHolds, rightHolds⟩ p listed
    rcases List.mem_append.mp listed with earlier | later
    · obtain ⟨original, inLeft, rfl⟩ := List.mem_map.mp earlier
      rw [IntegerPolynomial.evaluate_rename]
      exact leftHolds original inLeft
    · obtain ⟨original, inRight, rfl⟩ := List.mem_map.mp later
      rw [IntegerPolynomial.evaluate_rename]
      exact rightHolds original inRight

theorem pair_exact (left : NonnegativePolynomialSystem n) (right : NonnegativePolynomialSystem m)
    (values : Fin (n + m) → SignedRatio) :
    (left.pair right).Satisfies values ↔
      left.Satisfies (values ∘ Fin.castAdd m) ∧ right.Satisfies (values ∘ Fin.natAdd n) := by
  have rows := all_renamed left.equations right.equations (Fin.castAdd m) (Fin.natAdd n)
    values (fun value => value.Equiv .zero)
  have nonzeros := all_renamed left.nonzeros right.nonzeros (Fin.castAdd m) (Fin.natAdd n)
    values (fun value => ¬ value.Equiv .zero)
  constructor
  · intro fit
    have eqn := rows.mp fit.2.1
    have nz := nonzeros.mp fit.2.2
    exact ⟨⟨fun i => fit.1 (i.castAdd m), eqn.1, nz.1⟩, fun i => fit.1 (i.natAdd n), eqn.2, nz.2⟩
  · rintro ⟨leftFit, rightFit⟩
    refine ⟨?_, rows.mpr ⟨leftFit.2.1, rightFit.2.1⟩, nonzeros.mpr ⟨leftFit.2.2, rightFit.2.2⟩⟩
    exact Fin.addCases (motive := fun i => (values i).Nonnegative) leftFit.1 rightFit.1

end NonnegativePolynomialSystem
end Thesis.Probability
