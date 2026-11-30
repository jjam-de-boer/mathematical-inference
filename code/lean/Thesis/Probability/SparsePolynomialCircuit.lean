import Thesis.Probability.RationalArithmeticCircuit
import Thesis.Probability.SparseIntegerPolynomial

namespace Thesis.Probability.SparsePolynomialCircuit
open SignedRatio RationalCircuit

/-!
# Shared binary arithmetic for sparse polynomial input

Building a number consumes one bit at a time. Building a power also
consumes one bit at a time, referring twice to the same intermediate
register for a square. Attaching the next fragment appends only its new
gates. The evaluator supplies the semantic specification and plays no
part in the emitted compiler code. In particular, it need not compute
the potentially enormous rational values of the registers.
-/

private structure Fragment (inputs : Nat) where
  width : Nat
  code : Circuit inputs width
  output : Fin width
  copies : Nat
  nonempty : 0 < code.gates
  copies_bounded : copies ≤ code.gates ^ 2

private def Fragment.emit (gate : Gate (Fin inputs)) : Fragment inputs :=
  ⟨inputs + 1, .push .empty gate, Fin.last inputs, 1, Nat.zero_lt_succ 0, Nat.le_refl 1⟩

private def Fragment.follow (first : Fragment inputs) (second : Fragment first.width) : Fragment inputs := by
  let appended := first.code.appendCounted second.code
  -- The suffix copy count comes from the same traversal that creates
  -- the appended value. The separate end test is part of the per-fragment
  -- overhead, and a followed fragment always has at least one gate.
  refine ⟨second.width, appended.value, second.output,
    first.copies + second.copies + (appended.visits - 1), ?_, ?_⟩
  · dsimp only [appended]
    rw [Circuit.appendCounted_value, Circuit.gates_append]
    have positive := first.nonempty
    omega
  · dsimp only [appended]
    rw [Circuit.appendCounted_value, Circuit.gates_append, Circuit.appendCounted_visits, Nat.add_sub_cancel]
    have cross : second.code.gates ≤ first.code.gates * second.code.gates := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right second.code.gates first.nonempty
    have both := Nat.add_le_add first.copies_bounded second.copies_bounded
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add] at both ⊢
    omega

private def Fragment.finish (first : Fragment inputs) (gate : Gate (Fin first.width)) : Fragment inputs := by
  refine ⟨first.width + 1, first.code.push gate, Fin.last first.width, first.copies + 1, Nat.zero_lt_succ _, ?_⟩
  have bound := first.copies_bounded
  simp only [Circuit.gates, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at bound ⊢
  omega

private def Fragment.result (fragment : Fragment inputs) (values : Fin inputs → SignedRatio) : SignedRatio :=
  fragment.code.evaluate values fragment.output

private theorem Fragment.emit_result (gate : Gate (Fin inputs)) (values : Fin inputs → SignedRatio) :
    (Fragment.emit gate).result values = gate.evaluate values := by
  exact Circuit.evaluate_push_new .empty gate values

private theorem Fragment.finish_result (fragment : Fragment inputs) (gate : Gate (Fin fragment.width))
    (values : Fin inputs → SignedRatio) :
    (fragment.finish gate).result values = gate.evaluate (fragment.code.evaluate values) :=
  Circuit.evaluate_push_new _ _ _

private def Fragment.combine (first : Fragment inputs) (second : Fragment first.width)
    (gate : Fin second.width → Fin second.width → Gate (Fin second.width)) : Fragment inputs :=
  (first.follow second).finish (gate (second.code.input first.output) second.output)

private theorem Fragment.combine_result (first : Fragment inputs) (second : Fragment first.width)
    (gate : Fin second.width → Fin second.width → Gate (Fin second.width))
    (operation : SignedRatio → SignedRatio → SignedRatio)
    (evaluateGate : ∀ left right values, (gate left right).evaluate values = operation (values left) (values right))
    (values : Fin inputs → SignedRatio) :
    (first.combine second gate).result values =
      operation (first.result values) (second.result (first.code.evaluate values)) := by
  rw [combine, finish_result]
  change (gate (second.code.input first.output) second.output).evaluate
    ((first.code.appendCounted second.code).value.evaluate values) = _
  rw [Circuit.appendCounted_value, evaluateGate, Circuit.evaluate_append, Circuit.evaluate_input]
  rfl

private def coefficientBits (inputs : Nat) : BinaryNatural → Fragment inputs
  | [] => Fragment.emit .zero
  | bit :: tail =>
    let upper := coefficientBits inputs tail
    let double := upper.finish (.add upper.output upper.output)
    if bit then
      let withOne := double.finish .one
      withOne.finish (.add double.output.castSucc withOne.output)
    else double

private def integral (value : Int) : SignedRatio := ⟨value, 1, by decide⟩

private theorem coefficientBits_result (bits : BinaryNatural) (values : Fin inputs → SignedRatio) :
    (coefficientBits inputs bits).result values = integral bits.decode := by
  induction bits with
  | nil => rw [coefficientBits, Fragment.emit_result]; rfl
  | cons bit tail ih =>
    let upper := coefficientBits inputs tail
    let double := upper.finish (.add upper.output upper.output)
    have doubled : double.result values = (upper.result values).add (upper.result values) :=
      Fragment.finish_result _ _ _
    change upper.result values = _ at ih
    rw [ih] at doubled
    cases bit
    · change double.result values = integral (BinaryNatural.decode (false :: tail))
      rw [doubled]
      simp [integral, SignedRatio.add, BinaryNatural.decode, Int.two_mul]
    · let withOne := double.finish .one
      change (withOne.finish (.add double.output.castSucc withOne.output)).result values = integral _
      rw [Fragment.finish_result]
      have oldValue : withOne.code.evaluate values double.output.castSucc = double.result values :=
        Circuit.evaluate_push_old _ _ _ _
      have newValue : withOne.code.evaluate values withOne.output = one := Fragment.finish_result _ _ _
      simp only [Gate.evaluate, oldValue, newValue, doubled]
      simp [integral, SignedRatio.add, SignedRatio.one, BinaryNatural.decode, Int.two_mul, Int.add_comm]

private def coefficient (inputs : Nat) (value : SignedBinary) : Fragment inputs :=
  let magnitude := coefficientBits inputs value.magnitude
  if value.negative then magnitude.finish (.neg magnitude.output) else magnitude

private theorem coefficient_result (value : SignedBinary) (values : Fin inputs → SignedRatio) :
    (coefficient inputs value).result values = integral value.decode := by
  obtain ⟨sign, bits⟩ := value
  cases sign
  · exact coefficientBits_result _ _
  · simp only [coefficient, if_true, Fragment.finish_result, Gate.evaluate, SignedBinary.decode]
    change ((coefficientBits inputs bits).result values).neg = _
    rw [coefficientBits_result]
    rfl

private def power (base : Fin inputs) : BinaryNatural → Fragment inputs
  | [] => Fragment.emit .one
  | bit :: tail =>
    let half := power base tail
    let square := half.finish (.mul half.output half.output)
    if bit then square.finish (.mul (square.code.input base) square.output) else square

private theorem power_result (base : Fin inputs) (bits : BinaryNatural) (values : Fin inputs → SignedRatio) :
    (power base bits).result values = ((bits.power (.variable base)).evaluate values) := by
  induction bits with
  | nil => rw [power, Fragment.emit_result]; rfl
  | cons bit tail ih =>
    let half := power base tail
    let square := half.finish (.mul half.output half.output)
    have squared : square.result values = (half.result values).mul (half.result values) :=
      Fragment.finish_result _ _ _
    change half.result values = _ at ih
    cases bit
    · exact squared.trans (by rw [ih]; rfl)
    · change (square.finish (.mul (square.code.input base) square.output)).result values = _
      rw [Fragment.finish_result]
      simp only [Gate.evaluate, Circuit.evaluate_input]
      change (values base).mul (square.result values) = _
      rw [squared, ih]
      rfl

-- An original variable retains its numerical index in every fragment.
-- Passing only the erased inclusion proof avoids a chain of renaming
-- closures on each later occurrence.
private def factors (names : source ≤ inputs) : List (Fin source × BinaryNatural) → Fragment inputs
  | [] => Fragment.emit .one
  | (name, bits) :: rest =>
    let first := power (Fin.castLE names name) bits
    first.combine (factors (Nat.le_trans names first.code.inputs_le) rest) .mul

private theorem factors_result (names : source ≤ inputs) (data : List (Fin source × BinaryNatural))
    (values : Fin inputs → SignedRatio) :
    (factors names data).result values = (SparseMonomial.factorProduct data).evaluate (values ∘ Fin.castLE names) := by
  induction data generalizing inputs with
  | nil => rw [factors, Fragment.emit_result]; rfl
  | cons entry rest ih =>
    obtain ⟨name, bits⟩ := entry
    let first := power (Fin.castLE names name) bits
    rw [factors, Fragment.combine_result _ _ _ SignedRatio.mul (by intros; rfl)]
    rw [ih, power_result]
    have unchanged : (first.code.evaluate values ∘ Fin.castLE (Nat.le_trans names first.code.inputs_le)) = values ∘ Fin.castLE names := by
      funext name
      exact Circuit.evaluate_input _ _ (Fin.castLE names _)
    change ((bits.power (.variable (Fin.castLE names name))).evaluate values).mul
      ((SparseMonomial.factorProduct rest).evaluate (first.code.evaluate values ∘ Fin.castLE (Nat.le_trans names first.code.inputs_le))) = _
    rw [unchanged]
    have renamed (bits : BinaryNatural) : ((bits.power (.variable (Fin.castLE names name))).evaluate values) =
        (bits.power (.variable name)).evaluate (values ∘ Fin.castLE names) := by
      induction bits with
      | nil => rfl
      | cons bit rest ih => cases bit <;> simp [BinaryNatural.power, IntegerPolynomial.evaluate, ih, Function.comp_def]
    rw [renamed]
    rfl

private def monomial (names : source ≤ inputs) (datum : SparseMonomial (Fin source)) : Fragment inputs :=
  let first := coefficient inputs datum.coefficient
  first.combine (factors (Nat.le_trans names first.code.inputs_le) datum.factors) .mul

private theorem monomial_result (names : source ≤ inputs) (datum : SparseMonomial (Fin source)) (values : Fin inputs → SignedRatio) :
    (monomial names datum).result values = datum.expression.evaluate (values ∘ Fin.castLE names) := by
  let first := coefficient inputs datum.coefficient
  rw [monomial, Fragment.combine_result _ _ _ SignedRatio.mul (by intros; rfl)]
  rw [coefficient_result, factors_result]
  have unchanged : (first.code.evaluate values ∘ Fin.castLE (Nat.le_trans names first.code.inputs_le)) = values ∘ Fin.castLE names := by
    funext name
    exact Circuit.evaluate_input _ _ (Fin.castLE names _)
  change (integral datum.coefficient.decode).mul
    ((SparseMonomial.factorProduct datum.factors).evaluate (first.code.evaluate values ∘ Fin.castLE (Nat.le_trans names first.code.inputs_le))) = _
  rw [unchanged]
  rfl

private def sum (names : source ≤ inputs) : List (SparseMonomial (Fin source)) → Fragment inputs
  | [] => Fragment.emit .zero
  | term :: rest =>
    let first := monomial names term
    first.combine (sum (Nat.le_trans names first.code.inputs_le) rest) .add

private theorem sum_result (names : source ≤ inputs) (data : List (SparseMonomial (Fin source))) (values : Fin inputs → SignedRatio) :
    (sum names data).result values = (IntegerPolynomial.sum (data.map SparseMonomial.expression)).evaluate (values ∘ Fin.castLE names) := by
  induction data generalizing inputs with
  | nil => rw [sum, Fragment.emit_result]; rfl
  | cons datum rest ih =>
    let first := monomial names datum
    rw [sum, Fragment.combine_result _ _ _ SignedRatio.add (by intros; rfl)]
    rw [monomial_result, ih]
    have unchanged : (first.code.evaluate values ∘ Fin.castLE (Nat.le_trans names first.code.inputs_le)) = values ∘ Fin.castLE names := by
      funext name
      exact Circuit.evaluate_input _ _ (Fin.castLE names _)
    change (datum.expression.evaluate (values ∘ Fin.castLE names)).add
      ((IntegerPolynomial.sum (rest.map SparseMonomial.expression)).evaluate
        (first.code.evaluate values ∘ Fin.castLE (Nat.le_trans names first.code.inputs_le))) = _
    rw [unchanged]
    rfl

/-- Exactly one equation per gate, plus a final requirement that the output
register be zero. Only gate names, not their rational values, are emitted. -/
def compile (problem : SparseZeroProblem) : RationalEquationSystem :=
  let compiled := sum (Nat.le_refl problem.count) problem.terms
  ⟨compiled.width, .zero compiled.output :: compiled.code.equations id⟩

/-- Construction and emission of the shared circuit. Every input digit
adds at most three gates and each append charge follows the number of
suffix gates. The extra per-gate allowance covers the constant-size
operations of building a node, handling one loop iteration, and copying
only register names. The code never invokes the evaluator. -/
def compileCounted (problem : SparseZeroProblem) : BitStream.Counted RationalEquationSystem :=
  let compiled := sum (Nat.le_refl problem.count) problem.terms
  let rows := compiled.code.equationsCounted (Nat.le_refl _)
  ⟨⟨compiled.width, .zero compiled.output :: rows.value⟩,
    20 * compiled.copies + rows.visits + 4⟩

theorem compileCounted_value (problem : SparseZeroProblem) :
    (compileCounted problem).value = compile problem := by
  simp only [compileCounted, compile, Circuit.equationsCounted_value]
  rfl

theorem compile_correct (problem : SparseZeroProblem) : (compile problem).Solvable ↔ problem.Solvable := by
  let compiled := sum (Nat.le_refl problem.count) problem.terms
  have isResult (assign : Fin problem.count → SignedRatio) :
      compiled.result assign = problem.expression.polynomial.evaluate assign :=
    sum_result _ _ _
  change (∃ values : Fin compiled.width → SignedRatio, ∀ eq ∈ .zero compiled.output :: compiled.code.equations id,
    eq.holds values) ↔ (∃ assign, (problem.expression.polynomial.evaluate assign).Equiv zero)
  constructor
  · rintro ⟨values, good⟩
    let assign := fun name => values (compiled.code.input name)
    refine ⟨assign, ?_⟩
    have registers := (compiled.code.equations_correct id values).mp (fun eq mem => good eq (List.mem_cons_of_mem _ mem))
    have rootZero : (compiled.result assign).Equiv zero :=
      equiv_trans (equiv_symm (registers compiled.output)) (good _ List.mem_cons_self)
    exact (congrArg (fun r : SignedRatio => r.Equiv zero) (isResult assign)).mp rootZero
  · rintro ⟨assign, vanishes⟩
    let values := compiled.code.evaluate assign
    have originals : (fun name => values (id (compiled.code.input name))) = assign := by
      funext name
      exact Circuit.evaluate_input _ _ _
    refine ⟨values, fun eq mem => ?_⟩
    rcases List.mem_cons.mp mem with same | later
    · subst eq
      change (compiled.result assign).Equiv zero
      exact (congrArg (fun r : SignedRatio => r.Equiv zero) (isResult assign)).mpr vanishes
    · apply (compiled.code.equations_correct id values).mpr _ eq later
      rw [originals]
      intro i
      exact equiv_refl _

private theorem coefficientBits_count (inputs : Nat) (bits : BinaryNatural) :
    (coefficientBits inputs bits).code.gates ≤ 1 + 3 * bits.length := by
  induction bits with
  | nil => change 1 ≤ 1; decide
  | cons bit tail ih =>
    cases bit
    · change (coefficientBits inputs tail).code.gates + 1 ≤ 1 + 3 * (tail.length + 1)
      omega
    · change (coefficientBits inputs tail).code.gates + 1 + 1 + 1 ≤ 1 + 3 * (tail.length + 1)
      omega

private theorem coefficient_count (inputs : Nat) (value : SignedBinary) :
    (coefficient inputs value).code.gates ≤ 2 + 3 * value.magnitude.length := by
  obtain ⟨sign, bits⟩ := value
  have count := coefficientBits_count inputs bits
  cases sign
  · change (coefficientBits inputs bits).code.gates ≤ 2 + 3 * bits.length
    omega
  · change (coefficientBits inputs bits).code.gates + 1 ≤ 2 + 3 * bits.length
    omega

private theorem power_count (base : Fin inputs) (bits : BinaryNatural) :
    (power base bits).code.gates ≤ 1 + 2 * bits.length := by
  induction bits with
  | nil => change 1 ≤ 1; decide
  | cons bit tail ih =>
    cases bit
    · change (power base tail).code.gates + 1 ≤ 1 + 2 * (tail.length + 1)
      omega
    · change (power base tail).code.gates + 1 + 1 ≤ 1 + 2 * (tail.length + 1)
      omega

private theorem Fragment.combine_count (first : Fragment inputs) (second : Fragment first.width)
    (gate : Fin second.width → Fin second.width → Gate (Fin second.width)) :
    (first.combine second gate).code.gates = first.code.gates + second.code.gates + 1 := by
  simp only [combine, finish, Circuit.gates, follow, Circuit.appendCounted_value, Circuit.gates_append]

private def factorDigits (data : List (V × BinaryNatural)) : Nat :=
  (data.map fun factor => 1 + factor.2.length).sum

private theorem factors_count (names : source ≤ inputs) (data : List (Fin source × BinaryNatural)) :
    (factors names data).code.gates ≤ 1 + 2 * factorDigits data := by
  induction data generalizing inputs with
  | nil => change 1 ≤ 1; decide
  | cons item rest ih =>
    obtain ⟨name, bits⟩ := item
    let first := power (Fin.castLE names name) bits
    have h₀ := power_count (Fin.castLE names name) bits
    have h₁ := ih (Nat.le_trans names first.code.inputs_le)
    change first.code.gates ≤ _ at h₀
    rw [factors, Fragment.combine_count]
    change first.code.gates + (factors (Nat.le_trans names first.code.inputs_le) rest).code.gates + 1 ≤
      1 + 2 * ((1 + bits.length) + factorDigits rest)
    omega

private theorem factorDigits_le (data : List (V × BinaryNatural)) (width : Nat) :
    2 * factorDigits data ≤ (data.map fun factor => width + 2 * factor.2.length + 2).sum := by
  induction data with
  | nil => exact Nat.le_refl 0
  | cons item rest ih =>
    simp only [factorDigits, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem monomial_count (names : source ≤ inputs) (datum : SparseMonomial (Fin source)) (width : Nat) :
    (monomial names datum).code.gates ≤ 2 * datum.bitLength width := by
  let first := coefficient inputs datum.coefficient
  have h₀ := coefficient_count inputs datum.coefficient
  have h₁ := factors_count (Nat.le_trans names first.code.inputs_le) datum.factors
  have h₂ := factorDigits_le datum.factors width
  change first.code.gates ≤ _ at h₀
  rw [monomial, Fragment.combine_count]
  change first.code.gates + (factors (Nat.le_trans names first.code.inputs_le) datum.factors).code.gates + 1 ≤
    2 * (3 + 2 * datum.coefficient.magnitude.length + (datum.factors.map fun f => width + 2 * f.2.length + 2).sum)
  omega

private theorem sum_count (names : source ≤ inputs) (data : List (SparseMonomial (Fin source))) (width : Nat) :
    (sum names data).code.gates ≤ 1 + 2 * (data.map fun term => 1 + term.bitLength width).sum := by
  induction data generalizing inputs with
  | nil => change 1 ≤ 1; decide
  | cons datum rest ih =>
    let first := monomial names datum
    have h₀ := monomial_count names datum width
    have h₁ := ih (Nat.le_trans names first.code.inputs_le)
    change first.code.gates ≤ _ at h₀
    rw [sum, Fragment.combine_count]
    change first.code.gates + (sum (Nat.le_trans names first.code.inputs_le) rest).code.gates + 1 ≤
      1 + 2 * ((1 + datum.bitLength width) + (rest.map fun term => 1 + term.bitLength width).sum)
    omega

theorem compile_scope (problem : SparseZeroProblem) : problem.count ≤ (compile problem).count :=
  (sum (Nat.le_refl problem.count) problem.terms).code.inputs_le

/-- The circuit emits linearly many gates in the explicitly encoded bit
length, including the empty polynomial and the final zero constraint. -/
theorem compile_dimensions (problem : SparseZeroProblem) :
    (compile problem).count ≤ 2 * problem.encode.length ∧
    (compile problem).equations.length ≤ 2 * problem.encode.length := by
  let built := sum (Nat.le_refl problem.count) problem.terms
  have gates := sum_count (Nat.le_refl problem.count) problem.terms
    (FiniteBinaryEncoding.nameWidth problem.count)
  change built.code.gates ≤ _ at gates
  rw [SparseZeroProblem.encode_length]
  have width := built.code.width_eq
  have equations := built.code.equations_length (id : Fin built.width → Fin built.width)
  change built.width ≤ _ ∧ (built.code.equations id).length + 1 ≤ _
  unfold SparseZeroProblem.bitLength
  constructor <;> omega

theorem compileCounted_visits (problem : SparseZeroProblem) :
    (compileCounted problem).visits ≤ 100 * (problem.encode.length + 2) ^ 2 := by
  let built := sum (Nat.le_refl problem.count) problem.terms
  let n := problem.encode.length + 2
  have shape := (compile_dimensions problem).2
  change (built.code.equations id).length + 1 ≤ _ at shape
  rw [Circuit.equations_length] at shape
  have gates : built.code.gates ≤ 2 * n := by dsimp [n]; omega
  have copies : built.copies ≤ (2 * n) ^ 2 := by
    refine Nat.le_trans built.copies_bounded ?_
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul gates gates
  have width : n ≤ n ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by dsimp [n]; omega)
  have ends : 5 ≤ n ^ 2 + n ^ 2 := by
    have pos : 2 ≤ n := by dsimp [n]; omega
    have square : 4 ≤ n ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul pos pos
    omega
  change 20 * built.copies + (built.code.equationsCounted (Nat.le_refl _)).visits + 4 ≤ _
  rw [Circuit.equationsCounted_visits]
  have square : (2 * n) ^ 2 = 4 * n ^ 2 := by rw [Nat.mul_pow]
  rw [square] at copies
  change _ ≤ 100 * n ^ 2
  omega

/-- Work charged by the shared-circuit construction and the explicit
register-name emission. Recursing through the binary input itself takes
one additional traversal, accounted for by the input bit length. -/
def assemblyVisits (problem : SparseZeroProblem) : Nat :=
  let compiled := sum (Nat.le_refl problem.count) problem.terms
  compiled.copies + compiled.code.equationVisits 0 + problem.encode.length

theorem assemblyVisits_bound (problem : SparseZeroProblem) :
    assemblyVisits problem ≤ 25 * (problem.encode.length + 2) ^ 2 := by
  let built := sum (Nat.le_refl problem.count) problem.terms
  let n := problem.encode.length + 2
  have shape := (compile_dimensions problem).2
  change (built.code.equations id).length + 1 ≤ _ at shape
  rw [Circuit.equations_length] at shape
  have gateBound : built.code.gates ≤ 2 * n := by dsimp [n]; omega
  have depthBound : built.code.gates + 1 ≤ 2 * n := by dsimp [n]; omega
  have parts := Circuit.equationVisits_bound built.code 0
  simp only [Nat.zero_add] at parts
  have gateCopies : built.copies ≤ (2 * n) ^ 2 := by
    apply Nat.le_trans built.copies_bounded
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul gateBound gateBound
  have registerCopies : built.code.equationVisits 0 ≤ 4 * (2 * n) * (2 * n) :=
    Nat.le_trans parts (Nat.mul_le_mul (Nat.mul_le_mul_left _ gateBound) depthBound)
  have readBits : problem.encode.length ≤ n ^ 2 := by
    have pn : 0 < n := by dsimp [n]; omega
    have powers : n ≤ n ^ 2 := by simpa only [Nat.pow_one] using (Nat.pow_le_pow_right pn (show 1 ≤ 2 by decide))
    exact Nat.le_trans (by dsimp [n]; omega) powers
  change built.copies + built.code.equationVisits 0 + problem.encode.length ≤ 25 * n ^ 2
  calc
    _ ≤ (2 * n) ^ 2 + 4 * (2 * n) * (2 * n) + n ^ 2 := Nat.add_le_add (Nat.add_le_add gateCopies registerCopies) readBits
    _ = 21 * n ^ 2 := by
      rw [Nat.mul_pow]
      have middle : 4 * (2 * n) * (2 * n) = 16 * n ^ 2 := by rw [Nat.pow_two]; ac_rfl
      rw [middle, ← Nat.add_mul]
      omega
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Thesis.Probability.SparsePolynomialCircuit
