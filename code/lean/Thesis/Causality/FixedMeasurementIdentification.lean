import Thesis.Causality.FixedMeasurementArithmetic
import Thesis.Causality.RationalEquationClearing
import Thesis.Probability.FiniteRecordSupport

namespace Thesis.Causality.FixedMeasurementArithmetic

open Probability FiniteProbRecord QualitativeTies

/-!
# Rational zero testing as identification with supplied mechanisms

The observed record contains a uniform measurement label and one output
bit. In a fitted law, that bit must be fair at every label. Independent
calibration measurements enforce equality of the two Bernoulli banks.
An independent switch chooses between the arithmetic measurements and
a fair fallback. A zero switch rate always fits. Any positive switch
rate fits exactly when all the arithmetic constraints are feasible.

Under the hard setting the output reads the switch instead. A polynomial
with a rational zero therefore gives the entire rational unit interval
as the attainable risk. In the absence of a rational zero the common
risk is zero. Both directions use actual finite rational records.
The equations and switch belong to the supplied measurement mechanisms.
-/

local infix:50 " ≈ " => QProb.Equiv
local infixl:70 " *ᵖ " => QProb.mul

private def clock (count : Nat) (positive : 0 < count) : FiniteProbRecord (Fin count) where
  atoms := (List.finRange count).map (fun i => (i, 1))
  den := count
  den_pos := positive
  total_mass := by rw [totalMass_unit, List.length_finRange]

private theorem clock_positive (count : Nat) (positive : 0 < count) (label : Fin count) :
    0 < ((clock count positive).probVal (singletonEvent label)).num := by
  apply (eventMass_pos_iff_exists_atom ..).mpr
  exact ⟨(label, 1), List.mem_map_of_mem (List.mem_finRange label), Nat.zero_lt_one, decide_eq_true rfl⟩

variable {count : Nat}

private def labelled (labels : FiniteProbRecord (Fin count)) (noise : FiniteProbRecord Ω)
    (read : Fin count → Event Ω) : FiniteProbRecord (Fin count × Bool) :=
  (labels.product noise).map (fun unit => (unit.1, read unit.1 unit.2))

private theorem labelled_cell (labels : FiniteProbRecord (Fin count)) (noise : FiniteProbRecord Ω)
    (read : Fin count → Event Ω) (i : Fin count) (bit : Bool) :
    (labelled labels noise read).probVal (singletonEvent (i, bit)) ≈
      (labels.probVal (singletonEvent i)) *ᵖ (noise.probVal (fun x => decide (read i x = bit))) := by
  let emit := fun (unit : Fin count × Ω) => (unit.1, read unit.1 unit.2)
  refine QProb.equiv_trans ((labels.product noise).map_probVal emit _) ?_
  refine QProb.equiv_trans ((labels.product noise).probVal_congr _ _ (fun unit => ?_))
    (labels.product_probVal noise _ _)
  apply Bool.eq_iff_iff.mpr
  simp only [singletonEvent, emit, decide_eq_true_eq, Bool.and_eq_true, Prod.mk.injEq]
  exact ⟨fun ⟨same, output⟩ => ⟨same, same ▸ output⟩,
    fun ⟨same, output⟩ => ⟨same, same.symm ▸ output⟩⟩

private theorem fair_cell (bit : Bool) :
    fair.probVal (fun value => decide (value = bit)) ≈ half := by
  cases bit <;> decide +kernel

private theorem read_cell_of_fair (noise : FiniteProbRecord Ω) (read : Event Ω)
    (balanced : noise.probVal read ≈ half) (bit : Bool) :
    noise.probVal (fun x => decide (read x = bit)) ≈ half := by
  cases bit
  · have partition := eventMass_add_complement noise.atoms read
    rw [noise.total_mass] at partition
    have complement : noise.probVal (fun x => !read x) ≈ half := by
      change eventMass noise.atoms read * 2 = 1 * noise.den at balanced
      change eventMass noise.atoms (fun x => !read x) * 2 = 1 * noise.den
      omega
    exact QProb.equiv_trans (noise.probVal_congr _ _ (fun x => by cases read x <;> rfl)) complement
  · exact QProb.equiv_trans (noise.probVal_congr _ _ (fun x => by cases read x <;> rfl)) balanced

/-- On a positive label law, the whole observed record is the fair-bit
reference exactly when every labelled measurement is fair. -/
private theorem labelled_fits_iff (labels : FiniteProbRecord (Fin count)) (noise : FiniteProbRecord Ω)
    (read : Fin count → Event Ω)
    (positive : ∀ i, 0 < (labels.probVal (singletonEvent i)).num) :
    (∀ event, (labelled labels noise read).probVal event ≈
      (labels.product fair).probVal event) ↔ ∀ i, noise.probVal (read i) ≈ half := by
  have observedCell (i : Fin count) (bit : Bool) :
      (labels.product fair).probVal (singletonEvent (i, bit)) ≈ (labels.probVal (singletonEvent i)) *ᵖ half := by
    refine QProb.equiv_trans ((labels.product fair).probVal_congr (singletonEvent (i, bit))
      (fun pair => singletonEvent i pair.1 && decide (pair.2 = bit)) (fun pair => ?_)) ?_
    · cases pair
      apply Bool.eq_iff_iff.mpr
      simp only [singletonEvent, decide_eq_true_eq, Bool.and_eq_true, Prod.mk.injEq]
    · exact QProb.equiv_trans (labels.product_probVal fair (singletonEvent i) (fun b => decide (b = bit)))
        (QProb.mul_congr (QProb.equiv_refl _) (fair_cell bit))
  constructor
  · intro all i
    have same := QProb.equiv_trans (QProb.equiv_symm (labelled_cell labels noise read i true))
      (QProb.equiv_trans (all (singletonEvent (i, true))) (observedCell i true))
    exact QProb.equiv_trans (noise.probVal_congr _ _ (fun x => by cases read i x <;> rfl))
      (mul_cancel_positive (positive i) same)
  · intro balanced event
    let values := deduplicate ((List.finRange count).flatMap (fun i => [(i, false), (i, true)]))
    have complete (pair : Fin count × Bool) : pair ∈ values := by
      apply (mem_deduplicate ..).mpr
      obtain ⟨i, bit⟩ := pair
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by cases bit <;> simp⟩
    apply probVal_extensional_of_singletons _ _ values (deduplicate_nodup _) complete _ event
    rintro ⟨i, bit⟩
    exact QProb.equiv_trans (labelled_cell labels noise read i bit)
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (read_cell_of_fair noise (read i) (balanced i) bit))
        (QProb.equiv_symm (observedCell i bit)))

/-- The fair fallback continues to fit at zero switch weight. At any
positive switch weight each active measurement has to match it exactly. -/
private theorem switched_fair_iff (weight : BoundedRate) (noise : FiniteProbRecord Ω) (fallback active : Event Ω)
    (fairBase : noise.probVal fallback ≈ half) :
    ((bernoulli weight).product noise).probVal (chooseEvent fallback active) ≈ half ↔
      weight.val.num = 0 ∨ noise.probVal active ≈ half := by
  let a := eventMass noise.atoms active
  let b := eventMass noise.atoms fallback
  let d := noise.den
  let w := weight.val.num
  let complement := weight.val.den - w
  have weightLe : w ≤ weight.val.den := by simpa [w, QProb.LE, QProb.one] using weight.property
  have weightSum : complement + w = weight.val.den := by dsimp only [complement]; omega
  change b * 2 = 1 * d at fairBase
  have test : (((bernoulli weight).product noise).probVal (chooseEvent fallback active) ≈ half) ↔
      (complement * b + w * a) * 2 = weight.val.den * d := by
    change eventMass (weightedCartesian [(false, complement), (true, w)] noise.atoms)
      (chooseEvent fallback active) * 2 = 1 * (weight.val.den * d) ↔ _
    rw [eventMass_weightedCartesian_bind]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul,
      chooseEvent, Bool.false_eq_true, if_false, if_true, a, b]
  rw [test]
  have clear (lhs : Nat) : (complement * b + w * lhs) * 2 = complement * d + w * (lhs * 2) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc, fairBase, Nat.one_mul]
  rw [clear, ← weightSum, Nat.add_mul, Nat.add_left_cancel_iff]
  constructor
  · intro same
    by_cases zero : w = 0
    · exact Or.inl zero
    · exact Or.inr (by
        change a * 2 = 1 * d
        rw [Nat.one_mul]
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero zero) same)
  · rintro (zero | fairActive)
    · rw [show w = 0 from zero, Nat.zero_mul, Nat.zero_mul]
    · change a * 2 = 1 * d at fairActive
      rw [fairActive, Nat.one_mul]

/-- Calibration rows precede the arithmetic rows. The final row is a
fair dummy, so the uniform clock is defined even for an empty program. -/
def rowCount (program : List (BoundedConstraint n)) : Nat := n + program.length + 1

private def readRow (program : List (BoundedConstraint n)) (label : Fin (rowCount program)) : Event (Ticket n) :=
  if reference : label.val < n then testCalibration ⟨label.val, reference⟩
  else if equation : label.val - n < program.length then testArithmetic program[label.val - n]
  else fun ticket => ticket.1

def boundedProgramSolvable (program : List (BoundedConstraint n)) : Prop :=
  ∃ values : Fin n → BoundedRate, ∀ relation ∈ program, relation.holds (fun i => (values i).val)

private theorem row_readout_correct (program : List (BoundedConstraint n)) (rates : Rates n) :
    (∀ label : Fin (rowCount program), (prior rates).probVal (readRow program label) ≈ half) ↔
      (∀ i, (rates.first i).val ≈ (rates.second i).val) ∧
        ∀ relation ∈ program, relation.holds (fun i => (rates.first i).val) := by
  constructor
  · intro balanced
    have equal (i : Fin n) : (rates.first i).val ≈ (rates.second i).val := by
      let label : Fin (rowCount program) := ⟨i.val, by unfold rowCount; have := i.isLt; omega⟩
      have h := balanced label
      unfold readRow at h
      rw [dif_pos i.isLt] at h
      exact (calibration_fair_iff rates i).mp h
    refine ⟨equal, fun relation listed => ?_⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem listed
    let label : Fin (rowCount program) := ⟨n + j.val, by unfold rowCount; have := j.isLt; omega⟩
    have h := balanced label
    have notCalibrate : ¬ label.val < n := by dsimp only [label]; omega
    have index : label.val - n = j.val := by dsimp only [label]; omega
    have active : label.val - n < program.length := index ▸ j.isLt
    unfold readRow at h
    rw [dif_neg notCalibrate, dif_pos active] at h
    have read : program[label.val - n] = program.get j := by
      change program[label.val - n] = program[j.val]
      simp only [index]
    rw [read] at h
    exact (arithmetic_fair_iff rates equal (program.get j)).mp h
  · rintro ⟨equal, valid⟩ label
    unfold readRow
    split
    · exact (calibration_fair_iff rates _).mpr (equal _)
    · split
      · exact (arithmetic_fair_iff rates equal _).mpr (valid _ (List.getElem_mem _))
      · have rect := fair.product_probVal (innerPrior rates) id topEvent
        refine QProb.equiv_trans (QProb.equiv_symm ((prior rates).probVal_congr _ _ (fun draw => Bool.and_true _))) ?_
        exact QProb.equiv_trans rect (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (innerPrior rates).normalization)
          (QProb.mul_one _))

structure Model (n : Nat) where
  rates : Rates n
  enabled : BoundedRate

private def labelLaw (program : List (BoundedConstraint n)) : FiniteProbRecord (Fin (rowCount program)) :=
  clock (rowCount program) (Nat.succ_pos _)

/-- The target observed law, a uniform label with a fair readout bit. -/
def reference (program : List (BoundedConstraint n)) : FiniteProbRecord (Fin (rowCount program) × Bool) :=
  (labelLaw program).product fair

abbrev Noise (program : List (BoundedConstraint n)) :=
  Fin (rowCount program) × (Bool × Ticket n)

def Model.noise (model : Model n) (program : List (BoundedConstraint n)) : FiniteProbRecord (Noise program) :=
  (labelLaw program).product ((bernoulli model.enabled).product (prior model.rates))

/-- The factual experiment reads the selected measurement or the fair
fallback. The hard setting reads the switch itself. -/
def readout (program : List (BoundedConstraint n)) (forced : Bool) (unit : Noise program) :
    Fin (rowCount program) × Bool :=
  (unit.1, if forced then unit.2.1 else chooseEvent (fun t => t.1) (readRow program unit.1) unit.2)

def Model.experiment (model : Model n) (program : List (BoundedConstraint n)) (forced : Bool) :
    FiniteProbRecord (Fin (rowCount program) × Bool) :=
  (model.noise program).map (readout program forced)

def Model.Fits (model : Model n) (program : List (BoundedConstraint n)) : Prop :=
  ∀ event, (model.experiment program false).probVal event ≈ (reference program).probVal event

def Model.risk (model : Model n) (program : List (BoundedConstraint n)) : QProb :=
  (model.experiment program true).probVal Prod.snd

theorem Model.risk_eq (model : Model n) (program : List (BoundedConstraint n)) :
    model.risk program ≈ model.enabled.val := by
  let source := (bernoulli model.enabled).product (prior model.rates)
  let emit := fun (unit : Fin (rowCount program) × (Bool × Ticket n)) => (unit.1, unit.2.1)
  change (((labelLaw program).product source).map emit).probVal Prod.snd ≈ _
  refine QProb.equiv_trans (((labelLaw program).product source).map_probVal emit Prod.snd) ?_
  refine QProb.equiv_trans ((labelLaw program).product_probVal_right source Prod.fst) ?_
  have rect := (bernoulli model.enabled).product_probVal (prior model.rates) id topEvent
  refine QProb.equiv_trans (QProb.equiv_symm (source.probVal_congr _ _ (fun x => Bool.and_true _))) ?_
  exact QProb.equiv_trans rect (QProb.equiv_trans
    (QProb.mul_congr (bernoulli_true model.enabled ▸ QProb.equiv_refl _) (prior model.rates).normalization)
    (QProb.mul_one _))

theorem Model.fits_iff (model : Model n) (program : List (BoundedConstraint n)) :
    model.Fits program ↔ model.enabled.val.num = 0 ∨
      (∀ i, (model.rates.first i).val ≈ (model.rates.second i).val) ∧
        ∀ relation ∈ program, relation.holds (fun i => (model.rates.first i).val) := by
  have fallback : (prior model.rates).probVal (fun t => t.1) ≈ half := by
    have rect := fair.product_probVal (innerPrior model.rates) id topEvent
    refine QProb.equiv_trans (QProb.equiv_symm ((prior model.rates).probVal_congr _ _ (fun t => Bool.and_true _))) ?_
    exact QProb.equiv_trans rect (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (innerPrior model.rates).normalization)
      (QProb.mul_one _))
  have labelled := labelled_fits_iff (labelLaw program) ((bernoulli model.enabled).product (prior model.rates))
    (fun label => chooseEvent (fun t => t.1) (readRow program label))
    (clock_positive _ _)
  constructor
  · intro fit
    by_cases zero : model.enabled.val.num = 0
    · exact Or.inl zero
    · apply Or.inr
      apply (row_readout_correct program model.rates).mp
      intro label
      exact ((switched_fair_iff model.enabled _ _ _ fallback).mp (labelled.mp fit label)).resolve_left zero
  · intro h
    apply labelled.mpr
    intro label
    apply (switched_fair_iff model.enabled _ _ _ fallback).mpr
    rcases h with zero | calibrated
    · exact Or.inl zero
    · exact Or.inr ((row_readout_correct program model.rates).mpr calibrated label)

private theorem zero_of_num {value : QProb} (zero : value.num = 0) : value ≈ QProb.zero := by
  simp only [QProb.Equiv, QProb.zero, zero, Nat.zero_mul]

private def off : Model n := ⟨⟨fun _ => ⟨half, half_bounded⟩, fun _ => ⟨half, half_bounded⟩⟩,
  ⟨QProb.zero, QProb.zero_le _⟩⟩

private theorem off_fits (program : List (BoundedConstraint n)) : off.Fits program :=
  (off.fits_iff program).mpr (Or.inl rfl)

/-- The risk is identified at zero when the arithmetic program is infeasible.
Otherwise every rational value in the unit interval has a fitting model. -/
theorem fitted_risk_iff (program : List (BoundedConstraint n)) (risk : BoundedRate) :
    (∃ model : Model n, model.Fits program ∧ model.risk program ≈ risk.val) ↔
      risk.val ≈ QProb.zero ∨ boundedProgramSolvable program := by
  constructor
  · rintro ⟨model, fitted, value⟩
    rcases (model.fits_iff program).mp fitted with zero | ⟨equal, solves⟩
    · exact Or.inl (QProb.equiv_trans (QProb.equiv_symm value) (QProb.equiv_trans (model.risk_eq program)
        (zero_of_num zero)))
    · exact Or.inr ⟨model.rates.first, solves⟩
  · rintro (zero | ⟨values, solves⟩)
    · exact ⟨off, off_fits program, QProb.equiv_trans (off.risk_eq program) (QProb.equiv_symm zero)⟩
    · let model : Model n := ⟨⟨values, values⟩, risk⟩
      exact ⟨model, (model.fits_iff program).mpr (Or.inr ⟨fun _ => QProb.equiv_refl _, solves⟩),
        model.risk_eq program⟩

structure Program where
  count : Nat
  tests : List (BoundedConstraint count)

/-- The same constructive positive scaling and arithmetic compiler used
for qualitative ties now feeds the fixed observational measurement law. -/
def compilePolynomial (problem : RationalZeroProblem) : Program :=
  let monomials := RationalEquationClearing.compile (ElementaryRationalEquations.compile problem)
  ⟨_, BoundedMonomialEquations.compile monomials⟩

theorem compilePolynomial_correct (problem : RationalZeroProblem) :
    boundedProgramSolvable (compilePolynomial problem).tests ↔ problem.Solvable :=
  (BoundedMonomialEquations.compile_correct _).trans
    ((RationalEquationClearing.compile_correct _).trans (ElementaryRationalEquations.compile_correct _))

/-- A rational zero is equivalent to fixed-law ambiguity when the
measurement mechanisms are held fixed. The law always has a zero-risk fit. -/
theorem polynomial_solvable_iff_disagreement (problem : RationalZeroProblem) :
    let program := compilePolynomial problem
    problem.Solvable ↔
      ∃ left right : Model program.count, left.Fits program.tests ∧ right.Fits program.tests ∧
        ¬ left.risk program.tests ≈ right.risk program.tests := by
  let program := compilePolynomial problem
  constructor
  · intro soluble
    have solves := (compilePolynomial_correct problem).mpr soluble
    let one : BoundedRate := ⟨QProb.one, QProb.le_refl _⟩
    obtain ⟨right, fits, endpoint⟩ := (fitted_risk_iff program.tests one).mpr (Or.inr solves)
    refine ⟨off, right, off_fits _, fits, fun same => ?_⟩
    exact (by decide : ¬ QProb.Equiv QProb.zero QProb.one)
      (QProb.equiv_trans (QProb.equiv_symm (off.risk_eq program.tests)) (QProb.equiv_trans same endpoint))
  · rintro ⟨left, right, leftFits, rightFits, differs⟩
    apply (compilePolynomial_correct problem).mp
    rcases (left.fits_iff program.tests).mp leftFits with leftZero | ⟨_, solves⟩
    · rcases (right.fits_iff program.tests).mp rightFits with rightZero | ⟨_, solves⟩
      · have l := QProb.equiv_trans (left.risk_eq program.tests) (zero_of_num leftZero)
        have r := QProb.equiv_trans (right.risk_eq program.tests) (zero_of_num rightZero)
        exact False.elim (differs (QProb.equiv_trans l (QProb.equiv_symm r)))
      · exact ⟨right.rates.first, solves⟩
    · exact ⟨left.rates.first, solves⟩

end Thesis.Causality.FixedMeasurementArithmetic
