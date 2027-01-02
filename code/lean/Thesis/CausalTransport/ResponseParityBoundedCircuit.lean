import Thesis.CausalTransport.ResponseParityRegisterWiring
import Thesis.Probability.FiniteProductSupportLaw

namespace Thesis.Causality.ResponseParityMeasurement.BoundedCircuit

open Probability QualitativeTies FiniteProbRecord RegisterWiring

/-!
# Compile a bounded arithmetic system to one native observation

Each logical register is constrained to the image of the common
encoding. Addition and multiplication use private copies of their
three ports. Equalities are two copy rows sharing a private port.
Thus repeated register names, self-equalities and multiple uses of
an output need no injectivity restriction on the source program.

One bank of factors realizes all rows from any arithmetic solution.
Conversely all finite hidden DAGs of the declared projection that
fit the compiled observation decode to arithmetic solutions.
-/

variable {n : Nat}

private def insertGate (m : Nat) (i : Fin n) (value : BoundedRate) : ArithmeticGate (count n m) :=
  .constant (register m i) ⟨RegisterRate.encode value.val,
    QProb.le_trans (RegisterRate.input value).upper (by decide)⟩

private def zero : BoundedRate := ⟨QProb.zero, by decide⟩
private def one : BoundedRate := ⟨QProb.one, by decide⟩
private def half : BoundedRate := ⟨⟨1, 2, by decide⟩, by decide⟩

private def spareGate (n m : Nat) : ArithmeticGate (count n m) := .constant (spare n m) zero

private def mulLayout {m : Nat} (line : Fin m) : RegisterMultiplication.Layout (count n m) :=
  instructionLayout n line (by decide)

private def addLayout {m : Nat} (line : Fin m) : RegisterAddition.Layout (count n m) :=
  instructionLayout n line (by decide)

private def arithmeticRows {m : Nat} (line : Fin m) : BoundedConstraint n → List (ArithmeticGate (count n m))
  | .multiply .. => List.ofFn (RegisterMultiplication.gates (mulLayout line))
  | .add .. => List.ofFn (RegisterAddition.gates (addLayout line))
  | _ => []

private def name (req : BoundedConstraint n) (j : Fin 3) : Fin n :=
  match req with
  | .multiply a b r | .add a b r => if j.val = 0 then a else if j.val = 1 then b else r
  | .equal a b => if j.val = 0 then a else b
  | .zero a | .one a | .half a => a

private def localName (req : BoundedConstraint n) (j : Fin 3) : Fin n :=
  match req with
  | .equal a _ => a
  | _ => name req j

private def port (req : BoundedConstraint n) (j : Fin 3) : Fin 32 :=
  match req with
  | .multiply .. => j.castAdd 29
  | .add .. => if j.val = 2 then 6 else j.castAdd 29
  | _ => 0

private def wires : BoundedConstraint n → List (Fin 3)
  | .multiply .. | .add .. => [0, 1, 2]
  | .equal .. => [0, 1]
  | _ => []

private def wireGate {m : Nat} (line : Fin m) (req : BoundedConstraint n) (j : Fin 3) :
    ArithmeticGate (count n m) :=
  .scale (wireLayout (name req j) line (port req j) j) copy

private def constantRows (m : Nat) : BoundedConstraint n → List (ArithmeticGate (count n m))
  | .zero i => [insertGate m i zero]
  | .one i => [insertGate m i one]
  | .half i => [insertGate m i half]
  | _ => []

private def lineRows {m : Nat} (line : Fin m) (req : BoundedConstraint n) :
    List (ArithmeticGate (count n m)) :=
  arithmeticRows line req ++ (wires req).map (wireGate line req) ++ constantRows m req

private def gateList (commands : List (BoundedConstraint n)) :
    List (ArithmeticGate (count n commands.length)) :=
  spareGate n commands.length ::
    ((List.ofFn fun i : Fin n => .interval (rangeLayout commands.length i) chart) ++
      (List.finRange commands.length).flatMap fun line => lineRows line (commands.get line))

/-- The compiled observation and its declared projection depend only
on the bounded instructions, including any repeated register names. -/
def program (commands : List (BoundedConstraint n)) :=
  ArithmeticMenu.compile (gateList commands).get ⟨0, by simp only [gateList, List.length_cons, Nat.zero_lt_succ]⟩

/-- All instructions are evaluated in the declared rational unit
interval, including any existentially assigned intermediate values. -/
def Solution (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate) : Prop :=
  ∀ req ∈ commands, req.holds (fun i => (values i).val)

private theorem range_mem (commands : List (BoundedConstraint n)) (reg : Fin n) :
    ArithmeticGate.interval (rangeLayout commands.length reg) chart ∈ gateList commands :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨reg, rfl⟩))

private theorem line_mem (commands : List (BoundedConstraint n)) (line : Fin commands.length)
    {gate : ArithmeticGate (count n commands.length)} (member : gate ∈ lineRows line (commands.get line)) :
    gate ∈ gateList commands :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨line, List.mem_finRange line, member⟩))

private theorem mem_arithmetic {m : Nat} {line : Fin m} {req : BoundedConstraint n}
    {gate : ArithmeticGate (count n m)} (member : gate ∈ arithmeticRows line req) : gate ∈ lineRows line req :=
  List.mem_append_left _ (List.mem_append_left _ member)

private theorem mem_wire {m : Nat} (line : Fin m) (req : BoundedConstraint n)
    (j : Fin 3) (member : j ∈ wires req) : wireGate line req j ∈ lineRows line req :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨j, member, rfl⟩))

private theorem mem_constant {m : Nat} {line : Fin m} {req : BoundedConstraint n}
    {gate : ArithmeticGate (count n m)} (member : gate ∈ constantRows m req) : gate ∈ lineRows line req :=
  List.mem_append_right _ member

private def localBank {m : Nat} (line : Fin m) (values : Fin n → BoundedRate) (req : BoundedConstraint n) :
    Fin (count n m) → FiniteProbRecord Bool :=
  match req with
  | .multiply a b r => RegisterMultiplication.factors (mulLayout line) (values a) (values b) (values r) background
  | .add a b r => RegisterAddition.factors (addLayout line) (values a) (values b) (values r) background
  | .equal a _ | .zero a | .one a | .half a => fun _ => encodedFactor (values a)

private def instructionFactors (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (line : Fin commands.length) (slot : Fin 35) : FiniteProbRecord Bool :=
  let req := commands.get line
  if inBlock : slot.val < 32 then
    localBank line values req (instructionSlot n line slot)
  else
    wireFactor (values (name req ⟨slot.val - 32, by have h := slot.isLt; omega⟩))

/-- The factor assignment reads each register block and instruction
block separately. The copies constrain their rates in observation. -/
def factors (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate) :
    Fin (count n commands.length) → FiniteProbRecord Bool :=
  bank values (instructionFactors commands values)

private theorem factors_at_role (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (line : Fin commands.length) (slot : Fin 32) :
    factors commands values (instructionSlot n line (role slot)) =
      localBank line values (commands.get line) (instructionSlot n line (role slot)) := by
  rw [factors, bank_at_instruction]
  exact dif_pos slot.isLt

private theorem factors_at_auxiliary (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (line : Fin commands.length) (j : Fin 3) :
    factors commands values (instructionSlot n line (auxiliary j)) =
      wireFactor (values (name (commands.get line) j)) := by
  rw [factors, bank_at_instruction]
  have outside : ¬ (auxiliary j).val < 32 := Nat.not_lt_of_ge (Nat.le_add_right _ _)
  simp only [instructionFactors, dif_neg outside]
  have slot : (⟨(auxiliary j).val - 32, by have h := j.isLt; change 32 + j.val - 32 < 3; omega⟩ : Fin 3) = j :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [slot]

theorem register_rates (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate) (i : Fin n) :
    MultiplicationGate.armRate (factors commands values) (register commands.length i) =
      RegisterRate.encode (values i).val :=
  bank_register_rate values (instructionFactors commands values) i

private theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i

private theorem local_rate {m : Nat} (line : Fin m) (values : Fin n → BoundedRate)
    (req : BoundedConstraint n) (j : Fin 3) :
    MultiplicationGate.armRate (localBank line values req) (instructionSlot n line (role (port req j))) =
      RegisterRate.encode (values (localName req j)).val := by
  cases req with
  | multiply a b r =>
    have rates := RegisterMultiplication.boundary_rates (mulLayout (n := n) line) (values a) (values b) (values r) background
    rcases three j with rfl | rfl | rfl
    · exact rates.1
    · exact rates.2.1
    · exact rates.2.2
  | add a b r =>
    have rates := RegisterAddition.boundary_rates (addLayout (n := n) line) (values a) (values b) (values r) background
    rcases three j with rfl | rfl | rfl
    · exact rates.1
    · exact rates.2.1
    · exact rates.2.2
  | equal a b => exact encodedFactor_rate (values a)
  | zero a | one a | half a => exact encodedFactor_rate (values a)

private theorem local_name_agrees (values : Fin n → BoundedRate) (req : BoundedConstraint n)
    (valid : req.holds (fun i => (values i).val)) (j : Fin 3) :
    (values (localName req j)).val.Equiv (values (name req j)).val := by
  cases req with
  | equal a b =>
    rcases three j with rfl | rfl | rfl
    · exact QProb.equiv_refl _
    · exact valid
    · exact valid
  | _ => exact QProb.equiv_refl _

private theorem route_wire (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (correct : Solution commands values) (line : Fin commands.length) (j : Fin 3) :
    (wireGate line (commands.get line) j).Routable (factors commands values) := by
  let req := commands.get line
  apply wire_routable (name req j) line (port req j) j _ (values (name req j)) (values (localName req j))
  · exact local_name_agrees values req (correct req (List.get_mem _ _)) j
  · exact register_rates commands values _
  · unfold MultiplicationGate.armRate
    rw [factors_at_role]
    exact local_rate line values req j
  · unfold MultiplicationGate.armRate
    rw [factors_at_auxiliary]
    exact wireFactor_rate _

private theorem route_arithmetic (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (correct : Solution commands values) (line : Fin commands.length)
    (gate : ArithmeticGate (count n commands.length)) (member : gate ∈ arithmeticRows line (commands.get line)) :
    gate.Routable (factors commands values) := by
  let scope (arm : Fin (count n commands.length)) := ∃ slot : Fin 32, arm = instructionSlot n line (role slot)
  have agrees (arm : Fin (count n commands.length)) (inBlock : scope arm) :
      localBank line values (commands.get line) arm = factors commands values arm := by
    obtain ⟨slot, rfl⟩ := inBlock
    exact (factors_at_role commands values line slot).symm
  have valid := correct _ (List.get_mem commands line)
  cases eq : commands.get line with
  | multiply a b r =>
    rw [eq] at member valid agrees
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    refine ArithmeticGate.routable_of_agree _ scope ?_ _ _ agrees ?_
    · exact RegisterMultiplication.gates_within (mulLayout line) scope (fun k => ⟨k, rfl⟩) j
    · exact RegisterMultiplication.routed (mulLayout line) (values a) (values b) (values r)
        (QProb.equiv_symm valid) background j
  | add a b r =>
    rw [eq] at member valid agrees
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp member
    refine ArithmeticGate.routable_of_agree _ scope ?_ _ _ agrees ?_
    · exact RegisterAddition.gates_within (addLayout line) scope (fun k => ⟨k.castAdd 19, rfl⟩) j
    · exact RegisterAddition.routed (addLayout line) (values a) (values b) (values r)
        (QProb.equiv_symm valid) background j
  | _ => rw [eq] at member; cases member

private theorem route_constant (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (correct : Solution commands values) (line : Fin commands.length)
    (gate : ArithmeticGate (count n commands.length)) (member : gate ∈ constantRows commands.length (commands.get line)) :
    gate.Routable (factors commands values) := by
  have install (i : Fin n) (value : BoundedRate) (same : (values i).val.Equiv value.val) :
      (insertGate commands.length i value).Routable (factors commands values) := by
    change (MultiplicationGate.armRate (factors commands values) (register commands.length i)).Equiv _
    rw [register_rates]
    exact RegisterRate.encode_congr same
  have valid := correct _ (List.get_mem commands line)
  cases eq : commands.get line with
  | zero i =>
    rw [eq] at member valid
    have named : gate = insertGate commands.length i zero := List.mem_singleton.mp member
    rw [named]
    exact install i zero valid
  | one i =>
    rw [eq] at member valid
    have named : gate = insertGate commands.length i one := List.mem_singleton.mp member
    rw [named]
    exact install i one valid
  | half i =>
    rw [eq] at member valid
    have named : gate = insertGate commands.length i half := List.mem_singleton.mp member
    rw [named]
    exact install i half valid
  | _ => rw [eq] at member; cases member

/-- These factors route every row, without assuming the program's
register references or its left and right operand names are distinct. -/
theorem routed (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (correct : Solution commands values) (block : Fin (gateList commands).length) :
    ((program commands).gates block).Routable (factors commands values) := by
  let gate := (gateList commands).get block
  have member : gate ∈ gateList commands := List.get_mem _ _
  rcases List.mem_cons.mp member with first | rest
  · change gate.Routable _
    rw [first]
    change (MultiplicationGate.armRate (factors commands values) (spare n commands.length)).Equiv QProb.zero
    unfold MultiplicationGate.armRate
    rw [factors, bank_at_spare]
    exact QProb.equiv_refl _
  · rcases List.mem_append.mp rest with bound | instruction
    · obtain ⟨i, placed⟩ := List.mem_ofFn.mp bound
      change gate.Routable _
      rw [← placed]
      let scope (arm : Fin (count n commands.length)) := ∃ k : Fin 3, arm = registerSlot commands.length i k
      refine ArithmeticGate.routable_of_agree (.interval (rangeLayout commands.length i) chart) scope
        (fun k => ⟨k, rfl⟩) _ _ ?_
        (registerBank_routable commands.length i (values i))
      intro arm included
      obtain ⟨k, rfl⟩ := included
      exact (bank_at_register values (instructionFactors commands values) i k).symm
    · obtain ⟨line, _, rows⟩ := List.mem_flatMap.mp instruction
      rcases List.mem_append.mp rows with nonconstant | constant
      · rcases List.mem_append.mp nonconstant with arithmetic | wire
        · exact route_arithmetic commands values correct line _ arithmetic
        · obtain ⟨j, _, placed⟩ := List.mem_map.mp wire
          change gate.Routable _
          rw [← placed]
          exact route_wire commands values correct line j
      · exact route_constant commands values correct line _ constant

/-- Recover one arithmetic instruction from its routed equations.
Every wire compares its private port to the named register, even
when several ports read the same register. -/
private theorem sound_line {m : Nat} (line : Fin m) (req : BoundedConstraint n)
    (bank : Fin (count n m) → FiniteProbRecord Bool) (values : Fin n → BoundedRate)
    (registerEq : ∀ i, (MultiplicationGate.armRate bank (register m i)).Equiv (RegisterRate.encode (values i).val))
    (all : ∀ gate ∈ lineRows line req, gate.Constraint bank) :
    req.holds (fun i => (values i).val) := by
  have wire (j : Fin 3) (used : j ∈ wires req) :
      (MultiplicationGate.armRate bank (instructionSlot n line (role (port req j)))).Equiv
        (RegisterRate.encode (values (name req j)).val) :=
    QProb.equiv_trans
      (wire_constraint (name req j) line (port req j) j bank (all _ (mem_wire line req j used)))
      (registerEq (name req j))
  cases req with
  | multiply a b r =>
    have balance := RegisterMultiplication.balance_of_constraints (mulLayout line) bank
      (fun j => all _ (mem_arithmetic (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    have first := wire 0 List.mem_cons_self
    have second := wire 1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have output := wire 2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have leftEq := QProb.add_congr (QProb.scale_congr 4 (QProb.mul_congr first second))
      (QProb.equiv_refl RegisterRate.productOffset)
    have rightEq :=
      let pad := QProb.equiv_refl RegisterRate.quarter
      QProb.add_congr (QProb.add_congr (QProb.mul_congr pad first) (QProb.mul_congr pad second))
        (QProb.add_congr (QProb.mul_congr pad output) (QProb.equiv_refl RegisterRate.balanceOffset))
    exact QProb.equiv_symm ((RegisterRate.product_balance_iff (values a).val (values b).val (values r).val).mp
      (QProb.equiv_trans (QProb.equiv_symm leftEq) (QProb.equiv_trans balance rightEq)))
  | add a b r =>
    have balance := RegisterAddition.balance_of_constraints (addLayout line) bank
      (fun j => all _ (mem_arithmetic (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    have first := wire 0 List.mem_cons_self
    have second := wire 1 (List.mem_cons_of_mem _ List.mem_cons_self)
    have output := wire 2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact QProb.equiv_symm ((RegisterRate.sum_balance_iff (values a).val (values b).val (values r).val).mp
      (QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm first) (QProb.equiv_symm second))
        (QProb.equiv_trans balance (QProb.add_congr output (QProb.equiv_refl _)))))
  | equal a b =>
    exact RegisterRate.encode_injective (QProb.equiv_trans (QProb.equiv_symm (wire 0 List.mem_cons_self)) (wire 1 (List.mem_cons_of_mem _ List.mem_cons_self)))
  | zero i =>
    exact RegisterRate.encode_injective (QProb.equiv_trans (QProb.equiv_symm (registerEq i))
      (all (insertGate m i zero) (mem_constant List.mem_cons_self)))
  | one i =>
    exact RegisterRate.encode_injective (QProb.equiv_trans (QProb.equiv_symm (registerEq i))
      (all (insertGate m i one) (mem_constant List.mem_cons_self)))
  | half i =>
    exact RegisterRate.encode_injective (QProb.equiv_trans (QProb.equiv_symm (registerEq i))
      (all (insertGate m i half) (mem_constant List.mem_cons_self)))

private def registerInput (commands : List (BoundedConstraint n))
    (bank : Fin (count n commands.length) → FiniteProbRecord Bool)
    (all : ∀ gate ∈ gateList commands, gate.Constraint bank) (i : Fin n) : MultiplicationGate.InputRate :=
  let bound := all _ (range_mem commands i)
  ⟨MultiplicationGate.armRate bank (register commands.length i), bound.1,
    QProb.le_congr (QProb.equiv_refl _) (by decide : chart.high.Equiv MultiplicationGate.upperBound) bound.2⟩

/-- An actual fit of the complete compiled reference on the declared
projection. The full hidden topology and alphabet sizes are arbitrary. -/
structure NativeFit (commands : List (BoundedConstraint n)) where
  projection : FiniteLatentProjection (MenuNative.signature (program commands).defaultMenu (count n commands.length))
  model : FiniteHiddenDAGSCM (MenuNative.signature (program commands).defaultMenu (count n commands.length)) projection
  projected : ∀ i j, projection.observedGraph.bidirected i j =
    (MenuNative.graph (program commands).defaultMenu (count n commands.length)).bidirected i j
  observed : ∀ event, (model.observationalValue event).Equiv
    ((MenuNative.reference (program commands).defaultMenu (program commands).law).probVal event)

namespace NativeFit

variable {commands : List (BoundedConstraint n)} (fit : NativeFit commands)

def nativeBank : Fin (count n commands.length) → FiniteProbRecord Bool :=
  MenuNative.nativeResponseParities (program commands).defaultMenu fit.model fit.projected

private theorem all_constraints : ∀ gate ∈ gateList commands, gate.Constraint fit.nativeBank := by
  intro gate member
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
  exact (program commands).fitted_constraints fit.model fit.projected fit.observed i

/-- Read the bounded rational solution represented by the native
parities of this model's logical register arms. -/
def read : Fin n → BoundedRate := fun i =>
  RegisterRate.decode (registerInput commands fit.nativeBank fit.all_constraints i)

theorem read_encoded (i : Fin n) :
    (RegisterRate.encode (fit.read i).val).Equiv (MultiplicationGate.armRate fit.nativeBank (register commands.length i)) :=
  RegisterRate.encode_decode _

theorem read_correct : Solution commands fit.read := by
  intro req member
  obtain ⟨line, rfl⟩ := List.mem_iff_get.mp member
  exact sound_line line (commands.get line) fit.nativeBank fit.read
    (fun i => QProb.equiv_symm (fit.read_encoded i))
    (fun gate inside => fit.all_constraints gate (line_mem commands line inside))

end NativeFit

/-- Construct an actual fitting native model from any solution.
The routing witnesses agree on one shared factor bank. -/
def realize (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (correct : Solution commands values) : NativeFit commands :=
  let witness := (program commands).allocation (factors commands values) (routed commands values correct)
  ⟨_, MenuNative.model (program commands).defaultMenu witness, fun _ _ => rfl, MenuNative.model_fits _ witness⟩

theorem read_realize (commands : List (BoundedConstraint n)) (values : Fin n → BoundedRate)
    (correct : Solution commands values) (i : Fin n) :
    ((realize commands values correct).read i).val.Equiv (values i).val := by
  let fit := realize commands values correct
  apply RegisterRate.encode_injective
  refine QProb.equiv_trans (fit.read_encoded i) ?_
  have native := MenuNative.model_nativeResponseParities (program commands).defaultMenu
    ((program commands).allocation (factors commands values) (routed commands values correct))
    (register commands.length i) (singletonEvent true)
  exact QProb.equiv_trans native (register_rates commands values i ▸ QProb.equiv_refl _)

/-- Compatibility of the one compiled observed law is equivalent to
satisfiability of the complete bounded program. -/
theorem native_fit_iff (commands : List (BoundedConstraint n)) :
    Nonempty (NativeFit commands) ↔ ∃ values, Solution commands values :=
  ⟨fun ⟨fit⟩ => ⟨fit.read, fit.read_correct⟩,
    fun ⟨values, okay⟩ => ⟨realize commands values okay⟩⟩

/-! ## One extra calibration on an existing logical register -/

/-- The arithmetic menu plus its single calibration row. -/
def calibratedMenuCount (commands : List (BoundedConstraint n)) : Nat :=
  ArithmeticMenu.rowCount (gateList commands).get + 1

/-- The extra constant row comes first. The original placement of every
other row is retained. The selector size is independent of the pinned rate. -/
def calibratedProgram (commands : List (BoundedConstraint n)) (pin : Fin n) (rate : BoundedRate) :
    ArithmeticMenu (count n commands.length) ((gateList commands).length + 1)
      (ArithmeticMenu.rowCount (gateList commands).get + 1) := by
  let original := program commands
  let gates : Fin ((gateList commands).length + 1) → ArithmeticGate (count n commands.length) :=
    Fin.cases (insertGate commands.length pin rate) original.gates
  let firstRow : Fin (gates (0 : Fin ((gateList commands).length + 1))).width :=
    ⟨0, (gates 0).width_positive⟩
  let rowAt : Fin (ArithmeticMenu.rowCount (gateList commands).get + 1) → (Σ block, Fin (gates block).width) :=
    Fin.cases ⟨0, firstRow⟩
      (fun menu => ⟨(original.rowAt menu).1.succ, (original.rowAt menu).2⟩)
  refine ⟨0, gates, rowAt, ?_⟩
  refine Fin.cases ?_ (fun block row => ?_)
  · intro row
    have unique : row = firstRow := by
      apply Fin.ext
      have bound : row.val < 1 := row.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bound)
    exact ⟨0, by rw [unique]; rfl⟩
  · obtain ⟨i, placed⟩ := original.covers block row
    exact ⟨i.succ, congrArg (fun place : Σ b, Fin (original.gates b).width =>
      (⟨place.1.succ, place.2⟩ : Σ b, Fin (gates b).width)) placed⟩

variable (commands : List (BoundedConstraint n))

private def calibratedDefault : Fin (ArithmeticMenu.rowCount (gateList commands).get + 1) := 0

/-- All calibrations on a fixed program have the same observed signature
and projected graph. Only their complete reference laws depend on the rate. -/
def calibratedSignature : ObservedSignature :=
  MenuNative.signature (calibratedDefault commands) (count n commands.length)

def calibratedGraph : ObservedGraph (calibratedSignature commands) :=
  MenuNative.graph (calibratedDefault commands) (count n commands.length)

def calibratedReference (pin : Fin n) (rate : BoundedRate) :
    FiniteProbRecord (calibratedSignature commands).Assignment :=
  MenuNative.reference (calibratedDefault commands) (calibratedProgram commands pin rate).law

structure CalibratedFit (pin : Fin n) (rate : BoundedRate) where
  projection : FiniteLatentProjection (calibratedSignature commands)
  model : FiniteHiddenDAGSCM (calibratedSignature commands) projection
  projected : ∀ i j, projection.observedGraph.bidirected i j = (calibratedGraph commands).bidirected i j
  observed : ∀ event, (model.observationalValue event).Equiv ((calibratedReference commands pin rate).probVal event)

/-- Decode registers from any bank satisfying the calibrated rows.
The ambient selector may have other rows besides the compiled program. -/
structure CalibratedBank (pin : Fin n) (rate : BoundedRate) where
  factors : Fin (count n commands.length) → FiniteProbRecord Bool
  constraints : ∀ block, ((calibratedProgram commands pin rate).gates block).Constraint factors

namespace CalibratedBank

variable {commands} {pin : Fin n} {rate : BoundedRate} (bank : CalibratedBank commands pin rate)

private theorem original_constraints : ∀ gate ∈ gateList commands, gate.Constraint bank.factors := by
  intro gate member
  obtain ⟨index, rfl⟩ := List.mem_iff_get.mp member
  exact bank.constraints index.succ

def read : Fin n → BoundedRate := fun i =>
  RegisterRate.decode (registerInput commands bank.factors bank.original_constraints i)

theorem read_encoded (i : Fin n) :
    (RegisterRate.encode (bank.read i).val).Equiv
      (MultiplicationGate.armRate bank.factors (register commands.length i)) :=
  RegisterRate.encode_decode _

theorem read_correct : Solution commands bank.read := by
  intro req member
  obtain ⟨line, rfl⟩ := List.mem_iff_get.mp member
  exact sound_line line (commands.get line) bank.factors bank.read
    (fun i => QProb.equiv_symm (bank.read_encoded i))
    (fun gate inside => bank.original_constraints gate (line_mem commands line inside))

theorem read_pinned : (bank.read pin).val.Equiv rate.val :=
  RegisterRate.encode_injective (QProb.equiv_trans (bank.read_encoded pin) (bank.constraints 0))

end CalibratedBank

namespace CalibratedFit

variable {commands} {pin : Fin n} {rate : BoundedRate} (fit : CalibratedFit commands pin rate)

def bank : Fin (count n commands.length) → FiniteProbRecord Bool :=
  MenuNative.nativeResponseParities (calibratedDefault commands) fit.model fit.projected

private def calibratedBank : CalibratedBank commands pin rate :=
  ⟨fit.bank, (calibratedProgram commands pin rate).fitted_constraints fit.model fit.projected fit.observed⟩

def read : Fin n → BoundedRate := fit.calibratedBank.read

theorem read_encoded (i : Fin n) :
    (RegisterRate.encode (fit.read i).val).Equiv (MultiplicationGate.armRate fit.bank (register commands.length i)) :=
  fit.calibratedBank.read_encoded i

theorem read_correct : Solution commands fit.read := fit.calibratedBank.read_correct

theorem read_pinned : (fit.read pin).val.Equiv rate.val := fit.calibratedBank.read_pinned

end CalibratedFit

private theorem calibrated_routed {pin : Fin n} {rate : BoundedRate} (values : Fin n → BoundedRate)
    (correct : Solution commands values) (pinned : (values pin).val.Equiv rate.val) :
    ∀ block, ((calibratedProgram commands pin rate).gates block).Routable (factors commands values) := by
  refine Fin.cases ?_ (routed commands values correct)
  change (MultiplicationGate.armRate (factors commands values) (register commands.length pin)).Equiv
    (RegisterRate.encode rate.val)
  rw [register_rates]
  exact RegisterRate.encode_congr pinned

/-- Exact row allocations for the calibrated circuit. These keep the
factor bank available when the compiled menu is extended. -/
def calibratedAllocation {pin : Fin n} {rate : BoundedRate} (values : Fin n → BoundedRate)
    (correct : Solution commands values) (pinned : (values pin).val.Equiv rate.val) :
    MenuAllocation (calibratedProgram commands pin rate).law :=
  (calibratedProgram commands pin rate).allocation (factors commands values)
    (calibrated_routed commands values correct pinned)

/-- Use the very same independent factor bank for the arithmetic rows
and the additional calibration row. -/
def realizeCalibrated {pin : Fin n} {rate : BoundedRate} (values : Fin n → BoundedRate)
    (correct : Solution commands values) (pinned : (values pin).val.Equiv rate.val) : CalibratedFit commands pin rate :=
  let witness := calibratedAllocation commands values correct pinned
  ⟨_, MenuNative.model _ witness, fun _ _ => rfl, MenuNative.model_fits _ witness⟩

theorem read_realizeCalibrated {pin : Fin n} {rate : BoundedRate} (values : Fin n → BoundedRate)
    (correct : Solution commands values) (pinned : (values pin).val.Equiv rate.val) (i : Fin n) :
    ((realizeCalibrated commands values correct pinned).read i).val.Equiv (values i).val := by
  let fit := realizeCalibrated commands values correct pinned
  apply RegisterRate.encode_injective
  refine QProb.equiv_trans (fit.read_encoded i) ?_
  have native := MenuNative.model_nativeResponseParities (calibratedDefault commands)
    ((calibratedProgram commands pin rate).allocation (factors commands values)
      (calibrated_routed commands values correct pinned)) (register commands.length i) (singletonEvent true)
  exact QProb.equiv_trans native (register_rates commands values i ▸ QProb.equiv_refl _)

/-- All original rows advertise exactly the same report laws at
every calibration. Their selector indices are shifted by one. -/
theorem calibrated_reports_succ (pin : Fin n) (left right : BoundedRate)
    (row : Fin (ArithmeticMenu.rowCount (gateList commands).get)) :
    (calibratedProgram commands pin left).law.reports row.succ =
      (calibratedProgram commands pin right).law.reports row.succ := rfl

/-- The two calibration reports are supported even at the endpoints. -/
theorem calibrated_reports_support_eq (pin : Fin n) (left right : BoundedRate) :
    ∀ row, ((calibratedProgram commands pin left).law.reports row).support =
      ((calibratedProgram commands pin right).law.reports row).support := by
  have interior (rate : BoundedRate) : 0 < (RegisterRate.encode rate.val).num ∧
      (RegisterRate.encode rate.val).num < (RegisterRate.encode rate.val).den := by
    have bound : rate.val.num ≤ rate.val.den := by simpa [QProb.LE, QProb.one] using rate.property
    have den := rate.val.den_pos
    change 0 < rate.val.num + rate.val.den ∧ rate.val.num + rate.val.den < 16 * rate.val.den
    refine ⟨Nat.lt_of_lt_of_le den (Nat.le_add_left _ _), ?_⟩
    calc
      rate.val.num + rate.val.den ≤ 2 * rate.val.den := by
        rw [Nat.two_mul]
        exact Nat.add_le_add_right bound _
      _ < 16 * rate.val.den := Nat.mul_lt_mul_of_pos_right (by decide) den
  refine Fin.cases ?_ (fun row => congrArg support (calibrated_reports_succ commands pin left right row))
  exact RateConstant.report_support_eq _ _ _ (interior left).1 (interior left).2
    (interior right).1 (interior right).2


/-- Calibration changes only the quotas of the first row. Its tested
arm and demand remain the same. -/
theorem calibrated_active_eq (pin : Fin n) (left right : BoundedRate) :
    (calibratedProgram commands pin left).law.active = (calibratedProgram commands pin right).law.active := by
  funext row
  exact Fin.cases rfl (fun _ => rfl) row

theorem calibrated_demand_eq (pin : Fin n) (left right : BoundedRate) :
    (calibratedProgram commands pin left).law.demand = (calibratedProgram commands pin right).law.demand := by
  funext row
  exact Fin.cases rfl (fun _ => rfl) row

/-- All calibrations have the same support for the complete observed law. -/
theorem calibratedReference_positive_iff (pin : Fin n) (left right : BoundedRate)
    (event : Event (calibratedSignature commands).Assignment) :
    (calibratedReference commands pin left).EventPositive event ↔
      (calibratedReference commands pin right).EventPositive event := by
  let l := (calibratedProgram commands pin left).law
  let r := (calibratedProgram commands pin right).law
  have contexts : l.context = r.context := rfl
  change (MenuNative.reference (calibratedDefault commands) l).EventPositive event ↔
    (MenuNative.reference (calibratedDefault commands) r).EventPositive event
  exact MenuNative.reference_eventPositive_iff_of_support (calibratedDefault commands) l r contexts
    (calibrated_active_eq commands pin left right) (calibrated_demand_eq commands pin left right)
    (calibrated_reports_support_eq commands pin left right) event

end Thesis.Causality.ResponseParityMeasurement.BoundedCircuit
