import Thesis.CausalTransport.ResponseParityRegisterAddition
import Thesis.CausalTransport.ResponseParityRegisterMultiplication

namespace Thesis.Causality.ResponseParityMeasurement.RegisterWiring

open Probability QualitativeTies FiniteProbRecord

/-!
# Place register and instruction factors in a common panel

Each register has its own interval-test block. A separate block
holds each instruction's ports and primitive routing factors.
Rate-copy rows connect the two blocks. Even when an instruction
uses the same register twice, its physical ports remain distinct.

The rectangular indexing here is purely finite. A factor bank
reads the appropriate block by division and remainder. The final
arm allows a nonempty menu even when no registers are declared.
-/

def count (registers instructions : Nat) : Nat := 3 * registers + (35 * instructions + 1)

private def tile {blocks slots : Nat} (i : Fin blocks) (k : Fin slots) : Fin (slots * blocks) :=
  ⟨slots * i.val + k.val, by
    have upto : slots * (i.val + 1) ≤ slots * blocks := Nat.mul_le_mul_left slots i.isLt
    have nearby : slots * i.val + k.val < slots * (i.val + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left k.isLt _
    exact Nat.lt_of_lt_of_le nearby upto⟩

private def tileRead {blocks slots : Nat} (positive : 0 < slots) (i : Fin (slots * blocks)) : Fin blocks :=
  ⟨i.val / slots, (Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [Nat.mul_comm] using i.isLt)⟩

private def tileSlot {blocks slots : Nat} (positive : 0 < slots) (i : Fin (slots * blocks)) : Fin slots :=
  ⟨i.val % slots, Nat.mod_lt _ positive⟩

private theorem tileRead_tile {blocks slots : Nat} (positive : 0 < slots) (i : Fin blocks) (k : Fin slots) :
    tileRead positive (tile i k) = i := by
  apply Fin.ext
  change (slots * i.val + k.val) / slots = i.val
  rw [Nat.mul_add_div positive, Nat.div_eq_of_lt k.isLt, Nat.add_zero]

private theorem tileSlot_tile {blocks slots : Nat} (positive : 0 < slots) (i : Fin blocks) (k : Fin slots) :
    tileSlot positive (tile i k) = k := by
  apply Fin.ext
  change (slots * i.val + k.val) % slots = k.val
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]

def registerSlot {registers : Nat} (instructions : Nat) (i : Fin registers) (k : Fin 3) :
    Fin (count registers instructions) :=
  (tile i k).castAdd (35 * instructions + 1)

def instructionSlot (registers : Nat) {instructions : Nat} (i : Fin instructions) (k : Fin 35) :
    Fin (count registers instructions) :=
  ((tile i k).castAdd 1).natAdd (3 * registers)

def spare (registers instructions : Nat) : Fin (count registers instructions) :=
  (Fin.last (35 * instructions)).natAdd (3 * registers)

def register {registers : Nat} (instructions : Nat) (i : Fin registers) : Fin (count registers instructions) :=
  registerSlot instructions i 0

def rangeLayout {registers : Nat} (instructions : Nat) (i : Fin registers) :
    TestedArms 3 (count registers instructions) where
  index := registerSlot instructions i
  injective := by
    intro first second equal
    have vals := congrArg Fin.val equal
    change 3 * i.val + first.val = 3 * i.val + second.val at vals
    exact Fin.ext (Nat.add_left_cancel vals)

def instructionLayout (registers : Nat) {instructions arity : Nat}
    (i : Fin instructions) (small : arity ≤ 35) :
    TestedArms arity (count registers instructions) where
  index := fun k => instructionSlot registers i (k.castLE small)
  injective := by
    intro first second equal
    have vals := congrArg Fin.val equal
    change 3 * registers + (35 * i.val + first.val) = 3 * registers + (35 * i.val + second.val) at vals
    exact Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel vals))

def role (k : Fin 32) : Fin 35 := k.castAdd 3
def auxiliary (k : Fin 3) : Fin 35 := k.natAdd 32

/-- Two distinct blocks provide the endpoints of a wire. Its
auxiliary factor is in the instruction block, beyond every port. -/
def wireLayout {registers instructions : Nat} (reg : Fin registers) (line : Fin instructions)
    (port : Fin 32) (wire : Fin 3) : RateScaling.Layout (count registers instructions) where
  index := fun i =>
    if i.val = 0 then register instructions reg
    else if i.val = 1 then instructionSlot registers line (role port)
    else instructionSlot registers line (auxiliary wire)
  injective := by
    intro i j equal
    have positions : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have atRegister : (register instructions reg).val < 3 * registers := by
      change 3 * reg.val + 0 < 3 * registers
      have h := reg.isLt
      omega
    have atPort : (instructionSlot registers line (role port)).val =
        3 * registers + (35 * line.val + port.val) := rfl
    have atAux : (instructionSlot registers line (auxiliary wire)).val =
        3 * registers + (35 * line.val + (32 + wire.val)) := rfl
    have portBound := port.isLt
    have first : (0 : Fin 3).val = 0 := rfl
    have second : (1 : Fin 3).val = 1 := rfl
    have third : (2 : Fin 3).val = 2 := rfl
    have not10 : ¬ (1 : Nat) = 0 := by decide
    have not20 : ¬ (2 : Nat) = 0 := by decide
    have not21 : ¬ (2 : Nat) = 1 := by decide
    have vals := congrArg Fin.val equal
    rcases positions i with rfl | rfl | rfl <;> rcases positions j with rfl | rfl | rfl
    all_goals first | rfl | (simp only [first, second, third, not10, not20, not21, if_true, if_false, atPort, atAux] at vals; omega)

def chart : IntervalGate.Bounds := ⟨1, 2, 16, by decide, by decide⟩

def background (_ : Fin (count registers instructions)) : FiniteProbRecord Bool :=
  ⟨[(false, 1)], 1, by decide, rfl⟩

def encodedFactor (value : BoundedRate) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli ⟨RegisterRate.encode value.val,
    QProb.le_trans (RegisterRate.input value).upper (by decide)⟩

theorem encodedFactor_rate (value : BoundedRate) :
    (encodedFactor value).probVal (singletonEvent true) = RegisterRate.encode value.val :=
  FixedMeasurementArithmetic.bernoulli_true _

def chartUpper (value : BoundedRate) : (RegisterRate.encode value.val).LE chart.high :=
  QProb.le_trans (RegisterRate.input value).upper (by decide)

def registerBank {registers : Nat} (instructions : Nat) (reg : Fin registers) (value : BoundedRate) :
    Fin (count registers instructions) → FiniteProbRecord Bool :=
  IntervalGate.factors (rangeLayout instructions reg) chart (RegisterRate.encode value.val)
    (RegisterRate.input value).lower (chartUpper value) background

theorem registerBank_rate {registers : Nat} (instructions : Nat) (reg : Fin registers) (value : BoundedRate) :
    MultiplicationGate.armRate (registerBank instructions reg value) (register instructions reg) =
      RegisterRate.encode value.val :=
  IntervalGate.factors_rate (rangeLayout instructions reg) chart _ (RegisterRate.input value).lower
    (chartUpper value) background

theorem registerBank_routable {registers : Nat} (instructions : Nat) (reg : Fin registers) (value : BoundedRate) :
    (ArithmeticGate.interval (rangeLayout instructions reg) chart).Routable (registerBank instructions reg value) :=
  IntervalGate.factors_routable (rangeLayout instructions reg) chart _ (RegisterRate.input value).lower
    (chartUpper value) background

/-- Read the assigned factors from the register or instruction block.
The spare arm has a fixed zero rate. -/
def bank {registers instructions : Nat} (values : Fin registers → BoundedRate)
    (localFactor : Fin instructions → Fin 35 → FiniteProbRecord Bool)
    (arm : Fin (count registers instructions)) : FiniteProbRecord Bool :=
  Fin.addCases
    (fun indexed : Fin (3 * registers) =>
      let reg := tileRead (by decide : 0 < 3) indexed
      let k := tileSlot (by decide : 0 < 3) indexed
      registerBank instructions reg (values reg) (registerSlot instructions reg k))
    (fun rest =>
      Fin.addCases
        (fun indexed : Fin (35 * instructions) =>
          localFactor (tileRead (by decide : 0 < 35) indexed) (tileSlot (by decide : 0 < 35) indexed))
        (fun _ : Fin 1 => background arm) rest) arm

theorem bank_at_register {registers instructions : Nat} (values : Fin registers → BoundedRate)
    (localFactor : Fin instructions → Fin 35 → FiniteProbRecord Bool) (reg : Fin registers) (k : Fin 3) :
    bank values localFactor (registerSlot instructions reg k) =
      registerBank instructions reg (values reg) (registerSlot instructions reg k) := by
  simp only [bank, registerSlot, Fin.addCases_left, tileRead_tile, tileSlot_tile]

theorem bank_at_instruction {registers instructions : Nat} (values : Fin registers → BoundedRate)
    (localFactor : Fin instructions → Fin 35 → FiniteProbRecord Bool) (line : Fin instructions) (k : Fin 35) :
    bank values localFactor (instructionSlot registers line k) = localFactor line k := by
  simp only [bank, instructionSlot, Fin.addCases_right, Fin.addCases_left, tileRead_tile, tileSlot_tile]

theorem bank_at_spare {registers instructions : Nat} (values : Fin registers → BoundedRate)
    (localFactor : Fin instructions → Fin 35 → FiniteProbRecord Bool) :
    bank values localFactor (spare registers instructions) = background (spare registers instructions) := by
  change _ = _
  unfold spare
  rw [show Fin.last (35 * instructions) = (0 : Fin 1).natAdd (35 * instructions) from rfl]
  simp only [bank, Fin.addCases_right]

theorem bank_register_rate {registers instructions : Nat} (values : Fin registers → BoundedRate)
    (localFactor : Fin instructions → Fin 35 → FiniteProbRecord Bool) (reg : Fin registers) :
    MultiplicationGate.armRate (bank values localFactor) (register instructions reg) = RegisterRate.encode (values reg).val := by
  have same := bank_at_register values localFactor reg 0
  exact (congrArg (fun factor => factor.probVal (singletonEvent true)) same).trans
    (registerBank_rate instructions reg (values reg))

def copy : RateScaling.Calibration := .copy MultiplicationGate.fixedPass (by decide)

def copyRate (value : BoundedRate) : RateScaling.Rate where
  val := RegisterRate.encode value.val
  positive := Nat.lt_of_lt_of_le value.val.den_pos (Nat.le_add_left _ _)
  small := QProb.le_trans (RegisterRate.input value).upper (by decide)

theorem copy_room (value : BoundedRate) :
    copy.left.val.LE ((copyRate value).val.mul (EqualQuotas.passLimit false)) :=
  QProb.le_trans (by decide) (QProb.mul_le_mul (RegisterRate.input value).lower (QProb.le_refl _))

def wireFactor (value : BoundedRate) : FiniteProbRecord Bool :=
  FixedMeasurementArithmetic.bernoulli
    ⟨RateScaling.slackRate copy (copyRate value),
      QProb.le_trans (RateScaling.slack_small copy (copyRate value) (copy_room value)) (by decide)⟩

theorem wireFactor_rate (value : BoundedRate) :
    (wireFactor value).probVal (singletonEvent true) = RateScaling.slackRate copy (copyRate value) :=
  FixedMeasurementArithmetic.bernoulli_true _

theorem wire_routable {registers instructions : Nat} (reg : Fin registers) (line : Fin instructions)
    (port : Fin 32) (wire : Fin 3) (bank : Fin (count registers instructions) → FiniteProbRecord Bool)
    (source target : BoundedRate) (equal : target.val.Equiv source.val)
    (sourceRate : MultiplicationGate.armRate bank (register instructions reg) = (copyRate source).val)
    (targetRate : MultiplicationGate.armRate bank (instructionSlot registers line (role port)) = (copyRate target).val)
    (slackRate : MultiplicationGate.armRate bank (instructionSlot registers line (auxiliary wire)) =
      RateScaling.slackRate copy (copyRate source)) :
    (ArithmeticGate.scale (wireLayout reg line port wire) copy).Routable bank :=
  RateScaling.routable_of_rates _ copy (copyRate source) (copyRate target) (copy_room source)
    (QProb.mul_congr (QProb.equiv_refl _) (RegisterRate.encode_congr equal)) bank sourceRate targetRate slackRate

theorem wire_constraint {registers instructions : Nat} (reg : Fin registers) (line : Fin instructions)
    (port : Fin 32) (wire : Fin 3) (bank : Fin (count registers instructions) → FiniteProbRecord Bool)
    (cross : (ArithmeticGate.scale (wireLayout reg line port wire) copy).Constraint bank) :
    (MultiplicationGate.armRate bank (instructionSlot registers line (role port))).Equiv
      (MultiplicationGate.armRate bank (register instructions reg)) :=
  FixedMeasurementArithmetic.mul_cancel_positive copy.leftPositive cross

end Thesis.Causality.ResponseParityMeasurement.RegisterWiring
