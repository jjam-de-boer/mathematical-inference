import Thesis.CausalTransport.ResponseParityCalibratedCircuit
import Thesis.Probability.FiniteLinearResponse

namespace Thesis.Causality.ResponseParityMeasurement.ConditionalProgram

open Probability QualitativeTies CalibratedCircuit

/-!
# Switches for conditional identification

The null and supported equations use complementary switches. The joint
reporter reads the product of the support and disagreement switches, so
a disagreement root on a null branch cannot produce supported evidence.
All three polynomial systems use the same calibration.
-/

/-- Three fixed polynomial families with one common rational calibration. -/
structure Program where
  null : ParameterizedPolynomial
  supported : ParameterizedPolynomial
  disagreement : ParameterizedPolynomial

namespace Program

variable (p : Program)

def width : Nat := p.null.registerCount + p.supported.registerCount + p.disagreement.registerCount + 3

def nullAt (i : Fin p.null.registerCount) : Fin p.width :=
  ((i.castAdd p.supported.registerCount).castAdd p.disagreement.registerCount).castAdd 3

def supportAt (i : Fin p.supported.registerCount) : Fin p.width :=
  ((i.natAdd p.null.registerCount).castAdd p.disagreement.registerCount).castAdd 3

def disagreeAt (i : Fin p.disagreement.registerCount) : Fin p.width :=
  (i.natAdd (p.null.registerCount + p.supported.registerCount)).castAdd 3

private def extraAt (i : Fin 3) : Fin p.width :=
  i.natAdd (p.null.registerCount + p.supported.registerCount + p.disagreement.registerCount)

def calibration : Fin p.width := p.nullAt p.null.calibrationRegister
def nullBit : Fin p.width := p.nullAt p.null.switchRegister
def supportBit : Fin p.width := p.supportAt p.supported.switchRegister
def disagreeBit : Fin p.width := p.disagreeAt p.disagreement.switchRegister
private def unit : Fin p.width := p.extraAt 0
def jointBit : Fin p.width := p.extraAt 1
def jointComplement : Fin p.width := p.extraAt 2

private def wires : List (BoundedConstraint p.width) :=
  [.equal (p.supportAt p.supported.calibrationRegister) p.calibration,
   .equal (p.disagreeAt p.disagreement.calibrationRegister) p.calibration,
   .one p.unit,
   .add p.nullBit p.supportBit p.unit,
   .multiply p.supportBit p.disagreeBit p.jointBit,
   .add p.jointBit p.jointComplement p.unit]

def commands : List (BoundedConstraint p.width) :=
  ((p.null.commands.map (BoundedConstraint.rename p.nullAt) ++
    p.supported.commands.map (BoundedConstraint.rename p.supportAt)) ++
    p.disagreement.commands.map (BoundedConstraint.rename p.disagreeAt)) ++ p.wires

def bitRate (bit : Bool) : BoundedRate := if bit then SwitchedCircuit.one else SwitchedCircuit.zero

def Allowed (rate : BoundedRate) (support disagree : Bool) : Prop :=
  (support = false → p.null.HasRootAt rate) ∧
  (support = true → p.supported.HasRootAt rate) ∧
  (disagree = true → p.disagreement.HasRootAt rate)

structure State (rate : BoundedRate) (support disagree : Bool)
    (values : Fin p.width → BoundedRate) : Prop where
  valid : BoundedCircuit.Solution p.commands values
  pinned : (values p.calibration).val.Equiv rate.val
  nullRead : (values p.nullBit).val.Equiv (bitRate (!support)).val
  supportRead : (values p.supportBit).val.Equiv (bitRate support).val
  disagreeRead : (values p.disagreeBit).val.Equiv (bitRate disagree).val
  jointRead : (values p.jointBit).val.Equiv (bitRate (support && disagree)).val
  complementRead : (values p.jointComplement).val.Equiv (bitRate (!(support && disagree))).val

private theorem nullSolution {values : Fin p.width → BoundedRate}
    (valid : BoundedCircuit.Solution p.commands values) :
    BoundedCircuit.Solution p.null.commands (values ∘ p.nullAt) := by
  intro req member
  apply (BoundedConstraint.holds_rename p.nullAt (fun i => (values i).val) req).mp
  apply valid
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨req, member, rfl⟩)))

private theorem supportSolution {values : Fin p.width → BoundedRate}
    (valid : BoundedCircuit.Solution p.commands values) :
    BoundedCircuit.Solution p.supported.commands (values ∘ p.supportAt) := by
  intro req member
  apply (BoundedConstraint.holds_rename p.supportAt (fun i => (values i).val) req).mp
  apply valid
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨req, member, rfl⟩)))

private theorem disagreeSolution {values : Fin p.width → BoundedRate}
    (valid : BoundedCircuit.Solution p.commands values) :
    BoundedCircuit.Solution p.disagreement.commands (values ∘ p.disagreeAt) := by
  intro req member
  apply (BoundedConstraint.holds_rename p.disagreeAt (fun i => (values i).val) req).mp
  apply valid
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨req, member, rfl⟩))

private theorem wireSolution {values : Fin p.width → BoundedRate}
    (valid : BoundedCircuit.Solution p.commands values) :
    BoundedCircuit.Solution p.wires values :=
  fun req member => valid req (List.mem_append_right _ member)

private theorem canonicalBranch (problem : ParameterizedPolynomial) (rate : BoundedRate)
    (enabled : Bool) (root : enabled = true → problem.HasRootAt rate) :
    ∃ values : Fin problem.registerCount → BoundedRate,
      BoundedCircuit.Solution problem.commands values ∧
      (values problem.calibrationRegister).val.Equiv rate.val ∧
      (values problem.switchRegister).val.Equiv (bitRate enabled).val := by
  cases enabled
  · exact ⟨(problem.baseline rate).read, (problem.baseline rate).read_correct,
      (problem.baseline rate).read_pinned, problem.baseline_disabled rate⟩
  · obtain ⟨fit, one⟩ := problem.exists_enabled rate (root rfl)
    exact ⟨fit.read, fit.read_correct, fit.read_pinned, one⟩

private theorem sumComplement (left right total : QProb) (bit : Bool)
    (rightBit : right.Equiv (bitRate bit).val) (totalOne : total.Equiv QProb.one)
    (sum : (left.add right).Equiv total) : left.Equiv (bitRate (!bit)).val := by
  have expected : ((bitRate (!bit)).val.add (bitRate bit).val).Equiv QProb.one := by
    cases bit <;> decide
  exact QProb.add_cancel_right
    (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm rightBit))
      (QProb.equiv_trans sum (QProb.equiv_trans totalOne (QProb.equiv_symm expected))))

theorem allowed_of_state {rate : BoundedRate} {support disagree : Bool} {values : Fin p.width → BoundedRate}
    (state : p.State rate support disagree values) : p.Allowed rate support disagree := by
  have wire := p.wireSolution state.valid
  have supportPin : (values (p.supportAt p.supported.calibrationRegister)).val.Equiv rate.val :=
    QProb.equiv_trans (wire _ List.mem_cons_self) state.pinned
  have disagreementPin : (values (p.disagreeAt p.disagreement.calibrationRegister)).val.Equiv rate.val :=
    QProb.equiv_trans (wire _ (List.mem_cons_of_mem _ List.mem_cons_self)) state.pinned
  refine ⟨fun no => ?_, fun yes => ?_, fun yes => ?_⟩
  · subst support
    exact p.null.root_of_enabled rate (p.nullSolution state.valid) state.pinned state.nullRead
  · subst support
    exact p.supported.root_of_enabled rate (p.supportSolution state.valid) supportPin state.supportRead
  · subst disagree
    exact p.disagreement.root_of_enabled rate (p.disagreeSolution state.valid) disagreementPin state.disagreeRead

theorem classify (rate : BoundedRate) (values : Fin p.width → BoundedRate)
    (valid : BoundedCircuit.Solution p.commands values) (pinned : (values p.calibration).val.Equiv rate.val) :
    ∃ support disagree, p.State rate support disagree values ∧ p.Allowed rate support disagree := by
  have wire := p.wireSolution valid
  have one : (values p.unit).val.Equiv QProb.one :=
    wire _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have sum : ((values p.nullBit).val.add (values p.supportBit).val).Equiv (values p.unit).val :=
    wire _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have product : ((values p.supportBit).val.mul (values p.disagreeBit).val).Equiv (values p.jointBit).val :=
    wire _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  have complement : ((values p.jointBit).val.add (values p.jointComplement).val).Equiv (values p.unit).val :=
    wire _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have supportCase : ∃ bit, (values p.supportBit).val.Equiv (bitRate bit).val := by
    rcases p.supported.switch_cases (p.supportSolution valid) with zero | unit
    · exact ⟨false, zero⟩
    · exact ⟨true, unit⟩
  have disagreeCase : ∃ bit, (values p.disagreeBit).val.Equiv (bitRate bit).val := by
    rcases p.disagreement.switch_cases (p.disagreeSolution valid) with zero | unit
    · exact ⟨false, zero⟩
    · exact ⟨true, unit⟩
  obtain ⟨support, supportRead⟩ := supportCase
  obtain ⟨disagree, disagreeRead⟩ := disagreeCase
  have nullRead := sumComplement _ _ _ support supportRead one sum
  have expectedProduct : ((bitRate support).val.mul (bitRate disagree).val).Equiv
      (bitRate (support && disagree)).val := by cases support <;> cases disagree <;> decide
  have jointRead := QProb.equiv_trans (QProb.equiv_symm product)
    (QProb.equiv_trans (QProb.mul_congr supportRead disagreeRead) expectedProduct)
  have swapped := QProb.equiv_trans (QProb.add_comm _ _) complement
  have complementRead := sumComplement _ _ _ (support && disagree) jointRead one swapped
  let state : p.State rate support disagree values :=
    ⟨valid, pinned, nullRead, supportRead, disagreeRead, jointRead, complementRead⟩
  exact ⟨support, disagree, state, p.allowed_of_state state⟩

private theorem renamedSolution {n : Nat} {values : Fin p.width → BoundedRate}
    (block : List (BoundedConstraint n)) (bank : Fin n → BoundedRate)
    (place : Fin n → Fin p.width) (read : ∀ i, values (place i) = bank i)
    (valid : BoundedCircuit.Solution block bank) :
    BoundedCircuit.Solution (block.map (BoundedConstraint.rename place)) values := by
  intro req member
  obtain ⟨original, listed, rfl⟩ := List.mem_map.mp member
  apply (BoundedConstraint.holds_rename place _ original).mpr
  have same : (fun i => (values i).val) ∘ place = fun i => (bank i).val :=
    funext (fun i => congrArg Subtype.val (read i))
  rw [same]
  exact valid original listed

theorem realize (rate : BoundedRate) (support disagree : Bool) (allowed : p.Allowed rate support disagree) :
    ∃ values, p.State rate support disagree values := by
  obtain ⟨nBank, nValid, nPin, nFlag⟩ := canonicalBranch p.null rate (!support)
    (fun on => allowed.1 (by cases support <;> simp_all))
  obtain ⟨pBank, pValid, pPin, pFlag⟩ := canonicalBranch p.supported rate support allowed.2.1
  obtain ⟨dBank, dValid, dPin, dFlag⟩ := canonicalBranch p.disagreement rate disagree allowed.2.2
  let aux : Fin 3 → BoundedRate := Fin.cases SwitchedCircuit.one (Fin.cases
    (bitRate (support && disagree)) (fun _ => bitRate (!(support && disagree))))
  let values : Fin p.width → BoundedRate := Fin.addCases
    (Fin.addCases (Fin.addCases nBank pBank) dBank) aux
  have readNull (i) : values (p.nullAt i) = nBank i := by
    simp only [values, nullAt, Fin.addCases_left]
  have readSupport (i) : values (p.supportAt i) = pBank i := by
    simp only [values, supportAt, Fin.addCases_left, Fin.addCases_right]
  have readDisagree (i) : values (p.disagreeAt i) = dBank i := by
    simp only [values, disagreeAt, Fin.addCases_left, Fin.addCases_right]
  have readExtra (i) : values (p.extraAt i) = aux i := by
    simp only [values, extraAt, Fin.addCases_right]
  have pinned : (values p.calibration).val.Equiv rate.val := by
    unfold calibration
    rw [readNull]
    exact nPin
  have nRead : (values p.nullBit).val.Equiv (bitRate (!support)).val := by
    unfold nullBit
    rw [readNull]
    exact nFlag
  have pRead : (values p.supportBit).val.Equiv (bitRate support).val := by
    unfold supportBit
    rw [readSupport]
    exact pFlag
  have dRead : (values p.disagreeBit).val.Equiv (bitRate disagree).val := by
    unfold disagreeBit
    rw [readDisagree]
    exact dFlag
  have unitRead : values p.unit = SwitchedCircuit.one := readExtra 0
  have jointRead : values p.jointBit = bitRate (support && disagree) := readExtra 1
  have compRead : values p.jointComplement = bitRate (!(support && disagree)) := readExtra 2
  refine ⟨values, ⟨?_, pinned, nRead, pRead, dRead,
    jointRead ▸ QProb.equiv_refl _, compRead ▸ QProb.equiv_refl _⟩⟩
  intro req member
  rcases List.mem_append.mp member with programs | edge
  · rcases List.mem_append.mp programs with firstTwo | last
    · rcases List.mem_append.mp firstTwo with nullBlock | supportBlock
      · exact p.renamedSolution _ _ _ readNull nValid _ nullBlock
      · exact p.renamedSolution _ _ _ readSupport pValid _ supportBlock
    · exact p.renamedSolution _ _ _ readDisagree dValid _ last
  · simp only [wires, List.mem_cons, List.not_mem_nil, or_false] at edge
    rcases edge with rfl | rfl | rfl | rfl | rfl | rfl
    · change (values (p.supportAt p.supported.calibrationRegister)).val.Equiv (values p.calibration).val
      rw [readSupport]
      exact QProb.equiv_trans pPin (QProb.equiv_symm pinned)
    · change (values (p.disagreeAt p.disagreement.calibrationRegister)).val.Equiv (values p.calibration).val
      rw [readDisagree]
      exact QProb.equiv_trans dPin (QProb.equiv_symm pinned)
    · change (values p.unit).val.Equiv QProb.one
      rw [unitRead]
      exact QProb.equiv_refl _
    · change ((values p.nullBit).val.add (values p.supportBit).val).Equiv (values p.unit).val
      rw [unitRead]
      refine QProb.equiv_trans (QProb.add_congr nRead pRead) ?_
      cases support <;> decide
    · change ((values p.supportBit).val.mul (values p.disagreeBit).val).Equiv (values p.jointBit).val
      rw [jointRead]
      refine QProb.equiv_trans (QProb.mul_congr pRead dRead) ?_
      cases support <;> cases disagree <;> decide
    · change ((values p.jointBit).val.add (values p.jointComplement).val).Equiv (values p.unit).val
      rw [jointRead, compRead, unitRead]
      cases support <;> cases disagree <;> decide

private theorem register_injective {left right : Fin p.width}
    (same : RegisterWiring.register p.commands.length left = RegisterWiring.register p.commands.length right) :
    left = right := by
  apply Fin.ext
  have observed := congrArg Fin.val same
  change 3 * left.val + 0 = 3 * right.val + 0 at observed
  omega

private def tests (first second : Fin p.width) (apart : first ≠ second) :
    TestedArms 2 (RegisterWiring.count p.width p.commands.length) where
  index := fun i => RegisterWiring.register p.commands.length (Fin.cases first (fun _ => second) i)
  injective := by
    intro i j equal
    have both : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases both i with rfl | rfl <;> rcases both j with rfl | rfl
    · rfl
    · exact False.elim (apart (p.register_injective equal))
    · exact False.elim (apart (p.register_injective equal.symm))
    · rfl

def supportArms : TestedArms 2 (RegisterWiring.count p.width p.commands.length) :=
  p.tests p.supportBit p.nullBit (by
    intro equal
    have read := congrArg Fin.val equal
    change p.null.registerCount + p.supported.switchRegister.val = p.null.switchRegister.val at read
    have fits := p.null.switchRegister.isLt
    omega)

def jointArms : TestedArms 2 (RegisterWiring.count p.width p.commands.length) :=
  p.tests p.jointBit p.jointComplement (by
    intro equal
    have read := congrArg Fin.val equal
    change p.null.registerCount + p.supported.registerCount + p.disagreement.registerCount + 1 =
      p.null.registerCount + p.supported.registerCount + p.disagreement.registerCount + 2 at read
    omega)

end Program

end Thesis.Causality.ResponseParityMeasurement.ConditionalProgram
