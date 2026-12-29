import Thesis.Probability.FiniteProductBlocks
import Thesis.Probability.FiniteRecordSupport
import Thesis.Probability.FiniteRecordAlmostSure

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

/-!
# Measure products of response parity rates

Each binary response has two rows on the same unit. The observed report
either certifies a specified parity at all measured coordinates, or names
one coordinate with the opposite parity. It includes the corresponding
zero-setting outputs. Thus two supported setting rows suffice to check
the report on every positive-mass unit. The reporter can use arbitrary
private randomness encoded in the unit; no reporting rule is assumed.
-/

abbrev Word (count : Nat) := Fin count → Bool

/-- A false parity means the two rows agree, and a true parity means
they differ. The demand can therefore select either a rate or its complement. -/
def passes (demand : Bool) (response : Bool → Bool) : Bool :=
  Bool.xor (response false) (response true) == demand

inductive Report (count : Nat) where
  | all (atZero : Word count)
  | failure (index : Fin count) (atZero : Bool)

abbrev Route (count : Nat) := Option (Fin count)

variable {count : Nat}

def Report.route : Report count → Route count
  | .all _ => none
  | .failure index _ => some index

def Route.HonestOn (route : Route count) (active demand parity : Word count) : Prop :=
  match route with
  | none => ∀ i, active i = true → parity i = demand i
  | some i => active i = true ∧ parity i = !demand i

abbrev Observation (count : Nat) := Word count × Report count

variable {count : Nat}

def Report.isAll : Report count → Bool
  | .all _ => true
  | .failure _ _ => false

/-- Check only the claims made by the displayed report. A failure report
leaves every response other than its named coordinate unrestricted. -/
def Report.accepts (demand setting replies : Word count) : Report count → Bool
  | .all atZero =>
      (List.finRange count).all (fun i => replies i == Bool.xor (atZero i) (setting i && demand i))
  | .failure i atZero =>
      replies i == Bool.xor atZero (setting i && !demand i)

/-- Test the claims for one menu entry. Only selected coordinates can
justify a failure report. Unmeasured replies contribute no constraint. -/
def Report.acceptsOn (active demand setting replies : Word count) : Report count → Bool
  | .all atZero =>
      (List.finRange count).all (fun i => !active i ||
        (replies i == Bool.xor (atZero i) (setting i && demand i)))
  | .failure i atZero =>
      active i && (replies i == Bool.xor atZero (setting i && !demand i))

structure Panel (Ω : Type u) (count : Nat) where
  prior : FiniteProbRecord Ω
  response : Ω → Fin count → Bool → Bool
  report : Ω → Report count

def Panel.observe (panel : Panel Ω count) (setting : Word count) (unit : Ω) : Observation count :=
  ((fun i => panel.response unit i (setting i)), panel.report unit)

def Panel.allPass (panel : Panel Ω count) (demand : Word count) : Event Ω :=
  fun unit => (List.finRange count).all (fun i => passes (demand i) (panel.response unit i))

/-- The probability-zero test rules out an inconsistent report at every
positive-mass unit, even if some listed units have zero weight. -/
private theorem onPositiveAtom_of_zero (record : FiniteProbRecord Ω) (event : Event Ω)
    (zero : (record.probVal event).num = 0) {unit : Ω} {weight : Nat}
    (listed : (unit, weight) ∈ record.atoms) (positive : 0 < weight) :
    event unit = false := by
  cases selected : event unit
  · rfl
  · have mass := (eventMass_pos_iff_exists_atom record.atoms event).mpr
      ⟨(unit, weight), listed, positive, selected⟩
    change eventMass record.atoms event = 0 at zero
    rw [zero] at mass
    exact False.elim (Nat.lt_irrefl 0 mass)

/-- Events that agree at each positive-weight atom have equal mass. -/
theorem probVal_congr_on_atoms (record : FiniteProbRecord Ω) (left right : Event Ω)
    (same : ∀ unit weight, (unit, weight) ∈ record.atoms → 0 < weight → left unit = right unit) :
    (record.probVal left).Equiv (record.probVal right) := by
  let difference : Event Ω := fun unit => !(left unit == right unit)
  have noDifference : ¬ record.EventPositive difference := by
    intro positive
    obtain ⟨⟨unit, weight⟩, listed, weightPositive, selected⟩ :=
      (eventMass_pos_iff_exists_atom record.atoms difference).mp positive
    simp [difference, same unit weight listed weightPositive] at selected
  have full := (probVal_one_iff_complement_not_positive record (fun unit => !difference unit)).mpr
    (by simpa only [Bool.not_not] using noDifference)
  apply record.probVal_congr_on_probability_one (fun unit => !difference unit) left right full
  intro unit agrees
  exact beq_iff_eq.mp (by simpa only [difference, Bool.not_not] using agrees)

private theorem pass_of_rows {d a b s : Bool} (atZero : (a == Bool.xor s (false && d)) = true)
    (atOne : (b == Bool.xor s (true && d)) = true) : passes d (fun x => if x then b else a) = true := by
  cases d <;> cases a <;> cases b <;> cases s <;> simp_all [passes]

private theorem fail_of_rows {d a b s : Bool} (atZero : (a == Bool.xor s (false && !d)) = true)
    (atOne : (b == Bool.xor s (true && !d)) = true) : passes d (fun x => if x then b else a) = false := by
  cases d <;> cases a <;> cases b <;> cases s <;> simp_all [passes]

/-- Every fitting reporter has the same all-report mass as the true
joint passing event. Two setting rows with zero violations force the
pointwise equivalence on positive support. -/
theorem Panel.reportMass_eq_passMass (panel : Panel Ω count) (demand : Word count)
    (zero : ∀ setting, (panel.prior.probVal (fun unit =>
      !((panel.report unit).accepts demand setting (panel.observe setting unit).1))).num = 0) :
    (panel.prior.probVal (fun unit => (panel.report unit).isAll)).Equiv
      (panel.prior.probVal (panel.allPass demand)) := by
  apply probVal_congr_on_atoms
  intro unit weight listed positive
  have valid (setting : Word count) :
      (panel.report unit).accepts demand setting (panel.observe setting unit).1 = true := by
    have result := onPositiveAtom_of_zero panel.prior _ (zero setting) listed positive
    change (!(panel.report unit).accepts demand setting (panel.observe setting unit).1) = false at result
    cases value : (panel.report unit).accepts demand setting (panel.observe setting unit).1 <;> simp_all
  have atZero := valid (fun _ => false)
  have atOne := valid (fun _ => true)
  cases selected : panel.report unit with
  | all signs =>
    rw [selected] at atZero atOne
    simp only [Report.accepts, List.all_eq_true] at atZero atOne
    change true = _
    symm
    apply List.all_eq_true.mpr
    intro i member
    have rows : panel.response unit i = fun x => if x then panel.response unit i true else panel.response unit i false := by
      funext x
      cases x <;> rfl
    change passes (demand i) (panel.response unit i) = true
    rw [rows]
    exact pass_of_rows (atZero i member) (atOne i member)
  | failure i sign =>
    rw [selected] at atZero atOne
    change false = _
    cases result : panel.allPass demand unit
    · rfl
    · have passed := List.all_eq_true.mp result i (List.mem_finRange i)
      have rows : panel.response unit i = fun x => if x then panel.response unit i true else panel.response unit i false := by
        funext x
        cases x <;> rfl
      rw [rows] at passed
      have failed := fail_of_rows atZero atOne
      change passes (demand i) (fun x => if x then panel.response unit i true else panel.response unit i false) = false at failed
      rw [failed] at passed
      cases passed

/-- The two setting rows of a response determine its parity. -/
def Panel.parityProfile (panel : Panel Ω count) (unit : Ω) : Word count :=
  fun i => Bool.xor (panel.response unit i false) (panel.response unit i true)

/-- An admitted report names an honest route for every unit of positive mass.
The two levels of each tested arm may occur in different public setting rows. -/
theorem Panel.honest_routeOn (panel : Panel Ω count) (active demand : Word count)
    (checked : Word count → Prop)
    (someRow : ∃ setting, checked setting)
    (levels : ∀ i, active i = true → ∀ value, ∃ setting, checked setting ∧ setting i = value)
    (zero : ∀ setting, checked setting → (panel.prior.probVal (fun unit =>
      !((panel.report unit).acceptsOn active demand setting (panel.observe setting unit).1))).num = 0)
    (unit : Ω) (weight : Nat) (listed : (unit, weight) ∈ panel.prior.atoms) (positive : 0 < weight) :
    (panel.report unit).route.HonestOn active demand (panel.parityProfile unit) := by
  have valid (setting : Word count) (seen : checked setting) :
      (panel.report unit).acceptsOn active demand setting (panel.observe setting unit).1 = true := by
    have result := onPositiveAtom_of_zero panel.prior _ (zero setting seen) listed positive
    change (!(panel.report unit).acceptsOn active demand setting (panel.observe setting unit).1) = false at result
    cases value : (panel.report unit).acceptsOn active demand setting (panel.observe setting unit).1 <;> simp_all
  cases selected : panel.report unit with
  | all signs =>
    intro i enabled
    have promised (value : Bool) :
        (panel.response unit i value == Bool.xor (signs i) (value && demand i)) = true := by
      obtain ⟨setting, seen, valueAt⟩ := levels i enabled value
      have row := valid setting seen
      rw [selected] at row
      have entry := List.all_eq_true.mp row i (List.mem_finRange i)
      simpa only [enabled, Bool.not_true, Bool.false_or, Panel.observe, valueAt] using entry
    change Bool.xor (panel.response unit i false) (panel.response unit i true) = demand i
    exact beq_iff_eq.mp (pass_of_rows (promised false) (promised true))
  | failure i sign =>
    obtain ⟨setting, seen⟩ := someRow
    have row := valid setting seen
    rw [selected] at row
    have enabled : active i = true := (Bool.and_eq_true_iff.mp row).1
    have promised (value : Bool) :
        (panel.response unit i value == Bool.xor sign (value && !demand i)) = true := by
      obtain ⟨setting, seen, valueAt⟩ := levels i enabled value
      have row := valid setting seen
      rw [selected] at row
      have entry := (Bool.and_eq_true_iff.mp row).2
      simpa only [Panel.observe, valueAt] using entry
    refine ⟨enabled, ?_⟩
    change Bool.xor (panel.response unit i false) (panel.response unit i true) = !demand i
    have different := fail_of_rows (promised false) (promised true)
    change (Bool.xor (panel.response unit i false) (panel.response unit i true) == demand i) = false at different
    have complement (a b : Bool) (diff : (a == b) = false) : a = !b := by
      cases a <;> cases b <;> simp_all
    exact complement _ _ different

/-- All reported tests pass precisely when the selected parities hold.
For each selected response only its two setting values are needed.
They may be witnessed in different joint setting rows. -/
theorem Panel.reportMass_eq_passMassOn (panel : Panel Ω count) (active demand : Word count)
    (checked : Word count → Prop)
    (someRow : ∃ setting, checked setting)
    (levels : ∀ i, active i = true → ∀ value, ∃ setting, checked setting ∧ setting i = value)
    (zero : ∀ setting, checked setting → (panel.prior.probVal (fun unit =>
      !((panel.report unit).acceptsOn active demand setting (panel.observe setting unit).1))).num = 0) :
    (panel.prior.probVal (fun unit => (panel.report unit).isAll)).Equiv
      (panel.prior.probVal (fun unit => (List.finRange count).all
        (fun i => !active i || passes (demand i) (panel.response unit i)))) := by
  apply probVal_congr_on_atoms
  intro unit weight listed positive
  have honest := panel.honest_routeOn active demand checked someRow levels zero unit weight listed positive
  cases selected : panel.report unit with
  | all signs =>
    rw [selected] at honest
    change true = _
    symm
    apply List.all_eq_true.mpr
    intro i _
    cases enabled : active i with
    | false => rfl
    | true =>
      change passes (demand i) (panel.response unit i) = true
      exact beq_iff_eq.mpr (honest i enabled)
  | failure i sign =>
    rw [selected] at honest
    have failed : passes (demand i) (panel.response unit i) = false := by
      have differs : panel.parityProfile unit i = !demand i := honest.2
      change (panel.parityProfile unit i == demand i) = false
      rw [differs]
      cases demand i <;> rfl
    change false = _
    cases pass : (List.finRange count).all (fun i => !active i || passes (demand i) (panel.response unit i))
    · rfl
    · have passed := List.all_eq_true.mp pass i (List.mem_finRange i)
      have enabled : active i = true := honest.1
      rw [enabled, failed] at passed
      cases passed

/-- The factor form of a panel leaves its reporting function arbitrary.
Each response sees only its own source. The reporter can inspect all
source values, and also has an independent private draw. -/
def independentPanel {Value : Fin count → Type u}
    (factors : (i : Fin count) → FiniteProbRecord (Value i))
    (privateNoise : FiniteProbRecord Noise)
    (response : (i : Fin count) → Value i → Bool → Bool)
    (report : (FiniteProduct.Assignment count Value × Noise) → Report count) :
    Panel (FiniteProduct.Assignment count Value × Noise) count where
  prior := (FiniteProduct.record count Value factors).product privateNoise
  response := fun unit i => response i (unit.1 i)
  report := report

/-- All-report frequency is precisely a product of one-rate probabilities
for independent sources, whatever mechanism produced the reports. -/
theorem independentPanel_reportMass_eq_product {Value : Fin count → Type u}
    (factors : (i : Fin count) → FiniteProbRecord (Value i))
    (privateNoise : FiniteProbRecord Noise)
    (response : (i : Fin count) → Value i → Bool → Bool)
    (report : (FiniteProduct.Assignment count Value × Noise) → Report count)
    (demand : Word count)
    (zero : let panel := independentPanel factors privateNoise response report
      ∀ setting, (panel.prior.probVal (fun unit =>
        !((panel.report unit).accepts demand setting (panel.observe setting unit).1))).num = 0) :
    let panel := independentPanel factors privateNoise response report
    (panel.prior.probVal (fun unit => (panel.report unit).isAll)).Equiv
      (FiniteProduct.qProduct count (fun i => (factors i).probVal
        (fun value => passes (demand i) (response i value)))) := by
  let panel := independentPanel factors privateNoise response report
  let tests : (i : Fin count) → Value i → Bool :=
    fun i value => passes (demand i) (response i value)
  let rectangle := FiniteProduct.rectangularEvent count Value tests
  refine QProb.equiv_trans (panel.reportMass_eq_passMass demand zero) ?_
  have event_eq (unit : FiniteProduct.Assignment count Value × Noise) :
      panel.allPass demand unit = (rectangle unit.1 && topEvent unit.2) := by
    rw [show topEvent unit.2 = true from rfl, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    change ((List.finRange count).all (fun i => tests i (unit.1 i)) = true) ↔ _
    simp only [List.all_eq_true, FiniteProduct.rectangularEvent_eq_true_iff, rectangle]
    exact ⟨fun holds i => holds i (List.mem_finRange i), fun holds i _ => holds i⟩
  refine QProb.equiv_trans (panel.prior.probVal_congr _ _ event_eq) ?_
  have independent := (FiniteProduct.record count Value factors).product_probVal privateNoise rectangle topEvent
  exact QProb.equiv_trans independent (QProb.equiv_trans (QProb.mul_congr
    (FiniteProduct.record_rectangular_probVal count Value factors tests) privateNoise.normalization)
    (QProb.mul_one _))

/-- A zero violation in the joint record entails zero violations in
each supported setting row when the setting is sampled independently
of the units. This also applies to checking two factual output copies. -/
theorem zero_at_supported_setting [DecidableEq Setting]
    (settings : FiniteProbRecord Setting) (units : FiniteProbRecord Ω)
    (violation : Setting → Event Ω) (setting : Setting)
    (support : settings.EventPositive (singletonEvent setting))
    (zero : ((settings.product units).probVal (fun pair => violation pair.1 pair.2)).num = 0) :
    (units.probVal (violation setting)).num = 0 := by
  let row : Event (Setting × Ω) :=
    fun pair => singletonEvent setting pair.1 && violation setting pair.2
  have inside (pair : Setting × Ω) : row pair = true → violation pair.1 pair.2 = true := by
    intro selected
    obtain ⟨same, bad⟩ := Bool.and_eq_true_iff.mp selected
    have equals : pair.1 = setting := of_decide_eq_true same
    simpa only [equals] using bad
  have rowZero : ((settings.product units).probVal row).num = 0 := by
    change eventMass (settings.product units).atoms row = 0
    have bound := eventMass_mono (settings.product units).atoms row (fun pair => violation pair.1 pair.2) inside
    change eventMass (settings.product units).atoms (fun pair => violation pair.1 pair.2) = 0 at zero
    rw [zero] at bound
    exact Nat.eq_zero_of_le_zero bound
  have productZero := (QProb.equiv_num_zero_iff
    (settings.product_probVal units (singletonEvent setting) (violation setting))).mp rowZero
  change (settings.probVal (singletonEvent setting)).num * (units.probVal (violation setting)).num = 0 at productZero
  rcases Nat.mul_eq_zero.mp productZero with empty | noViolation
  · exact False.elim (Nat.ne_of_gt support empty)
  · exact noViolation

/-- Two observed output copies agree at both supported settings on
each positive unit. A split setting therefore compares the two rows of
one response, as a hard intervention in a single world. -/
theorem copiedInput_eq_parity (prior : FiniteProbRecord Ω) (first second : Ω → Bool → Bool)
    (factual : ∀ setting, (prior.probVal (fun unit => !(first unit setting == second unit setting))).num = 0)
    (demand : Bool) :
    (prior.probVal (fun unit => (Bool.xor (first unit false) (second unit true)) == demand)).Equiv
      (prior.probVal (fun unit => passes demand (first unit))) := by
  apply probVal_congr_on_atoms
  intro unit weight listed positive
  have row := onPositiveAtom_of_zero prior _ (factual true) listed positive
  change (!(first unit true == second unit true)) = false at row
  have equal : first unit true = second unit true := beq_iff_eq.mp (by
    cases found : (first unit true == second unit true) <;> simp_all)
  rw [← equal]
  rfl

end Thesis.Causality.ResponseParityMeasurement
