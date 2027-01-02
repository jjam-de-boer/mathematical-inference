import Thesis.CausalTransport.ResponseParityConditionalPanel
import Thesis.Probability.FiniteUniformProduct

namespace Thesis.Causality.ResponseParityMeasurement.ConditionalProgram.Program

open Probability FiniteProbRecord RegisterWiring QualitativeTies CalibratedReporterEvidence
open MenuNative.PairedReadout (arm)
open PairedReporterRouting (switchPass reporterEvent)

variable {p : Program} {rate : BoundedRate}

attribute [local irreducible] Program.commands

/-!
# Read support and conditional value separately

The two decisive events are disjoint because they name different rows.
Given a positive conditioner, the conditional numerator is exactly
the second row's decisive mass. The common selector denominator cancels,
giving zero or one half. A disabled support switch makes both masses
zero and gives no conditional value.
-/

theorem reference_eventPositive_iff (p : Program) (left right : BoundedRate)
    (event : Event p.signature.Assignment) :
    (p.reference left).EventPositive event ↔ (p.reference right).EventPositive event := by
  let leftBase := p.baseLaw left
  let rightBase := p.baseLaw right
  let leftJoint := ReporterRouting.withFirstRow leftBase p.jointArms
  let rightJoint := ReporterRouting.withFirstRow rightBase p.jointArms
  obtain ⟨active, demand, reports⟩ := ReporterRouting.withFirstRow_support leftBase rightBase p.jointArms
    (BoundedCircuit.calibrated_active_eq p.commands p.calibration left right)
    (BoundedCircuit.calibrated_demand_eq p.commands p.calibration left right)
    (BoundedCircuit.calibrated_reports_support_eq p.commands p.calibration left right)
  obtain ⟨allActive, allDemand, allReports⟩ :=
    ReporterRouting.withFirstRow_support leftJoint rightJoint p.supportArms active demand reports
  let attach := MenuNative.PairedReadout.attach p.defaultMenu p.firstCopy p.secondCopy p.proxy
  let l := MenuNative.reference p.defaultMenu (p.law left)
  let r := MenuNative.reference p.defaultMenu (p.law right)
  have contextSame : (p.law left).context = (p.law right).context := rfl
  change (l.map attach).EventPositive event ↔ (r.map attach).EventPositive event
  refine (map_eventPositive_iff l attach event).trans ?_
  exact (MenuNative.reference_eventPositive_iff_of_support p.defaultMenu (p.law left) (p.law right)
    contextSame allActive allDemand allReports (fun old => event (attach old))).trans
      (map_eventPositive_iff r attach event).symm

theorem reference_support_eq (p : Program) (left right : BoundedRate) :
    (p.reference left).support = (p.reference right).support := by
  funext assignment
  apply Bool.eq_iff_iff.mpr
  simp only [support, decide_eq_true_eq]
  exact p.reference_eventPositive_iff left right (singletonEvent assignment)

private def rowWeight (p : Program) : QProb :=
  ⟨1, BoundedCircuit.calibratedMenuCount p.commands + 2, by omega⟩

private theorem uniformSelector_mass {menus : Nat} (defaultMenu row : Fin menus) :
    ((MenuLaw.uniformSelector defaultMenu).probVal (singletonEvent row)).Equiv
      ⟨1, menus, Nat.zero_lt_of_lt defaultMenu.isLt⟩ := by
  have mass := eventMass_unit_singleton (List.finRange menus) (finRange_nodup _) row (List.mem_finRange row)
  change eventMass ((List.finRange menus).map (fun i => (i, 1))) (singletonEvent row) * menus = 1 * menus
  rw [mass]

private theorem selector_mass (p : Program) (rate : BoundedRate) (side : Bool) :
    ((p.law rate).selector.probVal (singletonEvent (p.row side))).Equiv p.rowWeight :=
  uniformSelector_mass p.defaultMenu (p.row side)

private theorem active_row (p : Program) (rate : BoundedRate) (side : Bool) :
    (p.law rate).active (p.row side) = (p.reporterArms side).active := by cases side <;> rfl

private theorem demand_row (p : Program) (rate : BoundedRate) (side : Bool) (slot : Fin 2) :
    (p.law rate).demand (p.row side) ((p.reporterArms side).index slot) = true := by cases side <;> rfl

private theorem reports_row (p : Program) (rate : BoundedRate) (side : Bool) :
    (p.law rate).reports (p.row side) = ReporterRouting.reports.map (p.reporterArms side).reportRoute := by
  cases side <;> rfl

/-- The probability of each decisive report is fixed by the rate of its
first parity arm. The companion arm's rate follows from the joint quota. -/
theorem decisive_mass (fit : p.NativeFit rate) (side enabled : Bool)
    (switchRate : (MultiplicationGate.armRate (allocation fit).factors ((p.reporterArms side).index 0)).Equiv
      (switchPass enabled)) :
    (fit.val.model.interventionalValue p.intervention (p.decisive side)).Equiv
      (p.rowWeight.mul (reporterEvent enabled)) := by
  have quotas := ReporterRouting.rowQuotas (p.reporterArms side)
  have read := calibratedSplitReporterMass p.defaultMenu (p.reporterArms side)
    p.firstCopy p.secondCopy p.proxy side p.copy_away p.distinct_copies (p.reporter_copy side) rfl fit.val.model
    fit.property fit.val.projected (p.admissible rate)
    (p.row side) (p.active_row rate side) (p.demand_row rate side)
    enabled switchRate
    (by rw [p.reports_row rate side]; exact quotas.1) (by rw [p.reports_row rate side]; exact quotas.2)
  exact QProb.equiv_trans read (QProb.mul_congr (p.selector_mass rate side) (QProb.equiv_refl _))

theorem encoded_switchPass (enabled : Bool) :
    (RegisterRate.encode (bitRate enabled).val).Equiv (switchPass enabled) := by
  cases enabled <;> decide

private theorem selected_of_decisive (p : Program) (side : Bool) (sample : p.signature.Assignment)
    (yes : p.decisive side sample = true) : p.selected sample = p.row side :=
  MenuNative.PairedReadout.selected_of_decisiveReport p.defaultMenu p.proxy (p.readout side)
    (p.row side) (some ((p.reporterArms side).index 0)) sample yes

private theorem different_rows (p : Program) : p.row false ≠ p.row true := by
  intro same
  have values := congrArg Fin.val same
  cases values

private theorem decisive_disjoint (p : Program) : disjoint (p.decisive false) (p.decisive true) :=
  fun sample left right => p.different_rows ((p.selected_of_decisive false sample left).symm.trans
    (p.selected_of_decisive true sample right))

private theorem selected_joint_event {Ω : Type} {menus : Nat} (select : Ω → Fin menus)
    (firstRow secondRow : Fin menus) (different : firstRow ≠ secondRow)
    (first second : Event Ω) (atFirst : ∀ sample, first sample = true → select sample = firstRow)
    (atSecond : ∀ sample, second sample = true → select sample = secondRow) (sample : Ω) :
    ((first sample || second sample) && singletonEvent secondRow (select sample)) = second sample := by
  cases joint : second sample
  · cases base : first sample
    · rfl
    · have no : singletonEvent secondRow (select sample) = false :=
        decide_eq_false (fun same => different ((atFirst sample base).symm.trans same))
      rw [no]
      rfl
  · have yes : singletonEvent secondRow (select sample) = true :=
      decide_eq_true (atSecond sample joint)
    rw [yes, Bool.or_true, Bool.and_true]

private theorem joint_event (p : Program) (sample : p.signature.Assignment) :
    (p.query.evidence sample && p.query.event sample) = p.decisive true sample :=
  selected_joint_event p.selected (p.row false) (p.row true) p.different_rows
    (p.decisive false) (p.decisive true) (p.selected_of_decisive false) (p.selected_of_decisive true) sample

def half : QProb := ⟨1, 2, by decide⟩
def branchValue (disagree : Bool) : QProb := if disagree then half else QProb.zero

private theorem conditional_of_disjoint_reports {Ω : Type} (actual : FiniteProbRecord Ω)
    (firstEvent secondEvent target : Event Ω) (disjointReports : disjoint firstEvent secondEvent)
    (joint : ∀ sample, (union firstEvent secondEvent sample && target sample) = secondEvent sample)
    (rows : Nat) (rowsPositive : 0 < rows) (support disagree : Bool)
    (first : (actual.probVal firstEvent).Equiv ((QProb.mk 1 rows rowsPositive).mul (reporterEvent support)))
    (second : (actual.probVal secondEvent).Equiv
      ((QProb.mk 1 rows rowsPositive).mul (reporterEvent (support && disagree)))) :
    (actual.EventPositive (union firstEvent secondEvent) ↔ support = true) ∧
      ∀ positive : actual.EventPositive (union firstEvent secondEvent),
        ((actual.conditionOn (union firstEvent secondEvent) positive).probVal target).Equiv
          (branchValue disagree) := by
  let weight : QProb := ⟨1, rows, rowsPositive⟩
  let a := weight.mul (reporterEvent support)
  let b := weight.mul (reporterEvent (support && disagree))
  have evidence : (actual.probVal (union firstEvent secondEvent)).Equiv (a.add b) :=
    QProb.equiv_trans (actual.probVal_union_disjoint _ _ disjointReports) (QProb.add_congr first second)
  have supported : actual.EventPositive (union firstEvent secondEvent) ↔ support = true := by
    refine (QProb.equiv_num_pos_iff evidence).trans ?_
    cases support
    · simp only [a, b, weight, QProb.add, QProb.mul, reporterEvent, Bool.false_and,
        Bool.false_eq_true, if_false, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.lt_irrefl]
    · refine ⟨fun _ => rfl, fun _ => ?_⟩
      change 0 < 1 * b.den + b.num * a.den
      exact Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one b.den_pos) (Nat.le_add_right _ _)
  refine ⟨supported, fun positive => ?_⟩
  have numerator := QProb.equiv_trans (actual.probVal_congr _ _ joint) second
  have bSupported : 0 < (a.add b).num := (QProb.equiv_num_pos_iff evidence).mp positive
  refine QProb.equiv_trans (actual.conditionOn_probVal _ _ positive)
    (QProb.equiv_trans (QProb.div_congr numerator evidence positive bSupported) ?_)
  have enabled := supported.mp positive
  subst support
  cases disagree <;>
    simp only [a, b, QProb.Equiv, QProb.div, QProb.add, QProb.mul, weight,
      reporterEvent, branchValue, half, QProb.zero, Bool.true_and, if_true, if_false,
      Bool.false_eq_true, Nat.one_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  rw [← Nat.two_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- The two row masses determine support even in the presence of
other compatible models. The supplied support proof only enters
the division in the value statement. -/
theorem branch_readout (fit : p.NativeFit rate) (support disagree : Bool)
    (first : (fit.val.model.interventionalValue p.intervention (p.decisive false)).Equiv
      (p.rowWeight.mul (reporterEvent support)))
    (second : (fit.val.model.interventionalValue p.intervention (p.decisive true)).Equiv
      (p.rowWeight.mul (reporterEvent (support && disagree)))) :
    (p.query.Supported fit.val.model ↔ support = true) ∧
      ∀ positive : p.query.Supported fit.val.model,
        (p.query.value fit.val.model positive).Equiv (branchValue disagree) :=
  conditional_of_disjoint_reports (fit.val.model.interventionalDist p.intervention)
    (p.decisive false) (p.decisive true) p.query.event p.decisive_disjoint p.joint_event
    p.rowWeight.den p.rowWeight.den_pos support disagree first second

/-- Every fitting native model belongs to an admitted arithmetic branch,
and the two report masses give exactly that branch's conditional behavior. -/
theorem classify_native (fit : p.NativeFit rate) :
    ∃ support disagree, p.Allowed rate support disagree ∧
      (p.query.Supported fit.val.model ↔ support = true) ∧
      ∀ positive : p.query.Supported fit.val.model,
        (p.query.value fit.val.model positive).Equiv (branchValue disagree) := by
  let bank := calibratedBank fit
  obtain ⟨support, disagree, state, allowed⟩ := p.classify rate bank.read bank.read_correct bank.read_pinned
  have rateAt (index : Fin p.width) (bit : Bool) (known : (bank.read index).val.Equiv (bitRate bit).val) :=
    QProb.equiv_trans (QProb.equiv_symm (bank.read_encoded index))
      (QProb.equiv_trans (RegisterRate.encode_congr known) (encoded_switchPass bit))
  exact ⟨support, disagree, allowed, branch_readout fit support disagree
    (decisive_mass fit false support (rateAt p.supportBit support state.supportRead))
    (decisive_mass fit true (support && disagree) (rateAt p.jointBit (support && disagree) state.jointRead))⟩

end Thesis.Causality.ResponseParityMeasurement.ConditionalProgram.Program
