import Thesis.CausalTransport.ResponseParityReporterReadout
import Thesis.Probability.FiniteLinearResponse

/-!
# Calibrate the decisive event within a selected report row

Honesty fixes the first-arm failure report on units where only that
arm fails. Subtracting these units from the report's total mass leaves
the part of the row in which the other arm fails too. The product
equation and report quotas make this remainder detect the switch.
-/

namespace Thesis.Causality.ResponseParityMeasurement.PairedReporterRouting

open Probability FiniteProbRecord

variable {count menus : Nat}

private theorem active_arm {arms : TestedArms 2 count} {arm : Fin count}
    (active : arms.active arm = true) : arm = arms.index 0 ∨ arm = arms.index 1 := by
  cases lookup : arms.lookup arm with
  | none => simp [TestedArms.active, lookup] at active
  | some i =>
    have located := (arms.lookup_sound lookup).symm
    have slots : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases slots i with rfl | rfl
    · exact Or.inl located
    · exact Or.inr located

private theorem leftOnly (arms : TestedArms 2 count) (factors : Fin count → FiniteProbRecord Bool) :
    ((FiniteProduct.record count (fun _ => Bool) factors).probVal
      (fun profile => !(profile (arms.index 0)) && profile (arms.index 1))).Equiv
      (((factors (arms.index 0)).probVal (singletonEvent false)).mul
        ((factors (arms.index 1)).probVal (singletonEvent true))) := by
  let bank := FiniteProduct.record count (fun _ => Bool) factors
  let event : Event (Word 2) := fun profile => !(profile 0) && profile 1
  let localFactors := fun i : Fin 2 => factors (arms.index i)
  let tests : Fin 2 → Event Bool := Fin.cases (singletonEvent false) (fun _ => singletonEvent true)
  have readMass := bank.map_probVal arms.read event
  refine QProb.equiv_trans (QProb.equiv_symm readMass) ?_
  refine QProb.equiv_trans (arms.read_probVal factors event) ?_
  have event_eq : event = FiniteProduct.rectangularEvent 2 (fun _ => Bool) tests := by
    funext profile
    change (!(profile 0) && profile 1) =
      (singletonEvent true (profile 1) && (singletonEvent false (profile 0) && true))
    cases first : profile 0 <;> cases second : profile 1 <;> rfl
  rw [event_eq]
  refine QProb.equiv_trans (FiniteProduct.record_rectangular_probVal 2 (fun _ => Bool) localFactors tests) ?_
  let left := (factors (arms.index 0)).probVal (singletonEvent false)
  let right := (factors (arms.index 1)).probVal (singletonEvent true)
  change (right.mul (left.mul QProb.one)).Equiv (left.mul right)
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one left))
    (QProb.mul_comm right left)

theorem decisiveMass {law : MenuLaw count menus} (allocation : MenuAllocation law)
    (menu : Fin menus) (arms : TestedArms 2 count)
    (activeRow : law.active menu = arms.active)
    (demanded : ∀ i, law.demand menu (arms.index i) = true) :
    (((allocation.routing menu).probVal (fun entry => singletonEvent (some (arms.index 0)) entry.2 &&
      !(entry.1 (arms.index 1)))).add
      (((allocation.factors (arms.index 0)).probVal (singletonEvent false)).mul
        ((allocation.factors (arms.index 1)).probVal (singletonEvent true)))).Equiv
      ((law.reports menu).probVal (singletonEvent (some (arms.index 0)))) := by
  let row := allocation.routing menu
  let named : Event (Word count × Route count) := fun entry =>
    singletonEvent (some (arms.index 0)) entry.2
  let decisive : Event (Word count × Route count) := fun entry =>
    named entry && !(entry.1 (arms.index 1))
  let only : Event (Word count × Route count) := fun entry =>
    named entry && entry.1 (arms.index 1)
  let profile : Event (Word count) := fun word => !(word (arms.index 0)) && word (arms.index 1)
  have selected (i : Fin 2) : law.active menu (arms.index i) = true := by
    rw [activeRow]
    simp [TestedArms.active, arms.lookup_index]
  have forced : (row.probVal only).Equiv (row.probVal (fun entry => profile entry.1)) := by
    apply probVal_congr_on_atoms
    intro entry weight listed positive
    have honest := allocation.honest menu (entry, weight) listed positive
    change (decide (entry.2 = some (arms.index 0)) && entry.1 (arms.index 1)) =
      (!(entry.1 (arms.index 0)) && entry.1 (arms.index 1))
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, Bool.not_eq_true']
    constructor
    · rintro ⟨label, live⟩
      rw [label] at honest
      exact ⟨honest.2.trans (by rw [demanded]; rfl), live⟩
    · rintro ⟨fail, live⟩
      refine ⟨?_, live⟩
      cases label : entry.2 with
      | none =>
        rw [label] at honest
        have impossible := honest (arms.index 0) (selected 0)
        rw [demanded, fail] at impossible
        cases impossible
      | some arm =>
        rw [label] at honest
        have activeArm := honest.1
        rw [activeRow] at activeArm
        rcases active_arm activeArm with left | right
        · exact congrArg some left
        · have impossible := honest.2
          rw [right, demanded, live] at impossible
          cases impossible
  have mapped := row.map_probVal Prod.fst profile
  have independent := allocation.parityMarginal menu profile
  have forcedMass := QProb.equiv_trans forced
    (QProb.equiv_trans (QProb.equiv_symm mapped)
      (QProb.equiv_trans (QProb.equiv_symm independent) (leftOnly arms allocation.factors)))
  have split : (row.probVal named).Equiv ((row.probVal decisive).add (row.probVal only)) := by
    refine QProb.equiv_trans (row.probVal_congr named (union decisive only) (fun entry => ?_)) ?_
    · cases live : entry.1 (arms.index 1) <;> simp [decisive, only, union, live]
    · apply row.probVal_union_disjoint
      intro entry left right
      have dead := (Bool.and_eq_true_iff.mp left).2
      have live := (Bool.and_eq_true_iff.mp right).2
      simp only [live, Bool.not_true] at dead
      cases dead
  have advertised : (row.probVal named).Equiv ((law.reports menu).probVal
      (singletonEvent (some (arms.index 0)))) :=
    QProb.equiv_trans (QProb.equiv_symm (row.map_probVal Prod.snd _))
      (allocation.reportMarginal menu _)
  exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm forcedMass))
    (QProb.equiv_trans (QProb.equiv_symm split) advertised)


def switchPass (enabled : Bool) : QProb := ⟨if enabled then 2 else 1, 16, by decide⟩
private def otherPass (enabled : Bool) : QProb := ⟨if enabled then 1 else 2, 16, by decide⟩
private def switchFailure (enabled : Bool) : QProb := ⟨if enabled then 14 else 15, 16, by decide⟩
def reporterEvent (enabled : Bool) : QProb := ⟨if enabled then 1 else 0, 16, by decide⟩

theorem reporterEvent_of_equations (enabled : Bool) (p other failure actual : QProb)
    (switchRate : p.Equiv (switchPass enabled))
    (allPass : (p.mul other).Equiv ⟨1, 128, by decide⟩)
    (complement : (failure.add p).Equiv QProb.one)
    (report : (actual.add (failure.mul other)).Equiv ⟨15, 128, by decide⟩) :
    actual.Equiv (reporterEvent enabled) := by
  have positive : 0 < (switchPass enabled).num := by cases enabled <;> decide
  have expectedProduct : ((switchPass enabled).mul (otherPass enabled)).Equiv ⟨1, 128, by decide⟩ := by
    cases enabled <;> decide
  have otherEq : other.Equiv (otherPass enabled) :=
    FixedMeasurementArithmetic.mul_cancel_positive positive
      (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_symm switchRate) (QProb.equiv_refl _))
        (QProb.equiv_trans allPass (QProb.equiv_symm expectedProduct)))
  have expectedComplement : ((switchFailure enabled).add (switchPass enabled)).Equiv QProb.one := by
    cases enabled <;> decide
  have failureEq : failure.Equiv (switchFailure enabled) :=
    QProb.add_cancel_right
      (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_symm switchRate))
        (QProb.equiv_trans complement (QProb.equiv_symm expectedComplement)))
  have expectedReport : ((reporterEvent enabled).add ((switchFailure enabled).mul (otherPass enabled))).Equiv
      ⟨15, 128, by decide⟩ := by
    cases enabled <;> decide
  exact QProb.add_cancel_right
    (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _)
      (QProb.mul_congr (QProb.equiv_symm failureEq) (QProb.equiv_symm otherEq)))
      (QProb.equiv_trans report (QProb.equiv_symm expectedReport)))


end Thesis.Causality.ResponseParityMeasurement.PairedReporterRouting

namespace Thesis.Causality.ResponseParityMeasurement.CalibratedReporterEvidence

open Probability FiniteProbRecord
open MenuNative
open MenuNative.PairedReadout (spec pair restricted restricted_projected restricted_fits graph_old arm)
open PairedReporterRouting (decisiveMass reporterEvent_of_equations switchPass reporterEvent)
open PairedReporterReadout (copiedReporterMass)

variable {count menus : Nat}

private theorem boolComplement (record : FiniteProbRecord Bool) :
    ((record.probVal (singletonEvent false)).add (record.probVal (singletonEvent true))).Equiv QProb.one := by
  have covers : union (singletonEvent false) (singletonEvent true) = topEvent := by
    funext value
    cases value <;> rfl
  have disjointCases : disjoint (singletonEvent false) (singletonEvent true) := by
    intro bit first second
    cases bit <;> simp [singletonEvent] at first second
  apply QProb.equiv_trans
    (QProb.equiv_symm (record.probVal_union_disjoint _ _ disjointCases))
  rw [covers]
  exact record.normalization

theorem calibratedAllocationMass {law : MenuLaw count menus} (allocation : MenuAllocation law)
    (products : law.ProductEquations allocation.factors) (menu : Fin menus)
    (arms : TestedArms 2 count) (activeRow : law.active menu = arms.active)
    (demanded : ∀ i, law.demand menu (arms.index i) = true) (enabled : Bool)
    (switchRate : ((allocation.factors (arms.index 0)).probVal (singletonEvent true)).Equiv (switchPass enabled))
    (passReport : ((law.reports menu).probVal Option.isNone).Equiv ⟨1, 128, by decide⟩)
    (leftReport : ((law.reports menu).probVal (singletonEvent (some (arms.index 0)))).Equiv ⟨15, 128, by decide⟩) :
    ((allocation.routing menu).probVal (fun entry => singletonEvent (some (arms.index 0)) entry.2 &&
      !(entry.1 (arms.index 1)))).Equiv (reporterEvent enabled) := by
  let rates := fun arm => (allocation.factors arm).probVal (singletonEvent true)
  let p := rates (arms.index 0)
  let other := rates (arms.index 1)
  have reduced : ((law.reports menu).probVal Option.isNone).Equiv (p.mul other) := by
    refine QProb.equiv_trans (products menu) ?_
    refine QProb.equiv_trans (FiniteProduct.qProduct_congr count
      (right := fun arm => if arms.active arm then rates arm else QProb.one) (fun arm => ?_)) ?_
    · rw [activeRow]
      cases hit : arms.lookup arm with
      | none =>
        simp only [TestedArms.active, hit, Option.isSome_none, Bool.false_eq_true, if_false]
        exact QProb.equiv_refl _
      | some i =>
        have demand : law.demand menu arm = true := by
          rw [← arms.lookup_sound hit, demanded]
        rw [demand]
        exact QProb.equiv_refl _
    · refine QProb.equiv_trans (arms.qProduct_tested rates) ?_
      change (other.mul (p.mul QProb.one)).Equiv (p.mul other)
      exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.mul_one _)) (QProb.mul_comm _ _)
  have allPass := QProb.equiv_trans (QProb.equiv_symm reduced) passReport
  have report := QProb.equiv_trans (decisiveMass allocation menu arms activeRow demanded) leftReport
  exact reporterEvent_of_equations enabled p other _ _ switchRate allPass
    (boolComplement (allocation.factors (arms.index 0))) report

variable (defaultMenu : Fin menus)

theorem calibratedCopiedReporterMass {law : MenuLaw count menus} (arms : TestedArms 2 count) (first second proxy : Fin count) (side : Bool)
    (different : arm first second side ≠ proxy) (testedCopy : arm first second side = arms.index 1) (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv
      ((PairedReadout.reference defaultMenu law first second proxy).probVal event))
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (PairedReadout.graph defaultMenu first second proxy).bidirected i j)
    (admissible : law.Admissible)
    (action : HardIntervention (spec defaultMenu proxy).extendSignature)
    (leftForced : action.value (pair defaultMenu first second proxy side different).leftInput =
      some ((pair defaultMenu first second proxy side different).leftValue false))
    (rightForced : action.value (pair defaultMenu first second proxy side different).rightInput =
      some ((pair defaultMenu first second proxy side different).rightValue true))
    (leftFree : action.value (pair defaultMenu first second proxy side different).leftOutput = none)
    (rightFree : action.value (pair defaultMenu first second proxy side different).rightOutput = none)
    (selectorFree : action.value (selector count).castSucc = none)
    (reporterFree : action.value (reporter count).castSucc = none)
    (menu : Fin menus) (activeRow : law.active menu = arms.active)
    (demanded : ∀ i, law.demand menu (arms.index i) = true) (enabled : Bool)
    (switchRate :
      let old := restricted defaultMenu proxy model
      let oldProjected := fun i j =>
        (restricted_projected defaultMenu proxy model i j).trans
          ((projected i.castSucc j.castSucc).trans (graph_old defaultMenu first second proxy i j))
      ((nativeResponseParities defaultMenu (LatentRootNative.model old) oldProjected (arms.index 0)).probVal
        (singletonEvent true)).Equiv (switchPass enabled))
    (passReport : ((law.reports menu).probVal Option.isNone).Equiv ⟨1, 128, by decide⟩)
    (leftReport : ((law.reports menu).probVal (singletonEvent (some (arms.index 0)))).Equiv ⟨15, 128, by decide⟩) :
    let ext := spec defaultMenu proxy
    let readout := pair defaultMenu first second proxy side different
    (model.interventionalValue action (fun sample =>
      let oldSample := ext.restrictAssignment sample
      (singletonEvent menu (cast (valueSelector count) (oldSample (selector count))) &&
        singletonEvent (some (arms.index 0)) (cast (valueReporter count) (oldSample (reporter count))).route) &&
        readout.readParity false sample)).Equiv
      ((law.selector.probVal (singletonEvent menu)).mul (reporterEvent enabled)) := by
  let old := restricted defaultMenu proxy model
  let oldProjected := fun i j =>
    (restricted_projected defaultMenu proxy model i j).trans
      ((projected i.castSucc j.castSucc).trans (graph_old defaultMenu first second proxy i j))
  let oldFits := restricted_fits defaultMenu law first second proxy model observed
  let allocation := nativeAllocation defaultMenu (LatentRootNative.model old) oldProjected admissible oldFits
  have products : law.ProductEquations allocation.factors :=
    fitted_menu_products defaultMenu (LatentRootNative.model old) oldProjected admissible oldFits
  have routed := calibratedAllocationMass allocation products menu arms activeRow demanded enabled
    switchRate passReport leftReport
  refine QProb.equiv_trans
    (copiedReporterMass defaultMenu first second proxy side different settings model observed projected admissible
      action leftForced rightForced leftFree rightFree selectorFree reporterFree menu
      (singletonEvent (some (arms.index 0))) false) ?_
  apply QProb.mul_congr (QProb.equiv_refl _)
  refine QProb.equiv_trans ((allocation.routing menu).probVal_congr _ _ (fun entry => ?_)) routed
  rw [testedCopy]
  cases entry.1 (arms.index 1) <;> rfl


/-- Use the same hard experiment for both rows. Only the selected row,
reported failure label and component read from the terminal vary. -/
theorem calibratedSplitReporterMass {law : MenuLaw count menus} (arms : TestedArms 2 count)
    (first second proxy : Fin count) (side : Bool)
    (different : ∀ side, arm first second side ≠ proxy) (distinct : first ≠ second)
    (testedCopy : arm first second side = arms.index 1)
    (settings : law.settings = MenuLaw.endpointSettings count)
    {projection : FiniteLatentProjection (spec defaultMenu proxy).extendSignature}
    (model : FiniteHiddenDAGSCM (spec defaultMenu proxy).extendSignature projection)
    (observed : ∀ event, (model.observationalValue event).Equiv
      ((PairedReadout.reference defaultMenu law first second proxy).probVal event))
    (projected : ∀ i j, projection.observedGraph.bidirected i j =
      (PairedReadout.graph defaultMenu first second proxy).bidirected i j)
    (admissible : law.Admissible) (menu : Fin menus) (activeRow : law.active menu = arms.active)
    (demanded : ∀ i, law.demand menu (arms.index i) = true) (enabled : Bool)
    (switchRate :
      let old := restricted defaultMenu proxy model
      let oldProjected := fun i j =>
        (restricted_projected defaultMenu proxy model i j).trans
          ((projected i.castSucc j.castSucc).trans (graph_old defaultMenu first second proxy i j))
      ((nativeResponseParities defaultMenu (LatentRootNative.model old) oldProjected (arms.index 0)).probVal
        (singletonEvent true)).Equiv (switchPass enabled))
    (passReport : ((law.reports menu).probVal Option.isNone).Equiv ⟨1, 128, by decide⟩)
    (leftReport : ((law.reports menu).probVal (singletonEvent (some (arms.index 0)))).Equiv ⟨15, 128, by decide⟩) :
    (model.interventionalValue (PairedReadout.splitAction defaultMenu first second proxy different)
      (PairedReadout.decisiveReport defaultMenu proxy (pair defaultMenu first second proxy side (different side))
        menu (some (arms.index 0)))).Equiv
      ((law.selector.probVal (singletonEvent menu)).mul (reporterEvent enabled)) :=
  calibratedCopiedReporterMass defaultMenu arms first second proxy side (different side) testedCopy settings
    model observed projected admissible _
    (PairedReadout.left_forced defaultMenu first second proxy different distinct side)
    (PairedReadout.right_forced defaultMenu first second proxy different side)
    (PairedReadout.left_free defaultMenu first second proxy different side)
    (PairedReadout.right_free defaultMenu first second proxy different side)
    (PairedReadout.selector_free defaultMenu first second proxy different)
    (PairedReadout.reporter_free defaultMenu first second proxy different)
    menu activeRow demanded enabled switchRate passReport leftReport

end Thesis.Causality.ResponseParityMeasurement.CalibratedReporterEvidence
