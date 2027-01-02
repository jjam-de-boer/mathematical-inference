import Thesis.CausalTransport.ResponseParityMenuAssembly
import Thesis.CausalTransport.ResponseParityRateConstant
import Thesis.CausalTransport.ResponseParityMenuNative

namespace Thesis.Causality.ResponseParityMeasurement.ReporterRouting

open Probability FiniteProbRecord QualitativeTies

/-!
# Fixed observation rows for conditional evidence

Two calibrated parity arms have complementary pass rates. The report
marginal is the same at either switch value, but the joint event that
names the first arm while the second arm fails detects the switch.
-/

private def word (left right : Bool) : Word 2 := Fin.cases left (fun _ => right)

private theorem word_read (value : Word 2) : word (value 0) (value 1) = value := by
  funext i
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl | rfl <;> rfl

private instance wordEquality : DecidableEq (Word 2) :=
  FiniteProduct.assignmentDecidableEq 2 (fun _ => Bool) (fun _ => inferInstance)

def reports : FiniteProbRecord (Route 2) :=
  ⟨[(none, 1), (some 0, 15), (some 1, 112)], 128, by decide, rfl⟩

private def routedAtoms (enabled : Bool) : List ((Word 2 × Route 2) × Nat) :=
  [((word true true, none), 1),
    ((word false true, some 0), if enabled then 7 else 15),
    ((word true false, some 1), if enabled then 15 else 7),
    ((word false false, some 0), if enabled then 8 else 0),
    ((word false false, some 1), if enabled then 97 else 105)]

def routing (enabled : Bool) : FiniteProbRecord (Word 2 × Route 2) :=
  ⟨routedAtoms enabled, 128, by decide, by cases enabled <;> rfl⟩

def leftRate (enabled : Bool) : BoundedRate :=
  if enabled then ⟨⟨1, 8, by decide⟩, by decide⟩ else ⟨⟨1, 16, by decide⟩, by decide⟩

def rightRate (enabled : Bool) : BoundedRate := leftRate (!enabled)

private def bank (enabled : Bool) : Fin 2 → FiniteProbRecord Bool :=
  fun i => FixedMeasurementArithmetic.bernoulli (Fin.cases (leftRate enabled)
    (fun _ => rightRate enabled) i)

private theorem canonicalParity (enabled : Bool) (event : Event (Word 2)) :
    (((routing enabled).map Prod.fst).probVal event).Equiv
      ((FiniteProduct.record 2 (fun _ => Bool) (bank enabled)).probVal event) := by
  apply probVal_extensional_of_singletons _ _
    [word false false, word false true, word true false, word true true] (by decide +kernel)
  · intro profile
    rw [← word_read profile]
    cases profile 0 <;> cases profile 1 <;> simp
  · intro profile
    rw [← word_read profile]
    cases enabled <;> cases profile 0 <;> cases profile 1 <;> decide +kernel

theorem routing_report (enabled : Bool) (event : Event (Route 2)) :
    (((routing enabled).map Prod.snd).probVal event).Equiv (reports.probVal event) := by
  apply probVal_extensional_of_singletons _ _ [none, some 0, some 1] (by decide)
  · intro label
    cases label with
    | none => exact List.mem_cons_self
    | some i =>
      have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases two i with rfl | rfl <;> simp
  · intro label
    cases label with
    | none => cases enabled <;> decide +kernel
    | some i =>
      have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases two i with rfl | rfl <;> cases enabled <;> decide +kernel

theorem routing_honest (enabled : Bool) (atom : (Word 2 × Route 2) × Nat)
    (listed : atom ∈ (routing enabled).atoms) :
    atom.1.2.HonestOn (fun _ => true) (fun _ => true) atom.1.1 := by
  simp only [routing, routedAtoms, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl
  · intro i _
    have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two i with rfl | rfl <;> rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem bool_law (left right : FiniteProbRecord Bool)
    (same : (left.probVal (singletonEvent true)).Equiv (right.probVal (singletonEvent true)))
    (event : Event Bool) : (left.probVal event).Equiv (right.probVal event) := by
  apply probVal_extensional_of_singletons left right [false, true] (by decide)
    (fun value => by cases value <;> decide) _ event
  intro value
  cases value
  · have opposite : (fun bit => !(singletonEvent true bit)) = singletonEvent false := by
      funext bit
      cases bit <;> rfl
    rw [← opposite]
    exact (left.probVal_complement_equiv_iff (singletonEvent true) right (singletonEvent true)).mpr same
  · exact same

def localRow {count : Nat} (factors : Fin count → FiniteProbRecord Bool)
    (arms : TestedArms 2 count) (enabled : Bool)
    (left : ((factors (arms.index 0)).probVal (singletonEvent true)).Equiv (leftRate enabled).val)
    (right : ((factors (arms.index 1)).probVal (singletonEvent true)).Equiv (rightRate enabled).val) :
    LocalMenuRouting factors arms.active (fun _ => true) (reports.map arms.reportRoute) := by
  refine LocalMenuRouting.ofRoutedLaw factors arms (fun _ => true) reports (routing enabled)
    (fun event => QProb.equiv_trans (canonicalParity enabled event) ?_)
    (routing_report enabled) (fun atom listed _ => routing_honest enabled atom listed)
  let want := fun i : Fin 2 => factors (arms.index i)
  apply FiniteProduct.probVal_extensional_of_rectangles _ _ (fun _ => [false, true])
    (fun _ value => by change value ∈ [false, true]; cases value <;> decide) (fun _ => inferInstance) _ event
  intro tests
  refine QProb.equiv_trans (FiniteProduct.record_rectangular_probVal 2 (fun _ => Bool) (bank enabled) tests) ?_
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr 2 (right := fun i => (want i).probVal (tests i))
    (fun i => bool_law _ _ ?_ _)) ?_
  · have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases two i with rfl | rfl
    · change ((FixedMeasurementArithmetic.bernoulli (leftRate enabled)).probVal id).Equiv _
      rw [FixedMeasurementArithmetic.bernoulli_true]
      exact QProb.equiv_symm left
    · change ((FixedMeasurementArithmetic.bernoulli (rightRate enabled)).probVal id).Equiv _
      rw [FixedMeasurementArithmetic.bernoulli_true]
      exact QProb.equiv_symm right
  · exact QProb.equiv_symm (FiniteProduct.record_rectangular_probVal 2 (fun _ => Bool) want tests)

def withFirstRow {count menus : Nat} (law : MenuLaw count menus) (arms : TestedArms 2 count) :
    MenuLaw count (menus + 1) where
  selector := MenuLaw.uniformSelector 0
  settings := law.settings
  active := Fin.cases arms.active law.active
  demand := Fin.cases (fun _ => true) law.demand
  reports := Fin.cases (reports.map arms.reportRoute) law.reports

/-- The extra row preserves agreement of the active tests, demands and
report supports between two calibrations of the old rows. -/
theorem withFirstRow_support {count menus : Nat} (left right : MenuLaw count menus)
    (arms : TestedArms 2 count) (active : left.active = right.active) (demand : left.demand = right.demand)
    (reports : ∀ i, (left.reports i).support = (right.reports i).support) :
    (withFirstRow left arms).active = (withFirstRow right arms).active ∧
      (withFirstRow left arms).demand = (withFirstRow right arms).demand ∧
      ∀ i, ((withFirstRow left arms).reports i).support = ((withFirstRow right arms).reports i).support := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun rows : Fin menus → Word count => Fin.cases (motive := fun _ => Word count)
      arms.active rows) active
  · exact congrArg (fun rows : Fin menus → Word count => Fin.cases (motive := fun _ => Word count)
      (fun _ => true) rows) demand
  · intro i
    exact Fin.cases rfl reports i

def extendAllocation {count menus : Nat} {law : MenuLaw count menus}
    (existing : MenuAllocation law) (arms : TestedArms 2 count) (enabled : Bool)
    (left : ((existing.factors (arms.index 0)).probVal (singletonEvent true)).Equiv (leftRate enabled).val)
    (right : ((existing.factors (arms.index 1)).probVal (singletonEvent true)).Equiv (rightRate enabled).val) :
    MenuAllocation (withFirstRow law arms) := by
  let row := localRow existing.factors arms enabled left right
  let inserted := arms.lift existing.factors row.routing
  refine ⟨existing.factors, Fin.cases inserted existing.routing, ?_, ?_, ?_⟩
  · refine Fin.cases ?_ existing.parityMarginal
    intro event
    exact QProb.equiv_symm (arms.lift_parity existing.factors row.routing row.parity event)
  · refine Fin.cases ?_ existing.reportMarginal
    intro event
    exact QProb.equiv_trans (arms.lift_report existing.factors row.routing event) (row.report event)
  · refine Fin.cases ?_ existing.honest
    exact arms.lift_honest existing.factors (fun _ => true) row.routing row.honest


/-- Attach both report rows over the original bank. The joint row is
inserted first so it has selector index one in the final menu. -/
def extendTwoRows {count menus : Nat} {law : MenuLaw count menus}
    (existing : MenuAllocation law) (first second : TestedArms 2 count) (firstBit secondBit : Bool)
    (firstLeft : ((existing.factors (first.index 0)).probVal (singletonEvent true)).Equiv (leftRate firstBit).val)
    (firstRight : ((existing.factors (first.index 1)).probVal (singletonEvent true)).Equiv (rightRate firstBit).val)
    (secondLeft : ((existing.factors (second.index 0)).probVal (singletonEvent true)).Equiv (leftRate secondBit).val)
    (secondRight : ((existing.factors (second.index 1)).probVal (singletonEvent true)).Equiv (rightRate secondBit).val) :
    MenuAllocation (withFirstRow (withFirstRow law second) first) :=
  extendAllocation (extendAllocation existing second secondBit secondLeft secondRight)
    first firstBit firstLeft firstRight

theorem rowQuotas {count : Nat} (arms : TestedArms 2 count) :
    (((reports.map arms.reportRoute).probVal Option.isNone).Equiv ⟨1, 128, by decide⟩) ∧
    (((reports.map arms.reportRoute).probVal (singletonEvent (some (arms.index 0)))).Equiv
      ⟨15, 128, by decide⟩) := by
  constructor
  · exact QProb.equiv_trans (arms.relabel_all_pass reports) (by decide)
  · refine QProb.equiv_trans (reports.map_probVal arms.reportRoute _) ?_
    refine QProb.equiv_trans (reports.probVal_congr _ (singletonEvent (some 0)) (fun label => ?_)) (by decide)
    cases label with
    | none => rfl
    | some i =>
      change decide (some (arms.index i) = some (arms.index 0)) = decide (some i = some 0)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Option.some.injEq]
      exact ⟨arms.injective, congrArg arms.index⟩

theorem extendedAdmissible {count menus : Nat} (law : MenuLaw count menus) (arms : TestedArms 2 count)
    (previous : law.Admissible)
    (levels : ∀ arm bit, law.settings.EventPositive (fun setting => setting arm == bit)) :
    (withFirstRow law arms).Admissible where
  menuPositive := MenuLaw.uniformSelector_positive 0
  levels := fun _ arm _ bit => levels arm bit
  reportsAdmitted := Fin.cases (arms.relabel_admitted reports) previous.reportsAdmitted

end Thesis.Causality.ResponseParityMeasurement.ReporterRouting
