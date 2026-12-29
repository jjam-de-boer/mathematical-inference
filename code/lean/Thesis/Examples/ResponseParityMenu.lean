import Thesis.CausalTransport.ResponseParityAdditionWitness
import Thesis.CausalTransport.ResponseParityRateScaling
import Thesis.Causality.ResponseParityMaskedRouting
import Thesis.Causality.ResponseParityPairQuotas

namespace Thesis.Causality.ResponseParityMeasurement.Examples

open Probability FiniteProbRecord

/-!
Two tests on three arms share one reporter. The first test uses arms 0
and 1, and the second uses arms 2 and 1. Two different independent
rate vectors replay the same full native observational law. Only two
complete setting words are supported, but every arm sees both levels.
-/

private def triple (first middle last : Bool) : Word 3 :=
  fun i => if i = 0 then first else if i = 1 then middle else last

private def outside (menu : Fin 2) : Fin 3 := if menu = 0 then 0 else 2

private def tested (menu : Fin 2) : Word 3 :=
  fun i => decide (i = outside menu ∨ i = 1)

private def reportLaw (menu : Fin 2) : FiniteProbRecord (Route 3) :=
  ⟨[(none, 2), (some (outside menu), 15), (some 1, 15)], 32, by decide, rfl⟩

private def referenceMenu : MenuLaw 3 2 where
  selector := ⟨[(0, 1), (1, 1)], 2, by decide, rfl⟩
  settings := ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩
  active := tested
  demand := fun _ _ => false
  reports := reportLaw

private def weights (spread : Bool) (i : Fin 3) : Nat :=
  if spread then (if i = 1 then 4 else 1) else 2

private def factors (spread : Bool) (i : Fin 3) : FiniteProbRecord Bool :=
  ⟨[(false, weights spread i), (true, 8 - weights spread i)], 8, by decide,
    by
      have bounded : weights spread i ≤ 8 := by
        cases spread <;> by_cases middle : i = 1 <;> simp [weights, middle]
      change weights spread i + (8 - weights spread i + 0) = 8
      omega⟩

private def pairedRows (spread : Bool) (menu : Fin 2) : List ((Bool × Bool × Route 3) × Nat) :=
  [((false, false, none), 2),
    ((true, false, some (outside menu)), if spread then 14 else 6),
    ((false, true, some 1), if spread then 2 else 6),
    ((true, true, some (outside menu)), if spread then 1 else 9),
    ((true, true, some 1), if spread then 13 else 9)]

private def atoms (spread : Bool) (menu : Fin 2) : List ((Word 3 × Route 3) × Nat) :=
  (pairedRows spread menu).flatMap fun row =>
    let coord := fun last =>
      if menu = 0 then triple row.1.1 row.1.2.1 last else triple last row.1.2.1 row.1.1
    let pass := weights spread 0
    [((coord false, row.1.2.2), row.2 * pass), ((coord true, row.1.2.2), row.2 * (8 - pass))]

private def routing (spread : Bool) (menu : Fin 2) : FiniteProbRecord (Word 3 × Route 3) :=
  ⟨atoms spread menu, 256, by decide, by
    cases spread <;> simp [atoms, pairedRows, totalMass, weights]⟩

private theorem agrees_of_singletons (witness : FiniteWitness X) [DecidableEq X]
    (left right : FiniteProbRecord X)
    (pointwise : ∀ i, (left.probVal (singletonEvent (witness.decode i))).Equiv
      (right.probVal (singletonEvent (witness.decode i)))) (event : Event X) :
    (left.probVal event).Equiv (right.probVal event) := by
  let values := deduplicate witness.enumeration
  apply left.probVal_extensional_of_singletons right values (deduplicate_nodup _)
    (fun value => (mem_deduplicate _ _).mpr (witness.enumeration_complete value)) _ event
  intro value
  simpa only [witness.decode_encode] using pointwise (witness.encode value)

private def honestTest (menu : Fin 2) (atom : (Word 3 × Route 3) × Nat) : Bool :=
  match atom.1.2 with
  | none => (List.finRange 3).all (fun i => !(tested menu i) || !(atom.1.1 i))
  | some i => tested menu i && atom.1.1 i

private theorem honesty_checked (spread : Bool) (menu : Fin 2) :
    ((atoms spread menu).all (honestTest menu)) = true := by
  have checked : ∀ (mode : Bool) (which : Fin 2), ((atoms mode which).all (honestTest which)) = true := by
    decide +kernel
  exact checked spread menu

private def allocation (spread : Bool) : MenuAllocation referenceMenu where
  factors := factors spread
  routing := routing spread
  parityMarginal := by
    letI : DecidableEq (Word 3) := (wordWitness 3).decidableEq
    intro menu event
    apply agrees_of_singletons (wordWitness 3) _ _ _ event
    have exactCells : ∀ (mode : Bool) (which : Fin 2) (i : Fin (wordWitness 3).card),
        ((FiniteProduct.record 3 (fun _ => Bool) (factors mode)).probVal
          (singletonEvent ((wordWitness 3).decode i))).Equiv
          (((routing mode which).map Prod.fst).probVal (singletonEvent ((wordWitness 3).decode i))) := by
      decide +kernel
    exact exactCells spread menu
  reportMarginal := by
    letI : DecidableEq (Route 3) := (routeWitness 3).decidableEq
    intro menu event
    apply agrees_of_singletons (routeWitness 3) _ _ _ event
    have exactCells : ∀ (mode : Bool) (which : Fin 2) (i : Fin (routeWitness 3).card),
        (((routing mode which).map Prod.snd).probVal (singletonEvent ((routeWitness 3).decode i))).Equiv
          ((reportLaw which).probVal (singletonEvent ((routeWitness 3).decode i))) := by
      decide +kernel
    exact exactCells spread menu
  honest := by
    intro menu atom member _
    have admitted := List.all_eq_true.mp (honesty_checked spread menu) atom member
    change atom.1.2.HonestOn (tested menu) (fun _ => false) atom.1.1
    cases named : atom.1.2 with
    | none =>
      intro i measured
      have valid : (List.finRange 3).all (fun j => !(tested menu j) || !(atom.1.1 j)) = true := by
        simpa only [honestTest, named] using admitted
      have row := List.all_eq_true.mp valid i (List.mem_finRange i)
      rw [measured] at row
      cases parity : atom.1.1 i <;> simp_all
    | some i =>
      exact Bool.and_eq_true_iff.mp (by simpa only [honestTest, named] using admitted)

/-- The two native witnesses use different independent response factors
and agree on every observed event, including events that mention an
arm the selected test does not measure. -/
theorem native_same_observation (event : Event (MenuNative.signature (0 : Fin 2) 3).Assignment) :
    ((MenuNative.model 0 (allocation false)).observationalValue event).Equiv
      ((MenuNative.model 0 (allocation true)).observationalValue event) :=
  QProb.equiv_trans (MenuNative.model_fits 0 (allocation false) event)
    (QProb.equiv_symm (MenuNative.model_fits 0 (allocation true) event))

theorem first_rates :
    ((factors false 0).probVal (singletonEvent false)).Equiv ⟨1, 4, by decide⟩ ∧
    ((factors true 0).probVal (singletonEvent false)).Equiv ⟨1, 8, by decide⟩ := by decide +kernel

private theorem admissible : referenceMenu.Admissible where
  menuPositive := by decide +kernel
  levels := by decide +kernel
  reportsAdmitted := by decide +kernel

/-- The converse uses the two supported settings without imposing
positivity on mixed setting words. Both overlapping tests constrain
the same extracted response-parity laws. -/
theorem native_converse_on_sparse_settings (spread : Bool) (menu : Fin 2) :
    let fit := MenuNative.model 0 (allocation spread)
    let agrees : ∀ a b, (MenuNative.latent (0 : Fin 2) 3).rootProjection.observedGraph.bidirected a b =
        (MenuNative.graph (0 : Fin 2) 3).bidirected a b := fun _ _ => rfl
    (⟨1, 16, by decide⟩ : QProb).Equiv
      (FiniteProduct.qProduct 3 (fun i =>
        if tested menu i then (MenuNative.nativeResponseParities 0 fit agrees i).probVal
          (singletonEvent false) else QProb.one)) := by
  refine QProb.equiv_trans ?_
    (MenuNative.fitted_menu_products 0 (MenuNative.model 0 (allocation spread)) (fun _ _ => rfl)
      admissible (MenuNative.model_fits 0 (allocation spread)) menu)
  have frequency : ∀ menu : Fin 2, (⟨1, 16, by decide⟩ : QProb).Equiv
      ((referenceMenu.reports menu).probVal Option.isNone) := by decide +kernel
  exact frequency menu

private def fairFailureCells : ThreeFailureMasses where
  onlyFirst := 1
  onlySecond := 1
  onlyThird := 1
  firstSecond := 1
  firstThird := 1
  secondThird := 1
  allThree := 1

/-- At three fair independent parity factors, all eight profiles have
count one. Reserving one count for all-pass and using failure quotas
`(1, 1, 5)` meets the singleton cuts and the total. The first pair
alone has three forced counts, which makes honest routing impossible. -/
theorem balanced_all_pass_and_singletons_do_not_suffice :
    let quotas : ThreeFailureLabels := ⟨1, 1, 5⟩
    fairFailureCells.total = quotas.first + quotas.second + quotas.third ∧
    fairFailureCells.onlyFirst ≤ quotas.first ∧ fairFailureCells.onlySecond ≤ quotas.second ∧
    fairFailureCells.onlyThird ≤ quotas.third ∧ ¬ Nonempty (ThreeFailureAllocation fairFailureCells quotas) := by
  dsimp only
  refine ⟨rfl, by decide, by decide, by decide, ?_⟩
  rintro ⟨allocation⟩
  have pair := allocation.cuts.firstSecond
  change 3 ≤ 2 at pair
  omega

private def mixedFactors (i : Fin 3) : FiniteProbRecord Bool :=
  if i.val = 0 then ⟨[(false, 1), (true, 1)], 2, by decide, rfl⟩
  else if i.val = 1 then ⟨[(false, 3), (true, 1)], 4, by decide, rfl⟩
  else ⟨[(false, 0), (true, 1)], 1, by decide, rfl⟩

/-- Unequal factors and a mixed demand check the coordinate and mask
conventions. The third arm always passes, so all four cells in which
that arm fails have zero count. -/
theorem mixed_product_counts :
    let demand := triple true false true
    let cells := ThreeArmProduct.failureCells mixedFactors demand
    ThreeArmProduct.allPassCount mixedFactors demand = 3 ∧
      cells.onlyFirst = 3 ∧ cells.onlySecond = 1 ∧ cells.firstSecond = 1 ∧
      cells.onlyThird = 0 ∧ cells.firstThird = 0 ∧ cells.secondThird = 0 ∧ cells.allThree = 0 := by
  decide +kernel

private def rebasedFactors (i : Fin 3) : FiniteProbRecord Bool :=
  if i.val = 0 then ⟨[(false, 3), (true, 3)], 6, by decide, rfl⟩ else mixedFactors i

private def mixedReports : FiniteProbRecord (Route 3) :=
  ⟨[(none, 6), (some 0, 3), (some 1, 2), (some 0, 5), (some 2, 0)], 16, by decide, rfl⟩

private theorem mixedCuts :
    ThreeFailureCuts
      (ThreeArmProduct.commonFailureCells rebasedFactors (triple true false true) mixedReports)
      (ThreeArmProduct.commonFailureLabels rebasedFactors mixedReports) where
  onlyFirst := by decide +kernel
  onlySecond := by decide +kernel
  onlyThird := by decide +kernel
  firstSecond := by decide +kernel
  firstThird := by decide +kernel
  secondThird := by decide +kernel
  total := by decide +kernel

/-- The factor product uses denominator 24 and the advertised law uses
16. The repeated first failure label is aggregated and the third label
has zero mass. Both marginals retain their original probabilities. -/
theorem mixed_common_scale (profileEvent : Event (Word 3)) (reportEvent : Event (Route 3)) :
    let demand := triple true false true
    let routed := ThreeArmProduct.allocateReport rebasedFactors demand mixedReports mixedCuts
    routed.den = 384 ∧
      (((routed.map Prod.fst).probVal profileEvent).Equiv
        ((FiniteProduct.record 3 (fun _ => Bool) rebasedFactors).probVal profileEvent)) ∧
      (((routed.map Prod.snd).probVal reportEvent).Equiv (mixedReports.probVal reportEvent)) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · exact ThreeArmProduct.allocateReport_parity rebasedFactors _ mixedReports mixedCuts profileEvent
  · exact ThreeArmProduct.allocateReport_report rebasedFactors _ mixedReports mixedCuts reportEvent

private def shiftedArms : TestedArms 3 4 where
  index := Fin.succ
  injective := Fin.succ_inj.mp

private def widerFactors : Fin 4 → FiniteProbRecord Bool :=
  Fin.cases ⟨[(false, 1), (true, 2)], 3, by decide, rfl⟩ rebasedFactors

private def widerDemand : Word 4 := Fin.cases false (triple true false true)

private def widerMenu : MenuLaw 4 1 where
  selector := ⟨[(0, 1)], 1, by decide, rfl⟩
  settings := ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩
  active := fun _ => shiftedArms.active
  demand := fun _ => widerDemand
  reports := fun _ => mixedReports.map shiftedArms.reportRoute

private theorem widerCuts :
    ThreeFailureCuts
      (ThreeArmProduct.commonFailureCells (fun i => widerFactors (shiftedArms.index i))
        (shiftedArms.read widerDemand) mixedReports)
      (ThreeArmProduct.commonFailureLabels (fun i => widerFactors (shiftedArms.index i)) mixedReports) := by
  have factors : (fun i => widerFactors (shiftedArms.index i)) = rebasedFactors := by
    funext i
    exact Fin.cases_succ i
  have demand : shiftedArms.read widerDemand = triple true false true := by
    funext i
    change Fin.cases (motive := fun _ => Bool) false (triple true false true) i.succ = triple true false true i
    exact Fin.cases_succ i
  rw [factors, demand]
  exact mixedCuts

private def widerAllocation : MenuAllocation widerMenu :=
  MenuAllocation.ofLocalRows widerFactors
    (fun _ => LocalMenuRouting.ofThreeArmCuts widerFactors shiftedArms widerDemand mixedReports widerCuts)

/-- The three-arm row begins at panel arm 1, so a report naming local
arm 0 must name panel arm 1. Panel arm 0 stays independently distributed
with its original biased factor. The lifted allocation gives a native
fit on every event of the wider observational law. -/
theorem masked_row_native_fit (event : Event (MenuNative.signature (0 : Fin 1) 4).Assignment) :
    ((MenuNative.model 0 widerAllocation).observationalValue event).Equiv
      ((MenuNative.reference 0 widerMenu).probVal event) :=
  MenuNative.model_fits 0 widerAllocation event

theorem masked_row_untested_rate :
    (((widerAllocation.routing 0).map Prod.fst).probVal (fun word => word 0)).Equiv
      (⟨2, 3, by decide⟩ : QProb) := by
  refine QProb.equiv_trans (QProb.equiv_symm (widerAllocation.parityMarginal 0 (fun word => word 0))) ?_
  exact FiniteProduct.record_coordinate_probVal 4 Bool widerFactors 0 id

private def thirdFactors (_ : Fin 3) : FiniteProbRecord Bool :=
  ⟨[(false, 2), (true, 1)], 3, by decide, rfl⟩

private def halfPaddedFactors (i : Fin 3) : FiniteProbRecord Bool :=
  if i.val = 2 then ⟨[(true, 1)], 1, by decide, rfl⟩ else ⟨[(false, 1), (true, 1)], 2, by decide, rfl⟩

private def thirdPass : QualitativeTies.BoundedRate := ⟨⟨1, 27, by decide⟩, by decide⟩
private def pairPass : QualitativeTies.BoundedRate := ⟨⟨1, 4, by decide⟩, by decide⟩

/-- At the endpoints of both sufficient rate ranges, the computed
products match their report laws and the fixed quotas are feasible. -/
theorem equal_quota_boundaries :
    let demand : Word 3 := fun _ => true
    let reportThree := EqualQuotas.report true thirdPass
    let reportTwo := EqualQuotas.report false pairPass
    ThreeFailureCuts (ThreeArmProduct.commonFailureCells thirdFactors demand reportThree)
        (ThreeArmProduct.commonFailureLabels thirdFactors reportThree) ∧
      ThreeFailureCuts (ThreeArmProduct.commonFailureCells halfPaddedFactors demand reportTwo)
        (ThreeArmProduct.commonFailureLabels halfPaddedFactors reportTwo) := by
  refine ⟨EqualQuotas.three_cuts thirdFactors _ thirdPass (by decide +kernel) ?_,
    EqualQuotas.padded_pair_cuts halfPaddedFactors _ pairPass (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  have bounded : ∀ i : Fin 3,
      (EqualQuotas.passRate thirdFactors (fun _ => true) i).LE (EqualQuotas.passLimit true) := by
    decide +kernel
  exact bounded

private def tripleArms : TestedArms 3 4 where
  index := Fin.castSucc
  injective := fun equal => Fin.ext (congrArg (fun i : Fin 4 => i.val) equal)

private def pairIndices (i : Fin 2) : Fin 4 := if i.val = 0 then 3 else 2

private def twoArms : TestedArms 2 4 where
  index := pairIndices
  injective := by
    have complete : ∀ i j : Fin 2, pairIndices i = pairIndices j → i = j := by decide
    intro i j
    exact complete i j

private def quotaFactors (i : Fin 4) : FiniteProbRecord Bool :=
  if i.val = 3 then ⟨[(false, 15), (true, 1)], 16, by decide, rfl⟩
  else ⟨[(false, 3), (true, 1)], 4, by decide, rfl⟩

private def fixedPass : QualitativeTies.BoundedRate := ⟨⟨1, 64, by decide⟩, by decide⟩

private def overlapQuotaMenu : MenuLaw 4 2 where
  selector := ⟨[(0, 1), (1, 1)], 2, by decide, rfl⟩
  settings := ⟨[((fun _ => false), 1), ((fun _ => true), 1)], 2, by decide, rfl⟩
  active := fun menu => if menu.val = 0 then tripleArms.active else twoArms.active
  demand := fun _ _ => true
  reports := fun menu =>
    if menu.val = 0 then (EqualQuotas.report true fixedPass).map tripleArms.reportRoute
    else (EqualQuotas.pairReport fixedPass).map twoArms.reportRoute

private def overlapQuotaAllocation : MenuAllocation overlapQuotaMenu :=
  MenuAllocation.ofLocalRows quotaFactors (by
    intro menu
    by_cases first : menu.val = 0
    · simp only [overlapQuotaMenu, if_pos first]
      apply LocalMenuRouting.ofThreeArmCuts quotaFactors tripleArms (fun _ => true)
        (EqualQuotas.report true fixedPass)
      refine EqualQuotas.three_cuts _ _ fixedPass (by decide +kernel) ?_
      have bounded : ∀ i : Fin 3,
          (EqualQuotas.passRate (fun j => quotaFactors (tripleArms.index j)) (fun _ => true) i).LE
            (EqualQuotas.passLimit true) := by decide +kernel
      exact bounded
    · simp only [overlapQuotaMenu, if_neg first]
      apply LocalMenuRouting.ofPairQuotas quotaFactors twoArms (fun _ => true) fixedPass (by decide +kernel)
      have bounded : ∀ i : Fin 2,
          ((quotaFactors (twoArms.index i)).probVal (singletonEvent true)).LE
            (EqualQuotas.passLimit false) := by decide +kernel
      exact bounded)

/-- A three-arm and a true two-arm row share a physical arm at
different local indices. Both attain the fixed all-pass probability
and their prescribed failure frequencies in one native panel. -/
theorem overlapping_equal_quota_fit (event : Event (MenuNative.signature (0 : Fin 2) 4).Assignment) :
    ((MenuNative.model 0 overlapQuotaAllocation).observationalValue event).Equiv
      ((MenuNative.reference 0 overlapQuotaMenu).probVal event) :=
  MenuNative.model_fits 0 overlapQuotaAllocation event

private def gateLayout : MultiplicationGate.Layout 4 :=
  ⟨id, fun same => same⟩

private def lowerInput : MultiplicationGate.InputRate :=
  ⟨MultiplicationGate.lowerBound, by decide, by decide⟩

private def upperInput : MultiplicationGate.InputRate :=
  ⟨MultiplicationGate.upperBound, by decide, by decide⟩

private def gateBackground (_ : Fin 4) : FiniteProbRecord Bool :=
  ⟨[(false, 1)], 1, by decide, rfl⟩

/-- The two endpoint fits agree on every observed event and realize
different same-unit response parities at the result arm. -/
theorem multiplication_box_endpoints (event : Event (MenuNative.signature (0 : Fin 2) 4).Assignment) :
    let low := MultiplicationGate.boxAllocation gateLayout lowerInput lowerInput gateBackground
    let high := MultiplicationGate.boxAllocation gateLayout upperInput upperInput gateBackground
    ((MenuNative.model 0 low).observationalValue event).Equiv ((MenuNative.model 0 high).observationalValue event) ∧
      (MultiplicationGate.armRate
        (MenuNative.nativeResponseParities 0 (MenuNative.model 0 low) (fun _ _ => rfl))
        (MultiplicationGate.result gateLayout)).Equiv ⟨1, 256, by decide⟩ ∧
      (MultiplicationGate.armRate
        (MenuNative.nativeResponseParities 0 (MenuNative.model 0 high) (fun _ _ => rfl))
        (MultiplicationGate.result gateLayout)).Equiv ⟨1, 64, by decide⟩ := by
  refine ⟨QProb.equiv_trans (MultiplicationGate.box_fits gateLayout lowerInput lowerInput gateBackground event)
    (QProb.equiv_symm (MultiplicationGate.box_fits gateLayout upperInput upperInput gateBackground event)), ?_, ?_⟩
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities 0 _ _ (singletonEvent true)) (by decide +kernel)
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities 0 _ _ (singletonEvent true)) (by decide +kernel)

private def additionLayout : AdditionGate.Layout 6 := ⟨id, fun same => same⟩

private def additionBackground (_ : Fin 6) : FiniteProbRecord Bool :=
  ⟨[(false, 1)], 1, by decide, rfl⟩

/-- Unequal endpoint inputs require a ratio of two thirds on one of
the four tests. The same observed law also fits two lower endpoints,
with different native sum rates. -/
theorem addition_box_endpoints (event : Event (MenuNative.signature (0 : Fin 4) 6).Assignment) :
    let low := AdditionGate.boxAllocation additionLayout lowerInput lowerInput additionBackground
    let mixed := AdditionGate.boxAllocation additionLayout upperInput lowerInput additionBackground
    ((MenuNative.model 0 low).observationalValue event).Equiv ((MenuNative.model 0 mixed).observationalValue event) ∧
      (MultiplicationGate.armRate
        (MenuNative.nativeResponseParities 0 (MenuNative.model 0 low) (fun _ _ => rfl))
        (AdditionGate.result additionLayout)).Equiv ⟨1, 8, by decide⟩ ∧
      (MultiplicationGate.armRate
        (MenuNative.nativeResponseParities 0 (MenuNative.model 0 mixed) (fun _ _ => rfl))
        (AdditionGate.result additionLayout)).Equiv ⟨3, 16, by decide⟩ ∧
      (AdditionGate.ratioRate additionLayout
        (MenuNative.nativeResponseParities 0 (MenuNative.model 0 mixed) (fun _ _ => rfl)) false).Equiv ⟨2, 3, by decide⟩ := by
  refine ⟨QProb.equiv_trans (AdditionGate.box_fits additionLayout lowerInput lowerInput additionBackground event)
    (QProb.equiv_symm (AdditionGate.box_fits additionLayout upperInput lowerInput additionBackground event)), ?_, ?_, ?_⟩
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities 0 _ _ (singletonEvent true)) (by decide +kernel)
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities 0 _ _ (singletonEvent true)) (by decide +kernel)
  · exact QProb.equiv_trans (MenuNative.model_nativeResponseParities 0 _ _ (singletonEvent true)) (by decide +kernel)

private def scaleLayout : RateScaling.Layout 3 := ⟨id, fun same => same⟩

private def scaleBySixteen : RateScaling.Calibration :=
  ⟨⟨⟨1, 4096, by decide⟩, by decide⟩, ⟨⟨1, 256, by decide⟩, by decide⟩, by decide, by decide⟩

private def smallSource : RateScaling.Rate := ⟨⟨1, 256, by decide⟩, by decide, by decide⟩
private def largeSource : RateScaling.Rate := ⟨⟨1, 128, by decide⟩, by decide, by decide⟩
private def smallTarget : RateScaling.Rate := ⟨⟨1, 16, by decide⟩, by decide, by decide⟩
private def largeTarget : RateScaling.Rate := ⟨⟨1, 8, by decide⟩, by decide, by decide⟩

/-- One observed law scales both source rates by sixteen. Swapping the
second target into the first pair is impossible on the same projection. -/
theorem rescaling_distinguishes_rate_pairs :
    RateScaling.NativePair scaleLayout scaleBySixteen smallSource.val smallTarget.val ∧
      RateScaling.NativePair scaleLayout scaleBySixteen largeSource.val largeTarget.val ∧
      ¬ RateScaling.NativePair scaleLayout scaleBySixteen smallSource.val largeTarget.val := by
  refine ⟨(RateScaling.fit_iff scaleLayout scaleBySixteen smallSource smallTarget (by decide)).mpr (by decide),
    (RateScaling.fit_iff scaleLayout scaleBySixteen largeSource largeTarget (by decide)).mpr (by decide), ?_⟩
  intro fit
  have wrong := (RateScaling.fit_iff scaleLayout scaleBySixteen smallSource largeTarget (by decide)).mp fit
  have rejected : ¬ (scaleBySixteen.left.val.mul largeTarget.val).Equiv
      (scaleBySixteen.right.val.mul smallSource.val) := by decide
  exact rejected wrong

end Thesis.Causality.ResponseParityMeasurement.Examples
