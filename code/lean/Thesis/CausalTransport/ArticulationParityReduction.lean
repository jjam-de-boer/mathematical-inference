import Thesis.CausalTransport.ArticulationParityRegions
import Thesis.CausalTransport.IndependentLatentJoin
import Thesis.CausalTransport.CliqueParityExactChecker
import Thesis.Probability.FiniteProductSplicing
import Thesis.Probability.FiniteProductReindex

namespace Thesis.Causality.ArticulationSplit

open Probability

/-!
# Exact fitting across a supplied observed articulation vertex

Each side sees the change at its private vertices and their parity at
the articulation vertex. A fitting model yields two actual regional
models and a product law for these recovered assignments. Conversely,
two regional fits and a successful full-law replay give a native fit
on the original graph. The regional solvers can be chosen independently.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S} (split : ArticulationSplit graph)

def regionalReadout (binary : BinaryEncoding S) (baseline : S.Assignment)
    (side : Bool) (sample : S.Assignment) : S.Assignment := fun vertex =>
  binary.write vertex (split.recover side (binary.encode baseline) (binary.encode sample) vertex)

/-- The recovered distribution on a side is determined by the observed
law and the supplied baseline, with the original vertex labels retained. -/
def regionalLaw (binary : BinaryEncoding S) (observed : FiniteProbRecord S.Assignment)
    (baseline : S.Assignment) (side : Bool) : FiniteProbRecord S.Assignment :=
  observed.map (split.regionalReadout binary baseline side)

/-- The origin for a recovered regional law is zero in its declared
binary encoding, including at the boundary and the unused vertices. -/
def BinaryEncoding.zeroAssignment (binary : BinaryEncoding S) : S.Assignment :=
  fun vertex => binary.write vertex false

theorem regionalLaw_zero (binary : BinaryEncoding S) (observed : FiniteProbRecord S.Assignment)
    (baseline : S.Assignment) (side : Bool) :
    ((split.regionalLaw binary observed baseline side).probVal (parityMismatch binary.read false)).num = 0 := by
  have mapped := observed.map_probVal (split.regionalReadout binary baseline side)
    (parityMismatch binary.read false)
  have even (sample : S.Assignment) :
      parityMismatch binary.read false (split.regionalReadout binary baseline side sample) = false := by
    simp only [parityMismatch, regionalReadout, binary.read_write, Bool.xor_false]
    exact split.recover_even side (binary.encode baseline) (binary.encode sample)
  apply (QProb.equiv_num_zero_iff mapped).mpr
  change FiniteProbRecord.eventMass observed.atoms _ = 0
  rw [FiniteProbRecord.eventMass_congr _ _ (fun _ => false) (fun sample => even sample)]
  exact FiniteProbRecord.eventMass_false _

theorem regionalLaw_baseline_supported (binary : BinaryEncoding S)
    (observed : FiniteProbRecord S.Assignment) (baseline : S.Assignment)
    (live : observed.support baseline = true) (side : Bool) :
    (split.regionalLaw binary observed baseline side).support binary.zeroAssignment = true := by
  have same : split.regionalReadout binary baseline side baseline = binary.zeroAssignment := by
    funext vertex
    simp only [regionalReadout, split.recover_self, BinaryEncoding.zeroAssignment]
  apply decide_eq_true
  have positive : observed.EventPositive
      (fun sample => FiniteProbRecord.singletonEvent binary.zeroAssignment
        (split.regionalReadout binary baseline side sample)) :=
    (observed.eventPositive_iff_exists_supported _).mpr ⟨baseline, live, decide_eq_true same⟩
  exact (QProb.equiv_num_pos_iff (observed.map_probVal _ _)).mpr positive

def joinValue (binary : BinaryEncoding S) (baseline : S.Assignment) (vertex : Fin S.count)
    (left right : S.Value vertex) : S.Value vertex :=
  binary.write vertex (Bool.xor (binary.read vertex (baseline vertex))
    (Bool.xor (split.contains true vertex && binary.read vertex left)
      (split.contains false vertex && binary.read vertex right)))

def joinReadout (binary : BinaryEncoding S) (baseline : S.Assignment)
    (pair : S.Assignment × S.Assignment) : S.Assignment :=
  fun vertex => split.joinValue binary baseline vertex (pair.1 vertex) (pair.2 vertex)

def replay (binary : BinaryEncoding S) (observed : FiniteProbRecord S.Assignment)
    (baseline : S.Assignment) : FiniteProbRecord S.Assignment :=
  ((split.regionalLaw binary observed baseline true).product
    (split.regionalLaw binary observed baseline false)).map (split.joinReadout binary baseline)

/-- Compare the independent replay to the full input, including zero cells.
Checking only the two regional marginals would miss dependencies. -/
def replayCheck (binary : BinaryEncoding S) (observed : FiniteProbRecord S.Assignment)
    (baseline : S.Assignment) : Bool :=
  let replayed := split.replay binary observed baseline
  S.assignmentEnumeration.all (fun sample =>
    decide (QProb.Equiv (replayed.probVal (FiniteProbRecord.singletonEvent sample))
      (observed.probVal (FiniteProbRecord.singletonEvent sample))))

theorem replayCheck_iff (binary : BinaryEncoding S) (observed : FiniteProbRecord S.Assignment)
    (baseline : S.Assignment) :
    split.replayCheck binary observed baseline = true ↔
      ∀ event, QProb.Equiv ((split.replay binary observed baseline).probVal event) (observed.probVal event) := by
  constructor
  · intro checked
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ S.assignmentEnumeration
      S.assignmentEnumeration_nodup S.assignmentEnumeration_complete
    intro sample
    exact of_decide_eq_true (List.all_eq_true.mp checked sample (S.assignmentEnumeration_complete sample))
  · intro same
    exact List.all_eq_true.mpr (fun sample _ => decide_eq_true (same (FiniteProbRecord.singletonEvent sample)))

private theorem product_congr {A B : Type} (left left' : FiniteProbRecord A) (right right' : FiniteProbRecord B)
    (leftEq : ∀ event, QProb.Equiv (left.probVal event) (left'.probVal event))
    (rightEq : ∀ event, QProb.Equiv (right.probVal event) (right'.probVal event))
    (event : Event (A × B)) :
    QProb.Equiv ((left.product right).probVal event) ((left'.product right').probVal event) := by
  let swapped : Event (B × A) := fun pair => event (pair.2, pair.1)
  refine QProb.equiv_trans (left.product_probVal_equiv_of_slices right right' event event (fun value => rightEq _)) ?_
  refine QProb.equiv_trans (left.product_swap_probVal right' event) ?_
  refine QProb.equiv_trans (right'.product_probVal_equiv_of_slices left left' swapped swapped (fun value => leftEq _)) ?_
  exact QProb.equiv_symm (left'.product_swap_probVal right' event)

private theorem full_support {A : Type} [DecidableEq A] (record : FiniteProbRecord A) :
    QProb.Equiv (record.probVal record.support) QProb.one := by
  apply (FiniteProbRecord.probVal_one_iff_complement_not_positive ..).mpr
  intro positive
  obtain ⟨draw, supported, rejected⟩ := (record.eventPositive_iff_exists_supported _).mp positive
  rw [supported] at rejected
  cases rejected

/-- The positive result of the reduction consists of native fits for both
recovered laws and exact replay. It carries model data rather than just a
compatibility proposition. -/
structure RegionalFits (binary : BinaryEncoding S) (observed : FiniteProbRecord S.Assignment)
    (baseline : S.Assignment) where
  left : ProjectedHiddenDAGModel (split.region true)
  right : ProjectedHiddenDAGModel (split.region false)
  leftFits : (split.region true).ParityFits (split.regionalLaw binary observed baseline true) left
  rightFits : (split.region false).ParityFits (split.regionalLaw binary observed baseline false) right
  replayed : split.replayCheck binary observed baseline = true

private theorem joinReadout_recover (binary : BinaryEncoding S) (baseline sample : S.Assignment)
    (same : ParitySourceFactorization.xorOn (List.finRange S.count) (binary.encode sample) =
      ParitySourceFactorization.xorOn (List.finRange S.count) (binary.encode baseline)) :
    split.joinReadout binary baseline
      (split.regionalReadout binary baseline true sample, split.regionalReadout binary baseline false sample) = sample := by
  funext vertex
  simp only [joinReadout, joinValue, regionalReadout, binary.read_write]
  change binary.write vertex
    (split.assemble (binary.encode baseline) (split.recover true (binary.encode baseline) (binary.encode sample))
      (split.recover false (binary.encode baseline) (binary.encode sample)) vertex) = _
  rw [split.assemble_recover _ _ same]
  exact binary.write_read vertex (sample vertex)

/-- From an original fitting model, take a supported latent baseline and
freeze the opposite source block on each side. The two regional
readouts depend on complementary sets of independent roots. -/
theorem regionalFits_of_fit (binary : BinaryEncoding S)
    (noDirected : ∀ first second, S.directed first second = false)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch binary.read parity)).num = 0)
    (baseline : S.Assignment) (baselineLive : observed.support baseline = true)
    (original : ProjectedHiddenDAGModel graph) (fit : graph.ParityFits observed original) :
    Nonempty (split.RegionalFits binary observed baseline) := by
  let model := original.model.toLatentRootSCM
  have projected (first second : Fin S.count) : model.latent.projectedBidirected first second =
      graph.bidirected first second :=
    (original.model.toLatentRootSCM_projectedGraph first second).trans (original.projected first second)
  have modelFit (event : Event S.Assignment) :
      QProb.Equiv (model.observationalValue event) (observed.probVal event) := by
    change QProb.Equiv (original.model.toLatentRootSCM.observationalValue event) _
    rw [original.model.toLatentRootSCM_observationalValue]
    exact fit event
  have priorFit (event : Event S.Assignment) :
      QProb.Equiv (model.prior.probVal (fun draw => event (model.eval draw))) (observed.probVal event) :=
    QProb.equiv_trans (QProb.equiv_symm (model.observationalValue_eq event)) (modelFit event)
  have baseMass := (QProb.equiv_num_pos_iff (priorFit (FiniteProbRecord.singletonEvent baseline))).mpr
    (show 0 < (observed.probVal (FiniteProbRecord.singletonEvent baseline)).num from of_decide_eq_true baselineLive)
  obtain ⟨reference, refSupport, sameReference⟩ :=
    (model.prior.eventPositive_iff_exists_supported (fun draw => FiniteProbRecord.singletonEvent baseline (model.eval draw))).mp
      baseMass
  have referenceEq : model.eval reference = baseline := of_decide_eq_true sameReference
  let regionModel (side : Bool) := split.regionalModel model binary side reference
  let native (side : Bool) : ProjectedHiddenDAGModel (split.region side) :=
    .ofModel (LatentRootNative.model (regionModel side))
      (split.regionalModel_projected model projected binary side reference)
  have evaluation (side : Bool) (draw : model.latent.Assignment) (present : model.prior.support draw = true) :
      (regionModel side).eval draw = split.regionalReadout binary baseline side (model.eval draw) := by
    have same := split.regionalModel_recovers model projected noDirected binary parity
      ((QProb.equiv_num_zero_iff (modelFit _)).mpr zero) side reference draw refSupport present
    rw [referenceEq] at same
    exact same
  have marginals (side : Bool) (event : Event S.Assignment) :
      QProb.Equiv ((model.prior.map (regionModel side).eval).probVal event)
        ((split.regionalLaw binary observed baseline side).probVal event) := by
    let read := split.regionalReadout binary baseline side
    refine QProb.equiv_trans (model.prior.map_probVal (regionModel side).eval event) ?_
    refine QProb.equiv_trans (model.prior.probVal_congr_on_probability_one model.prior.support _
      (fun draw => event (read (model.eval draw)))
      (full_support model.prior) (fun draw live => congrArg event (evaluation side draw live))) ?_
    exact QProb.equiv_trans (priorFit (fun sample => event (read sample)))
      (QProb.equiv_symm (observed.map_probVal read event))
  have sideFits (side : Bool) : (split.region side).ParityFits (split.regionalLaw binary observed baseline side)
      (native side) := fun event =>
    QProb.equiv_trans (LatentRootNative.observationalValue (regionModel side) event) (marginals side event)
  refine ⟨⟨native true, native false, sideFits true, sideFits false, (split.replayCheck_iff _ _ _).mpr ?_⟩⟩
  intro event
  let target : Event (S.Assignment × S.Assignment) := fun pair =>
    event (split.joinReadout binary baseline pair)
  have leftLocal (first second : model.latent.Assignment) :
      (regionModel true).eval (FiniteProduct.splice (split.rootSide model) first second) =
        (regionModel true).eval first := by
    have frozen : split.freeze model true reference (FiniteProduct.splice (split.rootSide model) first second) =
        split.freeze model true reference first := by
      funext root
      cases owner : split.rootSide model root <;> simp only [freeze, FiniteProduct.splice, owner,
        Bool.false_eq_true, if_false, if_true]
    funext vertex
    rw [split.regionalModel_eval model noDirected binary true, split.regionalModel_eval model noDirected binary true]
    exact congrArg (fun unit => binary.write vertex
      (split.contains true vertex && changes (binary.encode (model.eval reference))
        (binary.encode (model.eval unit)) vertex)) frozen
  have rightLocal (first second : model.latent.Assignment) :
      (regionModel false).eval (FiniteProduct.splice (split.rootSide model) first second) =
        (regionModel false).eval second := by
    have frozen : split.freeze model false reference (FiniteProduct.splice (split.rootSide model) first second) =
        split.freeze model false reference second := by
      funext root
      cases owner : split.rootSide model root <;> simp only [freeze, FiniteProduct.splice, owner,
        Bool.true_eq_false, Bool.false_eq_true, if_false, if_true]
    funext vertex
    rw [split.regionalModel_eval model noDirected binary false, split.regionalModel_eval model noDirected binary false]
    exact congrArg (fun unit => binary.write vertex
      (split.contains false vertex && changes (binary.encode (model.eval reference))
        (binary.encode (model.eval unit)) vertex)) frozen
  have independent := FiniteProduct.readouts_product_probVal model.prior model.factor model.product_law
    model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq (split.rootSide model)
    (regionModel true).eval (regionModel false).eval leftLocal rightLocal target
  refine QProb.equiv_trans (((split.regionalLaw binary observed baseline true).product
    (split.regionalLaw binary observed baseline false)).map_probVal (split.joinReadout binary baseline) event) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (product_congr _ _ _ _ (marginals true) (marginals false) target)) ?_
  refine QProb.equiv_trans (QProb.equiv_symm independent) ?_
  refine QProb.equiv_trans (model.prior.probVal_congr_on_probability_one model.prior.support _ _
    (full_support model.prior) (fun draw live => ?_)) (priorFit event)
  change event (split.joinReadout binary baseline ((regionModel true).eval draw, (regionModel false).eval draw)) = _
  rw [evaluation true draw live, evaluation false draw live]
  have observedLive : observed.support (model.eval draw) = true := by
    apply decide_eq_true
    have positive : model.prior.EventPositive
        (fun unit => FiniteProbRecord.singletonEvent (model.eval draw) (model.eval unit)) :=
      (model.prior.eventPositive_iff_exists_supported _).mpr ⟨draw, live, decide_eq_true rfl⟩
    exact (QProb.equiv_num_pos_iff (priorFit _)).mp positive
  rw [split.joinReadout_recover binary baseline (model.eval draw)
    ((supported_parity binary.read observed parity zero _ observedLive).trans
      (supported_parity binary.read observed parity zero baseline baselineLive).symm)]

/-- Assemble two supplied regional witnesses. Their native roots remain
distinct, and the shared observed node combines the two regional values. -/
def reconstruct (binary : BinaryEncoding S)
    (noDirected : ∀ first second, S.directed first second = false)
    (observed : FiniteProbRecord S.Assignment) (baseline : S.Assignment)
    (fits : split.RegionalFits binary observed baseline) :
    {original : ProjectedHiddenDAGModel graph // graph.ParityFits observed original} := by
  let left := fits.left.model.toLatentRootSCM
  let right := fits.right.model.toLatentRootSCM
  let joined := left.independentJoin right (split.joinValue binary baseline)
  have hasGraph (first second : Fin S.count) : joined.latent.projectedBidirected first second = graph.bidirected first second := by
    rw [left.independentJoin_projected]
    have leftEdge := (fits.left.model.toLatentRootSCM_projectedGraph first second).trans (fits.left.projected first second)
    have rightEdge := (fits.right.model.toLatentRootSCM_projectedGraph first second).trans (fits.right.projected first second)
    change left.latent.projectedBidirected first second = _ at leftEdge
    change right.latent.projectedBidirected first second = _ at rightEdge
    rw [leftEdge, rightEdge]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true_iff]
    constructor
    · rintro (edge | edge)
      · exact ((split.region_edge _ _ _).mp edge).1
      · exact ((split.region_edge _ _ _).mp edge).1
    · intro edge
      obtain ⟨side, belongs⟩ := split.exists_region_edge first second edge
      cases side
      · exact Or.inr belongs
      · exact Or.inl belongs
  refine ⟨ProjectedHiddenDAGModel.ofModel (LatentRootNative.model joined) hasGraph, fun event => ?_⟩
  refine QProb.equiv_trans (LatentRootNative.observationalValue joined event) ?_
  refine QProb.equiv_trans (left.independentJoin_event right noDirected (split.joinValue binary baseline) event) ?_
  have leftLaw (test : Event S.Assignment) :
      QProb.Equiv (left.observationalDist.probVal test) ((split.regionalLaw binary observed baseline true).probVal test) := by
    change QProb.Equiv (fits.left.model.toLatentRootSCM.observationalValue test) _
    rw [fits.left.model.toLatentRootSCM_observationalValue]
    exact fits.leftFits test
  have rightLaw (test : Event S.Assignment) :
      QProb.Equiv (right.observationalDist.probVal test) ((split.regionalLaw binary observed baseline false).probVal test) := by
    change QProb.Equiv (fits.right.model.toLatentRootSCM.observationalValue test) _
    rw [fits.right.model.toLatentRootSCM_observationalValue]
    exact fits.rightFits test
  refine QProb.equiv_trans (product_congr _ _ _ _ leftLaw rightLaw _) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (((split.regionalLaw binary observed baseline true).product
    (split.regionalLaw binary observed baseline false)).map_probVal (split.joinReadout binary baseline) event)) ?_
  exact (split.replayCheck_iff _ _ _).mp fits.replayed event

/-- Exact reduction with unrestricted regional hidden models. Graph
search for a separator and fitting the two regional inputs are distinct
from this two-way transformation. -/
theorem fits_iff_regionalFits (binary : BinaryEncoding S)
    (noDirected : ∀ first second, S.directed first second = false)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch binary.read parity)).num = 0)
    (baseline : S.Assignment) (baselineLive : observed.support baseline = true) :
    (∃ original : ProjectedHiddenDAGModel graph, graph.ParityFits observed original) ↔
      Nonempty (split.RegionalFits binary observed baseline) := by
  constructor
  · rintro ⟨original, fit⟩
    exact split.regionalFits_of_fit binary noDirected observed parity zero baseline baselineLive original fit
  · rintro ⟨fits⟩
    let restored := split.reconstruct binary noDirected observed baseline fits
    exact ⟨restored.val, restored.property⟩

/-- Run exact regional solvers after the full-law replay test. A failed
replay or a regional refutation excludes every original fitting model.
The callbacks can use different methods on the two sides. -/
def solveWithRegions (binary : BinaryEncoding S)
    (noDirected : ∀ first second, S.directed first second = false)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch binary.read parity)).num = 0)
    (baseline : S.Assignment) (baselineLive : observed.support baseline = true)
    (solveRegion : split.replayCheck binary observed baseline = true → (side : Bool) →
      (split.region side).ParityFitResult (split.regionalLaw binary observed baseline side)) :
    graph.ParityFitResult observed := by
  have required := split.regionalFits_of_fit binary noDirected observed parity zero baseline baselineLive
  if replayed : split.replayCheck binary observed baseline = true then
    cases solveRegion replayed true with
    | infeasible deny =>
      exact .infeasible (fun original fits => by
        obtain ⟨parts⟩ := required original fits
        exact deny parts.left parts.leftFits)
    | feasible left leftFits =>
      cases solveRegion replayed false with
      | infeasible deny =>
        exact .infeasible (fun original fits => by
          obtain ⟨parts⟩ := required original fits
          exact deny parts.right parts.rightFits)
      | feasible right rightFits =>
        let witness := split.reconstruct binary noDirected observed baseline ⟨left, right, leftFits, rightFits, replayed⟩
        exact .feasible witness.val witness.property
  else
    exact .infeasible (fun original fits => by
      obtain ⟨parts⟩ := required original fits
      exact replayed parts.replayed)

end Thesis.Causality.ArticulationSplit
