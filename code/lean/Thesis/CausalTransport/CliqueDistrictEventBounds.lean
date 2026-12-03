import Thesis.CausalTransport.CliqueDistrictFeasibility
import Thesis.Probability.Distros.IndependentMomentBounds

namespace Thesis.Causality.CliqueDistrictPartition

open Probability Probability.Distros

/-!
# Sharp hard-intervention event bounds on clique districts

The district problems are independent exact moment problems. Apply the
finite joint-readout solver to the event indicator after evaluation
under the requested intervention. The representation and fitting
theorems transfer the result to all original finite hidden DAGs in
the supplied projection, returning two actual fitted native models
when the observed law is compatible.

The event may be observationally null. Its intervention probability
is still an unconditional event mass, so the solver requires no
conditioning support or denominator cutoff.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}
variable (districts : CliqueDistrictPartition graph)

def independentProblem (observed : FiniteProbRecord S.Assignment) :
    IndependentMomentProblem districts.responseLatent.Value where
  localProblem := districts.districtProblem observed
  exactMoments := districts.districtProblem_exactMoments observed
  alphabet := districts.responseLatent.valueEnumeration
  complete := districts.responseLatent.value_complete
  decEq := districts.responseLatent.valueDecidableEq

theorem independentFits_iff (observed : FiniteProbRecord S.Assignment) (laws : districts.ResponseLaws) :
    (districts.independentProblem observed).Fits laws ↔
      NativeFits observed (districts.asProjectedModel laws) := by
  constructor
  · intro fit
    apply (districts.nativeFit_iff_prefixRows laws observed).mpr
    intro reference node
    let index := districts.childRoot node
    exact (districts.districtMoments_iff observed laws index).mp (fit index).2 reference node rfl
  · intro fits index
    have rows := (districts.nativeFit_iff_prefixRows laws observed).mp fits
    exact ⟨districts.districtLaw_supported observed index ⟨laws index⟩,
      (districts.districtMoments_iff observed laws index).mpr (fun reference node _ => rows reference node)⟩

theorem nativeLaws_fit (observed : FiniteProbRecord S.Assignment)
    (original : ProjectedHiddenDAGModel graph) (fits : NativeFits observed original) :
    (districts.independentProblem observed).Fits (districts.lawsOfNative original) :=
  (districts.independentFits_iff observed _).mpr (fun event =>
    QProb.equiv_trans (districts.lawsOfNative_observationalValue original event) (fits event))

/-- The evaluator reads response tables and parent values only. A fixed
deterministic prior gives a concrete evaluator for the joint readout
without choosing a fitted law before constructing the objective. -/
private def evaluatorLaws : districts.ResponseLaws :=
  fun _ => ⟨[(fun child _ => SharedResponse.defaultTable S child, 1)], 1, Nat.zero_lt_one, rfl⟩

private theorem evalNode_independent_of_laws (first second : districts.ResponseLaws)
    (target : (child : Fin S.count) → Option (S.Value child))
    (unit : districts.responseLatent.Assignment) (child : Fin S.count) :
    (districts.responseModel first).evalNodeUnder target unit child =
      (districts.responseModel second).evalNodeUnder target unit child := by
  rw [FiniteLatentSCM.evalNodeUnder, FiniteLatentSCM.evalNodeUnder]
  unfold FiniteLatentSCM.equationUnder
  cases selected : target child with
  | some _ => rfl
  | none =>
    have parents :
        (fun parent (_ : S.directed parent child = true) => (districts.responseModel first).evalNodeUnder target unit parent) =
        (fun parent (_ : S.directed parent child = true) => (districts.responseModel second).evalNodeUnder target unit parent) := by
      funext parent edge
      exact evalNode_independent_of_laws first second target unit parent
    rw [parents]
    rfl
termination_by child.val
decreasing_by exact S.directed_earlier edge

/-- The assignment read from a tuple of district response tables.
Evaluation uses the intervention and the fixed mechanism, independently
of which fitted law supplies those tables. -/
def interventionAssignment (intervention : HardIntervention S)
    (unit : districts.responseLatent.Assignment) : S.Assignment :=
  (districts.responseModel districts.evaluatorLaws).evalUnder intervention.value unit

/-- Pull an observed event back to the district response tables under
the requested intervention. The pullback does not use any factor law. -/
def eventIndicator (intervention : HardIntervention S) (event : Event S.Assignment)
    (unit : districts.responseLatent.Assignment) : Bool :=
  event (districts.interventionAssignment intervention unit)

private def eventReadout (intervention : HardIntervention S) (event : Event S.Assignment)
    (unit : districts.responseLatent.Assignment) : SignedRatio :=
  if districts.eventIndicator intervention event unit then SignedRatio.one else SignedRatio.zero

/-- The probability of a pulled-back event under the independent table
laws is its probability in the corresponding native intervention. -/
theorem eventIndicator_probVal (laws : districts.ResponseLaws) (intervention : HardIntervention S)
    (event : Event S.Assignment) :
    QProb.Equiv ((districts.responseModel laws).prior.probVal (districts.eventIndicator intervention event))
      ((districts.asProjectedModel laws).model.interventionalValue intervention event) := by
  let response := districts.responseModel laws
  apply QProb.equiv_symm
  refine QProb.equiv_trans (districts.nativeModel_interventionalValue laws intervention event)
    (QProb.equiv_trans (response.interventionalValue_eq intervention.value event)
      (response.prior.probVal_congr _ _ ?_))
  intro unit
  exact congrArg event (funext fun child =>
    districts.evalNode_independent_of_laws laws districts.evaluatorLaws intervention.value unit child)

private theorem mean_event (laws : districts.ResponseLaws) (intervention : HardIntervention S)
    (event : Event S.Assignment) :
    SignedRatio.Equiv (IndependentMomentProblem.mean laws (districts.eventReadout intervention event))
      ((districts.asProjectedModel laws).model.interventionalValue intervention event).toSignedRatio :=
  SignedRatio.equiv_trans
    ((⟨(districts.responseModel laws).prior⟩ : Distro districts.responseLatent.Assignment).rationalExpectation_indicator
      (districts.eventIndicator intervention event))
    (QProb.toSignedRatio_congr (districts.eventIndicator_probVal laws intervention event))

/-- The bounds include two actual models with the same supplied observed
law. The endpoint numbers are read directly from those models. -/
structure EventBounds (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (event : Event S.Assignment) where
  lowerModel : ProjectedHiddenDAGModel graph
  upperModel : ProjectedHiddenDAGModel graph
  lowerFits : NativeFits observed lowerModel
  upperFits : NativeFits observed upperModel
  bounds : ∀ original : ProjectedHiddenDAGModel graph, NativeFits observed original →
    QProb.LE (lowerModel.model.interventionalValue intervention event) (original.model.interventionalValue intervention event) ∧
    QProb.LE (original.model.interventionalValue intervention event) (upperModel.model.interventionalValue intervention event)

inductive EventBoundResult (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (event : Event S.Assignment) where
  | incompatible (excluded : ∀ original : ProjectedHiddenDAGModel graph, ¬ NativeFits observed original)
  | bounded (sharp : EventBounds (graph := graph) observed intervention event)

def solveEventBounds (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (event : Event S.Assignment) :
    EventBoundResult (graph := graph) observed intervention event :=
  match (districts.independentProblem observed).solveBounds (districts.eventReadout intervention event) with
  | .incompatible excluded => .incompatible (fun original fits =>
      excluded (districts.lawsOfNative original) (districts.nativeLaws_fit observed original fits))
  | .bounded sharp => .bounded ⟨districts.asProjectedModel sharp.lowerFactors, districts.asProjectedModel sharp.upperFactors,
      (districts.independentFits_iff observed _).mp sharp.lowerFits,
      (districts.independentFits_iff observed _).mp sharp.upperFits,
      fun original fits => by
        have bounded := sharp.bounds (districts.lawsOfNative original) (districts.nativeLaws_fit observed original fits)
        have represents := SignedRatio.equiv_trans (districts.mean_event (districts.lawsOfNative original) intervention event)
          (QProb.toSignedRatio_congr (districts.lawsOfNative_interventionalValue original intervention event))
        exact ⟨(SignedRatio.toSignedRatio_le_iff _ _).mp
          ((SignedRatio.le_congr (districts.mean_event _ intervention event) represents).mp bounded.1),
          (SignedRatio.toSignedRatio_le_iff _ _).mp
          ((SignedRatio.le_congr represents (districts.mean_event _ intervention event)).mp bounded.2)⟩⟩

def EventPointIdentified (observed : FiniteProbRecord S.Assignment)
    (intervention : HardIntervention S) (event : Event S.Assignment) : Prop :=
  (∃ original : ProjectedHiddenDAGModel graph, NativeFits observed original) ∧
    ∀ first second : ProjectedHiddenDAGModel graph, NativeFits observed first → NativeFits observed second →
      QProb.Equiv (first.model.interventionalValue intervention event) (second.model.interventionalValue intervention event)

theorem EventBounds.pointIdentified_iff {observed : FiniteProbRecord S.Assignment}
    {intervention : HardIntervention S} {event : Event S.Assignment}
    (sharp : EventBounds (graph := graph) observed intervention event) :
    EventPointIdentified (graph := graph) observed intervention event ↔
      QProb.Equiv (sharp.lowerModel.model.interventionalValue intervention event)
        (sharp.upperModel.model.interventionalValue intervention event) := by
  constructor
  · intro identified
    exact identified.2 sharp.lowerModel sharp.upperModel sharp.lowerFits sharp.upperFits
  · intro same
    refine ⟨⟨sharp.lowerModel, sharp.lowerFits⟩, ?_⟩
    have atLower (original : ProjectedHiddenDAGModel graph) (fits : NativeFits observed original) :
        SignedRatio.Equiv (original.model.interventionalValue intervention event).toSignedRatio
          (sharp.lowerModel.model.interventionalValue intervention event).toSignedRatio := by
      have bounded := sharp.bounds original fits
      exact SignedRatio.equiv_of_le_of_le
        ((SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm (QProb.toSignedRatio_congr same))).mp
          ((SignedRatio.toSignedRatio_le_iff _ _).mpr bounded.2))
        ((SignedRatio.toSignedRatio_le_iff _ _).mpr bounded.1)
    intro first second firstFits secondFits
    exact (QProb.toSignedRatio_equiv_iff _ _).mp
      (SignedRatio.equiv_trans (atLower first firstFits) (SignedRatio.equiv_symm (atLower second secondFits)))

end Thesis.Causality.CliqueDistrictPartition
