import Thesis.Causality.CounterfactualFactualReadout
import Thesis.CausalTransport.HiddenDAGCollapse
import Thesis.CausalTransport.BoundedNativeConditionalInspection

namespace Thesis.Causality

open Probability

/-!
# Factual readouts for original hidden DAGs

Every atom uses the original evaluator at one shared noise assignment.
The latent-root collapse preserves this evaluation pointwise under each
action, so the factual readout and its support test apply to the original
DAG without any restriction on hidden topology or alphabets.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}

namespace CounterfactualEvent

def nativeHolds (event : CounterfactualEvent S) (model : FiniteHiddenDAGSCM S P)
    (unit : model.NoiseAssignment) : Bool :=
  event.holdsWith (event.atoms.map (fun atom => model.evalObserved ⟨atom.action⟩ unit))

theorem nativeHolds_eq (event : CounterfactualEvent S) (model : FiniteHiddenDAGSCM S P)
    (unit : model.NoiseAssignment) :
    event.nativeHolds model unit = event.holds model.toLatentRootSCM unit := by
  rw [← event.holdsWith_atoms_map_eval model.toLatentRootSCM unit]
  apply congrArg event.holdsWith
  apply List.map_congr_left
  intro atom _
  exact (model.toLatentRootSCM_evalUnder ⟨atom.action⟩ unit).symm

end CounterfactualEvent

namespace CounterfactualQuery

def nativeDenote (query : CounterfactualQuery S) (model : FiniteHiddenDAGSCM S P) :
    ProbabilityResult.Result :=
  ProbabilityResult.divide
    (some (model.prior.probVal (fun unit => query.condition.nativeHolds model unit &&
      query.outcome.nativeHolds model unit)))
    (some (model.prior.probVal (query.condition.nativeHolds model)))

theorem nativeDenote_eq (query : CounterfactualQuery S) (model : FiniteHiddenDAGSCM S P) :
    query.nativeDenote model = query.denote model.toLatentRootSCM := by
  have events (event : CounterfactualEvent S) : event.nativeHolds model = event.holds model.toLatentRootSCM :=
    funext (event.nativeHolds_eq model)
  simp only [nativeDenote, denote, denominator, numerator, events]
  rfl

noncomputable def nativeFactualResult_sound (query : CounterfactualQuery S) (model : FiniteHiddenDAGSCM S P)
    (observed : FiniteProbRecord S.Assignment)
    (fits : ∀ event, QProb.Equiv (model.observationalValue event) (observed.probVal event))
    (readable : query.factualReadable = true) :
    ProbabilityResult.Equivalent (query.nativeDenote model) (query.factualResult observed) := by
  rw [query.nativeDenote_eq]
  exact query.factualResult_sound model.toLatentRootSCM observed
    (fun event => by rw [model.toLatentRootSCM_observationalValue]; exact fits event) readable

end CounterfactualQuery

namespace NativeConditionalQuery

/-- A usual interventional conditional reads both events in the same world. -/
def asCounterfactual (query : NativeConditionalQuery S) : CounterfactualQuery S :=
  ⟨CounterfactualEvent.assignmentEvent query.intervention.value query.event,
    CounterfactualEvent.assignmentEvent query.intervention.value query.evidence⟩

noncomputable def asCounterfactual_nativeDenote (query : NativeConditionalQuery S) (model : FiniteHiddenDAGSCM S P) :
    ProbabilityResult.Equivalent (query.asCounterfactual.nativeDenote model)
      (ProbabilityResult.divide
        (some (model.interventionalValue query.intervention (fun sample => query.evidence sample && query.event sample)))
        (some (model.interventionalValue query.intervention query.evidence))) := by
  rw [CounterfactualQuery.nativeDenote_eq]
  have holds (event : Event S.Assignment) :
      (CounterfactualEvent.assignmentEvent query.intervention.value event).holds model.toLatentRootSCM =
        fun unit => event (model.toLatentRootSCM.evalUnder query.intervention.value unit) :=
    funext (CounterfactualEvent.assignmentEvent_holds query.intervention.value event model.toLatentRootSCM)
  simp only [asCounterfactual, CounterfactualQuery.denote, CounterfactualQuery.numerator,
    CounterfactualQuery.denominator, holds]
  have pull (event : Event S.Assignment) :
      (model.toLatentRootSCM.prior.probVal
        (fun unit => event (model.toLatentRootSCM.evalUnder query.intervention.value unit))).Equiv
        (model.interventionalValue query.intervention event) := by
    rw [← model.toLatentRootSCM_interventionalValue]
    exact QProb.equiv_symm (model.toLatentRootSCM.interventionalValue_eq query.intervention.value event)
  exact ProbabilityResult.divide_congr (.value (pull (fun sample => query.evidence sample && query.event sample)))
    (.value (pull query.evidence))

end NativeConditionalQuery
end Thesis.Causality
