import Thesis.Causality.CliqueDistrictFitting
import Thesis.CausalTransport.ProjectedHiddenDAGModels

namespace Thesis.Causality.CliqueDistrictPartition

open Probability

/-!
# Projection-wide coverage by independent clique-district responses

The original class allows every finite hidden DAG with the given
observed projection. Hidden-DAG collapse followed by grouping and
tabulation produces one rational response law per district. Conversely
any tuple of district laws is realized by an actual native hidden DAG
in exactly the requested projection. Both constructions preserve hard
interventions, including those at observationally null assignments.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S} (districts : CliqueDistrictPartition graph)

def nativeModel (laws : districts.ResponseLaws) : FiniteHiddenDAGSCM S districts.responseLatent.rootProjection :=
  LatentRootNative.model (districts.responseModel laws)

def asProjectedModel (laws : districts.ResponseLaws) : ProjectedHiddenDAGModel graph :=
  ProjectedHiddenDAGModel.ofModel (districts.nativeModel laws) (districts.responseModel_projected laws)

theorem nativeModel_interventionalValue (laws : districts.ResponseLaws)
    (intervention : HardIntervention S) (event : Event S.Assignment) :
    QProb.Equiv ((districts.nativeModel laws).interventionalValue intervention event)
      ((districts.responseModel laws).interventionalValue intervention.value event) :=
  LatentRootNative.interventionalValue (districts.responseModel laws) intervention event

private theorem collapsed_projected (original : ProjectedHiddenDAGModel graph) (left right : Fin S.count) :
    original.model.toLatentRootSCM.latent.projectedBidirected left right = graph.bidirected left right :=
  (original.model.toLatentRootSCM_projectedGraph left right).trans (original.projected left right)

def lawsOfNative (original : ProjectedHiddenDAGModel graph) : districts.ResponseLaws :=
  districts.lawsOf original.model.toLatentRootSCM (collapsed_projected original)

theorem lawsOfNative_interventionalValue (original : ProjectedHiddenDAGModel graph)
    (intervention : HardIntervention S) (event : Event S.Assignment) :
    QProb.Equiv ((districts.asProjectedModel (districts.lawsOfNative original)).model.interventionalValue intervention event)
      (original.model.interventionalValue intervention event) := by
  have collapsed := districts.lawsOf_interventionalValue original.model.toLatentRootSCM
    (collapsed_projected original) intervention.value event
  rw [original.model.toLatentRootSCM_interventionalValue intervention event] at collapsed
  exact QProb.equiv_trans (districts.nativeModel_interventionalValue _ intervention event) collapsed

theorem lawsOfNative_observationalValue (original : ProjectedHiddenDAGModel graph) (event : Event S.Assignment) :
    QProb.Equiv ((districts.asProjectedModel (districts.lawsOfNative original)).model.observationalValue event)
      (original.model.observationalValue event) :=
  districts.lawsOfNative_interventionalValue original (HardIntervention.empty S) event

theorem lawsOfNative_eventPositive_iff (original : ProjectedHiddenDAGModel graph)
    (intervention : HardIntervention S) (evidence : Event S.Assignment) :
    ((districts.asProjectedModel (districts.lawsOfNative original)).model.interventionalDist intervention).EventPositive evidence ↔
      (original.model.interventionalDist intervention).EventPositive evidence :=
  QProb.equiv_num_pos_iff (districts.lawsOfNative_interventionalValue original intervention evidence)

/-- The district row equations characterize observational fitting
for the actual native realization in the supplied projection. -/
theorem nativeFit_iff_prefixRows (laws : districts.ResponseLaws) (observed : FiniteProbRecord S.Assignment) :
    (∀ event, QProb.Equiv ((districts.nativeModel laws).observationalValue event) (observed.probVal event)) ↔
      ∀ reference node, districts.prefixRow laws observed reference node := by
  rw [← districts.observationalFit_iff_prefixRows laws observed]
  constructor
  · intro fit event
    exact QProb.equiv_trans (QProb.equiv_symm
      (districts.nativeModel_interventionalValue laws (HardIntervention.empty S) event)) (fit event)
  · intro fit event
    exact QProb.equiv_trans (districts.nativeModel_interventionalValue laws (HardIntervention.empty S) event) (fit event)

/-- Every fitting original hidden DAG yields a solution of the district
row constraints, and any solution makes an actual fitting native model. -/
theorem projectedFit_iff_exists_prefixRows (observed : FiniteProbRecord S.Assignment) :
    (∃ original : ProjectedHiddenDAGModel graph,
      ∀ event, QProb.Equiv (original.model.observationalValue event) (observed.probVal event)) ↔
    ∃ laws : districts.ResponseLaws, ∀ reference node, districts.prefixRow laws observed reference node := by
  constructor
  · rintro ⟨original, fit⟩
    refine ⟨districts.lawsOfNative original, (districts.nativeFit_iff_prefixRows _ observed).mp ?_⟩
    intro event
    exact QProb.equiv_trans (districts.lawsOfNative_observationalValue original event) (fit event)
  · rintro ⟨laws, rows⟩
    exact ⟨districts.asProjectedModel laws, (districts.nativeFit_iff_prefixRows laws observed).mpr rows⟩

end Thesis.Causality.CliqueDistrictPartition
