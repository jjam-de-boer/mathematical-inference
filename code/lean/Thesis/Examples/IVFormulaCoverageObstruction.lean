import Thesis.CausalTransport.NativeTerminalFormulaSelection
import Thesis.Examples.SupportOnlyIdentificationObstruction

/-!
# A fixed-law formula outside support-only certification

The saturated IV law identifies the control risk at (2/5), which is
also its observed treatment probability. The resulting formula is an
ordinary observational expression. Its fixed-law validity relies on the
numerical observational equalities. At the uniform IV law, the same
observable cell admits genuine disagreement about the control risk.
-/

namespace Thesis.Causality.Examples.IVFormulaCoverageObstruction

open Probability BinaryInstrumental ProbabilityCode
open NativeDemandEncoding.TerminalFormulaSelection
open SupportOnlyIdentificationObstruction
open BinaryInstrumentalCompatibility (assignment uniformLaw)

def controlKernel : Kernel signature :=
  ⟨NodeSet.singleton y, NodeSet.singleton x, NodeSet.empty⟩

def controlReference : signature.Assignment := assignment false false true

/-- Print (P(X=1)) at the saturated law. The fixed reference is part of
the observable term, independently of the zero-action causal reference. -/
def treatmentFormula : ProbabilityTerm signature :=
  .evaluateAt (assignment false true true)
    (.kernel ⟨NodeSet.singleton x, NodeSet.empty, NodeSet.empty⟩)

private theorem top_positive (law : FiniteProbRecord signature.Assignment) :
    0 < (law.probVal topEvent).num := by
  change 0 < FiniteProbRecord.eventMass law.atoms topEvent
  rw [FiniteProbRecord.eventMass_top, law.total_mass]
  exact law.den_pos

private theorem unitCondition : controlKernel.conditionEvent controlReference = topEvent := by
  funext sample
  exact (finAll_eq_true_iff ..).mpr (fun _ => rfl)

private theorem riskEvent : controlKernel.numeratorEvent controlReference = fun sample => sample y := by
  funext sample
  change (Kernel.agreesOn (NodeSet.singleton y) controlReference sample &&
    controlKernel.conditionEvent controlReference sample) = sample y
  rw [unitCondition, Kernel.agreesOn_singleton]
  cases value : sample y <;> rfl

private theorem controlIntervention :
    ({value := controlKernel.intervention controlReference} : HardIntervention signature) = intervention false := by
  suffices same : controlKernel.intervention controlReference = (intervention false).value by
    exact congrArg HardIntervention.mk same
  funext node
  rcases node_cases node with rfl | rfl | rfl <;> rfl

/-- At the literal control query, total conditioning yields the actual
hard-intervention risk, including an attained zero. -/
private def controlDenote {Q : FiniteLatentProjection signature}
    (native : FiniteHiddenDAGSCM signature Q) :
    ProbabilityResult.Equivalent (native.termDenote (.kernel controlKernel) controlReference)
      (some (native.interventionalValue (intervention false) (fun sample => sample y))) := by
  change ProbabilityResult.Equivalent (native.kernelDenote controlKernel controlReference) _
  rw [FiniteHiddenDAGSCM.kernelDenote, FiniteHiddenDAGSCM.kernelDistribution,
    if_pos (show controlKernel.hasAction = true by decide +kernel), controlIntervention, unitCondition, riskEvent]
  let law := native.interventionalDist (intervention false)
  let risk := law.probVal (fun sample => sample y)
  change ProbabilityResult.Equivalent (ProbabilityResult.divide (some risk) (some (law.probVal topEvent))) (some risk)
  simp only [ProbabilityResult.divide, dif_pos (top_positive law)]
  exact .value (QProb.div_equiv_of_den_equiv_one _ _ _ law.normalization)

def saturated_observed_treatment :
    ProbabilityResult.Equivalent (treatmentFormula.observationalDenote saturatedLaw controlReference)
      (some ⟨2, 5, by decide⟩) := by
  apply ProbabilityResult.Equivalent.value
  decide +kernel

theorem treatmentFormula_actionFree : treatmentFormula.ActionFree := fun _ => rfl

/-- Every finite native IV model fitted to the saturated whole law
agrees with this explicit observational formula. This uses the exact IV
risk bounds for the model's own hidden projection. -/
theorem fixedLawFormula {Q : FiniteLatentProjection signature}
    (native : FiniteHiddenDAGSCM signature Q) (graphMatch : HasIVProjection Q)
    (fitted : HasObservedLaw native saturatedLaw) :
    Nonempty (ProbabilityResult.Equivalent (native.termDenote (.kernel controlKernel) controlReference)
      (treatmentFormula.observationalDenote saturatedLaw controlReference)) := by
  have bounds := computedBounds_native_risks native graphMatch saturatedLaw fitted false
  have exactRisk : QProb.Equiv (native.interventionalValue (intervention false) (fun sample => sample y))
      ⟨2, 5, by decide⟩ :=
    QProb.equiv_of_le_of_le
      (QProb.le_congr (QProb.equiv_refl _) saturated_control_bounds.2 bounds.2)
      (QProb.le_congr saturated_control_bounds.1 (QProb.equiv_refl _) bounds.1)
  exact ⟨ProbabilityResult.trans (controlDenote native)
    (ProbabilityResult.trans (.value exactRisk) (ProbabilityResult.symm saturated_observed_treatment))⟩

theorem fixedLawFormula_on_model {Q : FiniteLatentProjection signature}
    (native : FiniteHiddenDAGSCM signature Q) (graphMatch : HasIVProjection Q)
    (fitted : HasObservedLaw native saturatedLaw) :
    Nonempty (ProbabilityResult.Equivalent (native.termDenote (.kernel controlKernel) controlReference)
      (treatmentFormula.observationalDenote native.observationalDist controlReference)) := by
  obtain ⟨formula⟩ := fixedLawFormula native graphMatch fitted
  exact ⟨ProbabilityResult.trans formula (ProbabilityResult.symm
    (ProbabilityTerm.observationalDenote_congr native.observationalDist saturatedLaw fitted treatmentFormula controlReference))⟩

private theorem fitted_support (native : FiniteHiddenDAGSCM signature projection)
    (fitted : HasObservedLaw native uniformLaw) : native.observationalDist.support = saturatedLaw.support := by
  rw [same_support]
  funext reference
  apply Bool.eq_iff_iff.mpr
  simp only [FiniteProbRecord.support, decide_eq_true_eq]
  exact QProb.equiv_num_pos_iff (fitted (FiniteProbRecord.singletonEvent reference))

private noncomputable def compareOnUniform {Q : FiniteLatentProjection signature}
    (profiles : List (NativeTemplateInstance Q))
    (graphSame : Q.observedGraph = projection.observedGraph)
    (native : FiniteHiddenDAGSCM signature projection) (fitted : HasObservedLaw native uniformLaw)
    (covered : ∃ entry, entry ∈ profiles ∧ CausalSupportAgreement entry.model native)
    (chosen : Available profiles controlKernel saturatedLaw controlReference) :
    ProbabilityResult.Equivalent
      (some (native.interventionalValue (intervention false) (fun sample => sample y)))
      (chosen.certificate.formula.observationalDenote uniformLaw controlReference) := by
  have same := congrArg (fun support => signature.assignmentEnumeration.map support) (fitted_support native fitted)
  have available := (chosen.certificate.available_eq_of_pattern_eq same controlReference).trans chosen.available
  have supported : native.TermSupportedAt chosen.certificate.source controlReference := by
    rw [chosen.source_exact]
    exact ⟨_, controlDenote native⟩
  have sound := chosen.certificate.soundAt native graphSame covered controlReference supported available
  have nativeEq : ProbabilityResult.Equivalent (native.termDenote (.kernel controlKernel) controlReference)
      (chosen.certificate.formula.observationalDenote native.observationalDist controlReference) := by
    rw [ProbabilityTerm.observationalDenote_eq_native native chosen.certificate.formula
      chosen.certificate.actionFree, ← chosen.source_exact]
    exact sound
  exact ProbabilityResult.trans (ProbabilityResult.symm (controlDenote native))
    (ProbabilityResult.trans nativeEq (ProbabilityTerm.observationalDenote_congr _ _ fitted _ _))

/-- Any profile list covering the uniform-law IV models must reject all
checked certificates at the saturated cell. Soundness at the uniform
law would otherwise force its incompatible causal risks to agree. -/
theorem noCheckedFormula {Q : FiniteLatentProjection signature}
    (profiles : List (NativeTemplateInstance Q))
    (graphSame : Q.observedGraph = projection.observedGraph)
    (covers : ∀ native : FiniteHiddenDAGSCM signature projection, HasObservedLaw native uniformLaw →
      ∃ entry, entry ∈ profiles ∧ CausalSupportAgreement entry.model native) :
    ¬ Nonempty (Available profiles controlKernel saturatedLaw controlReference) := by
  rintro ⟨chosen⟩
  apply BinaryInstrumentalIdentification.uniform_risk_not_identified false
  intro left right leftFitted rightFitted
  have agreement := ProbabilityResult.trans (compareOnUniform profiles graphSame left leftFitted
    (covers left leftFitted) chosen)
    (ProbabilityResult.symm (compareOnUniform profiles graphSame right rightFitted (covers right rightFitted) chosen))
  cases agreement with
  | value equal => exact equal

theorem fixedSelectorMisses :
    select projection.completeSupportCatalogue controlKernel saturatedLaw controlReference = none := by
  apply (select_none_iff ..).mpr
  exact noCheckedFormula _ rfl (fun native _ => native.completeSupportCatalogue_covers)

private theorem cliqueRootGraph_eq (graph : ObservedGraph signature) :
    graph.cliqueRootProjection.observedGraph = graph := by
  cases graph
  rfl

/-- Using the graph-wide catalogue still gives no certificate, since
both conflicting IV models occur in its covered class. -/
theorem projectedSelectorMisses :
    select projection.observedGraph.cliqueRootProjection.completeSupportCatalogue
      controlKernel saturatedLaw controlReference = none := by
  apply (select_none_iff ..).mpr
  apply noCheckedFormula _ (cliqueRootGraph_eq projection.observedGraph)
  intro native _
  let original := ProjectedHiddenDAGModel.ofModel (graph := projection.observedGraph) native (fun _ _ => rfl)
  exact original.completeSupportCatalogue_covers

end Thesis.Causality.Examples.IVFormulaCoverageObstruction
