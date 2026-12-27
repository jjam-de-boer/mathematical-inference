import Thesis.CausalTransport.SeparatedResponseSources
import Thesis.CausalTransport.ProjectedHiddenDAGModels
import Thesis.Probability.FiniteProductSplicing

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

variable {S : ObservedSignature.{u}} {count : Nat}

/-!
# Extract the product constraint from a native observed law

The input settings are root nodes with no bidirected edges to the
measured outputs or reporter. The outputs have only their designated
setting as a possible parent, and the reporter has no directed parents.
Thus the setting reads one subset of the collapsed independent sources,
while the entire response panel and report read the complement. This
independence is derived from the projection even when the original
model has arbitrary finite hidden topology.
-/

/-- The graph and declared value maps of a panel experiment. The
setting read and write maps agree on each possible factual input value. -/
structure MeasurementLayout (graph : ObservedGraph S) (count : Nat) where
  outputs : SeparatedOutputs graph count
  input : Fin count → Fin S.count
  reporter : Fin S.count
  inputAway : ∀ i j, input i ≠ outputs.node j
  reporterAway : ∀ i, input i ≠ reporter
  inputRoot : ∀ parent i, S.directed parent (input i) = false
  reporterRoot : ∀ parent, S.directed parent reporter = false
  outputParent : ∀ i parent, S.directed parent (outputs.node i) = true → parent = input i
  inputOutputSeparate : ∀ i j, graph.bidirected (input i) (outputs.node j) = false
  inputReporterSeparate : ∀ i, graph.bidirected (input i) reporter = false
  encode : (i : Fin count) → Bool → S.Value (input i)
  decode : (i : Fin count) → S.Value (input i) → Bool
  roundTrip : ∀ i value, encode i (decode i value) = value
  read : (i : Fin count) → S.Value (outputs.node i) → Bool
  readReport : S.Value reporter → Report count

namespace MeasurementLayout

private local instance : DecidableEq (Word count) :=
  FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)

variable {graph : ObservedGraph S} (layout : MeasurementLayout graph count)

def setting (observed : S.Assignment) : Word count :=
  fun i => layout.decode i (observed (layout.input i))

def violation (demand : Word count) (observed : S.Assignment) : Bool :=
  !((layout.readReport (observed layout.reporter)).accepts demand (layout.setting observed)
    (fun i => layout.read i (observed (layout.outputs.node i))))

def allReported (observed : S.Assignment) : Bool :=
  (layout.readReport (observed layout.reporter)).isAll

def parentRows (i : Fin count) (setting : Bool) : S.ParentValues (layout.outputs.node i) :=
  fun parent edge => (layout.outputParent i parent edge).symm ▸ layout.encode i setting

variable (model : FiniteLatentSCM S)

def panel : Panel model.latent.Assignment count where
  prior := model.prior
  response := fun unit i setting => layout.read i
    (model.mechanism (layout.outputs.node i) (layout.parentRows i setting) (fun source _ => unit source))
  report := fun unit => layout.readReport (model.eval unit layout.reporter)

private theorem parentRows_factual (observed : S.Assignment) (i : Fin count) :
    layout.parentRows i (layout.setting observed i) = fun parent _ => observed parent := by
  funext parent edge
  have identified := layout.outputParent i parent edge
  subst parent
  exact layout.roundTrip i _

private theorem panel_response_factual (unit : model.latent.Assignment) (i : Fin count) :
    (layout.panel model).response unit i (layout.setting (model.eval unit) i) =
      layout.read i (model.eval unit (layout.outputs.node i)) := by
  change layout.read i (model.mechanism (layout.outputs.node i) _ (fun source _ => unit source)) = _
  rw [layout.parentRows_factual]
  apply congrArg (layout.read i)
  exact (model.evalNodeUnder_unforced _ unit _ rfl).symm

private def usesSetting (source : Fin model.latent.count) : Bool :=
  finAny count (fun i => model.latent.incident source (layout.input i))

private theorem outside_settings
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (source : Fin model.latent.count) (child : Fin S.count)
    (apart : ∀ i, layout.input i ≠ child) (separate : ∀ i, graph.bidirected (layout.input i) child = false)
    (incident : model.latent.incident source child = true) :
    layout.usesSetting model source = false := by
  cases found : layout.usesSetting model source
  · rfl
  · obtain ⟨index, used⟩ := (finAny_eq_true_iff _).mp found
    have clique := model.rootChildMask_isClique graph projected source (layout.input index) child
      used incident (apart index)
    rw [separate index] at clique
    cases clique

private theorem setting_splice (left right : model.latent.Assignment) :
    layout.setting (model.eval (FiniteProduct.splice (layout.usesSetting model) left right)) =
      layout.setting (model.eval left) := by
  funext i
  apply congrArg (layout.decode i)
  apply model.evalNodeUnder_unforced_congr_incident _ _ _ _ rfl
  · intro parent edge
    rw [layout.inputRoot parent i] at edge
    cases edge
  · intro source incident
    have allocated : layout.usesSetting model source = true := (finAny_eq_true_iff _).mpr ⟨i, incident⟩
    simp only [FiniteProduct.splice, allocated, if_true]

private theorem panel_splice
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (left right : model.latent.Assignment) :
    (fun setting => (layout.panel model).observe setting (FiniteProduct.splice (layout.usesSetting model) left right)) =
      fun setting => (layout.panel model).observe setting right := by
  funext setting
  apply Prod.ext
  · funext i
    change layout.read i (model.mechanism (layout.outputs.node i) _ _) =
      layout.read i (model.mechanism (layout.outputs.node i) _ _)
    apply congrArg (layout.read i)
    congr 1
    funext source incident
    have outside := layout.outside_settings model projected source (layout.outputs.node i)
      (fun j => layout.inputAway j i) (fun j => layout.inputOutputSeparate j i) incident
    simp only [FiniteProduct.splice, outside, Bool.false_eq_true, if_false]
  · change layout.readReport (model.eval (FiniteProduct.splice (layout.usesSetting model) left right) layout.reporter) =
      layout.readReport (model.eval right layout.reporter)
    apply congrArg layout.readReport
    apply model.evalNodeUnder_unforced_congr_incident _ _ _ _ rfl
    · intro parent edge
      rw [layout.reporterRoot parent] at edge
      cases edge
    · intro source incident
      have outside := layout.outside_settings model projected source layout.reporter
        layout.reporterAway layout.inputReporterSeparate incident
      simp only [FiniteProduct.splice, outside, Bool.false_eq_true, if_false]

/-- Every setting row has zero violations whenever the joint observation
has zero violations and the setting occurs with positive probability.
The fixed-row model uses the same exogenous prior and reporting rule. -/
theorem panel_zero_of_observed
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (demand : Word count) (zero : (model.observationalValue (layout.violation demand)).num = 0)
    (support : ∀ setting, 0 <
      (model.observationalValue (fun observed => (layout.setting observed) == setting)).num) :
    ∀ setting, ((layout.panel model).prior.probVal (fun unit =>
      !(((layout.panel model).report unit).accepts demand setting ((layout.panel model).observe setting unit).1))).num = 0 := by
  let factual := fun unit => layout.setting (model.eval unit)
  let rows := fun unit setting => (layout.panel model).observe setting unit
  let rejects : Event (Word count × (Word count → Observation count)) :=
    fun pair => !((pair.2 pair.1).2.accepts demand pair.1 (pair.2 pair.1).1)
  have observational := model.observationalValue_eq (layout.violation demand)
  have reads := model.prior.probVal_congr (fun unit => layout.violation demand (model.eval unit))
    (fun unit => rejects (factual unit, rows unit)) (fun unit => by
      have replies : (fun i => (layout.panel model).response unit i (layout.setting (model.eval unit) i)) =
          fun i => layout.read i (model.eval unit (layout.outputs.node i)) :=
        funext (layout.panel_response_factual model unit)
      change (!(layout.readReport (model.eval unit layout.reporter)).accepts demand (factual unit)
        (fun i => layout.read i (model.eval unit (layout.outputs.node i)))) =
        (!(layout.readReport (model.eval unit layout.reporter)).accepts demand (factual unit)
          (fun i => (layout.panel model).response unit i (layout.setting (model.eval unit) i)))
      rw [replies])
  have product := FiniteProduct.readouts_product_probVal model.prior model.factor model.product_law
    model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq
    (layout.usesSetting model) factual rows (layout.setting_splice model)
    (layout.panel_splice model projected) rejects
  have productZero := (QProb.equiv_num_zero_iff (QProb.equiv_trans observational (QProb.equiv_trans reads product))).mp zero
  intro setting
  have sameTest (observed : S.Assignment) :
      ((layout.setting observed) == setting) = singletonEvent setting (layout.setting observed) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, singletonEvent, decide_eq_true_eq]
  have present := (QProb.equiv_num_pos_iff (model.observationalValue_eq
    (fun observed => (layout.setting observed) == setting))).mp (support setting)
  have settingPositive : (model.prior.map factual).EventPositive (singletonEvent setting) := by
    have agrees := model.prior.probVal_congr _ _ (fun unit => sameTest (model.eval unit))
    exact (QProb.equiv_num_pos_iff ((model.prior.map_probVal factual _))).mpr
      ((QProb.equiv_num_pos_iff agrees).mp present)
  have fixedZero := zero_at_supported_setting (model.prior.map factual) (model.prior.map rows)
    (fun x row => !((row x).2.accepts demand x (row x).1)) setting settingPositive productZero
  exact (QProb.equiv_num_zero_iff (model.prior.map_probVal rows _)).mp fixedZero

/-- The measured all-report mass equals a product of response rates in
every native fit of the declared projection. The only observed
requirements are setting support and zero report violations. -/
theorem native_allReported_eq_product
    {projection : FiniteLatentProjection S} (native : FiniteHiddenDAGSCM S projection)
    (projected : ∀ first second, projection.observedGraph.bidirected first second = graph.bidirected first second)
    (demand : Word count)
    (zero : (native.observationalValue (layout.violation demand)).num = 0)
    (support : ∀ setting, 0 <
      (native.observationalValue (fun observed => (layout.setting observed) == setting)).num) :
    let model := native.toLatentRootSCM
    let agrees := fun first second => (native.toLatentRootSCM_projectedGraph first second).trans (projected first second)
    (native.observationalValue layout.allReported).Equiv
      (FiniteProduct.qProduct count (fun i => (layout.outputs.factor model i).probVal
        (fun block => passes (demand i) (layout.outputs.localResponse model agrees layout.parentRows layout.read i block)))) := by
  let model := native.toLatentRootSCM
  have agrees (first second : Fin S.count) : model.latent.projectedBidirected first second = graph.bidirected first second :=
    (native.toLatentRootSCM_projectedGraph first second).trans (projected first second)
  have noViolations : (model.observationalValue (layout.violation demand)).num = 0 := by
    simpa only [model, native.toLatentRootSCM_observationalValue] using zero
  have settingSupport (setting : Word count) :
      0 < (model.observationalValue (fun observed => (layout.setting observed) == setting)).num := by
    simpa only [model, native.toLatentRootSCM_observationalValue] using support setting
  have chart := (layout.panel model).reportMass_eq_passMass demand
    (layout.panel_zero_of_observed model agrees demand noViolations settingSupport)
  have reports := model.observationalValue_eq layout.allReported
  have nativeLaw : model.observationalValue layout.allReported = native.observationalValue layout.allReported :=
    native.toLatentRootSCM_observationalValue _
  rw [nativeLaw] at reports
  exact QProb.equiv_trans reports (QProb.equiv_trans chart
    (layout.outputs.parityProduct model agrees layout.parentRows layout.read demand))

end MeasurementLayout
end Thesis.Causality.ResponseParityMeasurement
