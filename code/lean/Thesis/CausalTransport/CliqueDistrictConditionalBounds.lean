import Thesis.CausalTransport.CliqueDistrictEventBounds
import Thesis.Probability.Distros.IndependentConditionalEntropyUpper
import Thesis.Probability.Distros.IndependentConditionalRanges
import Thesis.Probability.Distros.IndependentConditionalEntropy
import Thesis.Probability.AffineInterval

namespace Thesis.Causality.CliqueDistrictPartition

open Probability Probability.Distros

/-!
# Sharp supported conditional bounds on clique districts

Pull both the evidence and the target back to response tables under the
same intervention. The product bounds then optimize the conditional over
fitted models whose evidence is positive. Both endpoints transfer to
actual native models with the supplied projection. A separate optimization
of the evidence mass distinguishes universal support, mixed support and
an entirely null compatible class.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}
variable (observed : FiniteProbRecord S.Assignment)
variable (intervention : HardIntervention S) (evidence : Event S.Assignment)

/-- A fitted model whose intervention permits the specified conditional. -/
structure SupportedModel where
  model : ProjectedHiddenDAGModel graph
  fits : NativeFits observed model
  positive : (model.model.interventionalDist intervention).EventPositive evidence

variable (event : Event S.Assignment)

def SupportedModel.conditionalValue {observed : FiniteProbRecord S.Assignment}
    {intervention : HardIntervention S} {evidence : Event S.Assignment}
    (point : SupportedModel (graph := graph) observed intervention evidence) (event : Event S.Assignment) : QProb :=
  (((point.model.model.interventionalDist intervention).conditionOn evidence point.positive).probVal event)

/-- Conditional endpoints, each attained by a fitted model with positive
evidence. The inequalities quantify over all supported native models. -/
structure ConditionalBounds where
  lower : SupportedModel (graph := graph) observed intervention evidence
  upper : SupportedModel (graph := graph) observed intervention evidence
  bounds : ∀ point : SupportedModel (graph := graph) observed intervention evidence,
    QProb.LE (lower.conditionalValue event) (point.conditionalValue event) ∧
    QProb.LE (point.conditionalValue event) (upper.conditionalValue event)

def ConditionalPointIdentified : Prop :=
  Nonempty (SupportedModel (graph := graph) observed intervention evidence) ∧
    ∀ first second : SupportedModel (graph := graph) observed intervention evidence,
      QProb.Equiv (first.conditionalValue event) (second.conditionalValue event)

theorem ConditionalBounds.pointIdentified_iff
    (sharp : ConditionalBounds (graph := graph) observed intervention evidence event) :
    ConditionalPointIdentified (graph := graph) observed intervention evidence event ↔
      QProb.Equiv (sharp.lower.conditionalValue event) (sharp.upper.conditionalValue event) := by
  constructor
  · intro identified
    exact identified.2 sharp.lower sharp.upper
  · intro same
    have atLower (point : SupportedModel (graph := graph) observed intervention evidence) :
        QProb.Equiv (point.conditionalValue event) (sharp.lower.conditionalValue event) :=
      QProb.equiv_of_le_of_le
        (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm same) (sharp.bounds point).2)
        (sharp.bounds point).1
    exact ⟨⟨sharp.lower⟩, fun first second =>
      QProb.equiv_trans (atLower first) (QProb.equiv_symm (atLower second))⟩

/-- Among compatible classes with at least one supported model, report
whether evidence can also be null. The range supplies the positive
witness in either case. -/
inductive PositiveEvidenceSupport where
  | allSupported
      (every : ∀ original : ProjectedHiddenDAGModel graph, NativeFits observed original →
        (original.model.interventionalDist intervention).EventPositive evidence)
  | mixed (nullModel : ProjectedHiddenDAGModel graph) (fits : NativeFits observed nullModel)
      (nullEvidence : ¬ (nullModel.model.interventionalDist intervention).EventPositive evidence)

inductive ConditionalBoundResult where
  | incompatible (excluded : ∀ original : ProjectedHiddenDAGModel graph, ¬ NativeFits observed original)
  | unsupported (witness : ProjectedHiddenDAGModel graph) (fits : NativeFits observed witness)
      (excluded : ∀ original : ProjectedHiddenDAGModel graph, NativeFits observed original →
        ¬ (original.model.interventionalDist intervention).EventPositive evidence)
  | bounded (sharp : ConditionalBounds (graph := graph) observed intervention evidence event)
      (support : PositiveEvidenceSupport (graph := graph) observed intervention evidence)

variable (districts : CliqueDistrictPartition graph)

private abbrev ProductPoint :=
  IndependentMomentProblem.SupportedFactors (districts.eventIndicator intervention evidence)

private def toProductPoint (point : SupportedModel (graph := graph) observed intervention evidence) :
    districts.ProductPoint intervention evidence :=
  ⟨districts.lawsOfNative point.model, (QProb.equiv_num_pos_iff
    (QProb.equiv_trans (districts.eventIndicator_probVal _ intervention evidence)
      (districts.lawsOfNative_interventionalValue point.model intervention evidence))).mpr point.positive⟩

private def ofProductPoint (point : districts.ProductPoint intervention evidence)
    (fit : (districts.independentProblem observed).Fits point.val) :
    SupportedModel (graph := graph) observed intervention evidence :=
  ⟨districts.asProjectedModel point.val, (districts.independentFits_iff observed point.val).mp fit,
    (QProb.equiv_num_pos_iff (districts.eventIndicator_probVal point.val intervention evidence)).mp point.property⟩

/-- Agreement of the evidence and of the joint event suffices to transfer
an actual supported value. It is immaterial how either record presents
its atoms or denominators. -/
private theorem productValue_eq_native (point : districts.ProductPoint intervention evidence)
    (native : SupportedModel (graph := graph) observed intervention evidence)
    (same : ∀ test, QProb.Equiv
      ((districts.responseModel point.val).prior.probVal (districts.eventIndicator intervention test))
      (native.model.model.interventionalValue intervention test)) :
    QProb.Equiv (point.conditionalValue (districts.eventIndicator intervention event)) (native.conditionalValue event) := by
  let prior := (districts.responseModel point.val).prior
  exact QProb.equiv_trans
    (prior.conditionOn_probVal (districts.eventIndicator intervention evidence) _ point.property)
    (QProb.equiv_trans
      (QProb.div_congr (same (fun sample => evidence sample && event sample)) (same evidence)
        point.property native.positive)
      (QProb.equiv_symm ((native.model.model.interventionalDist intervention).conditionOn_probVal evidence event native.positive)))

private def boundsOfProduct
    (sharp : (districts.independentProblem observed).SharpConditionalBounds
      (districts.eventIndicator intervention evidence) (districts.eventIndicator intervention event)) :
    ConditionalBounds (graph := graph) observed intervention evidence event where
  lower := districts.ofProductPoint observed intervention evidence sharp.lower sharp.lowerFits
  upper := districts.ofProductPoint observed intervention evidence sharp.upper sharp.upperFits
  bounds := by
    intro native
    let point := districts.toProductPoint observed intervention evidence native
    have fit := districts.nativeLaws_fit observed native.model native.fits
    have inequalities := sharp.bounds point fit
    have transfer := districts.productValue_eq_native observed intervention evidence event point native
      (fun test => QProb.equiv_trans (districts.eventIndicator_probVal _ intervention test)
        (districts.lawsOfNative_interventionalValue native.model intervention test))
    exact ⟨QProb.le_congr
      (districts.productValue_eq_native observed intervention evidence event sharp.lower _
        (districts.eventIndicator_probVal _ intervention)) transfer inequalities.1,
      QProb.le_congr transfer
        (districts.productValue_eq_native observed intervention evidence event sharp.upper _
          (districts.eventIndicator_probVal _ intervention)) inequalities.2⟩

/-- Evidence compatibility is decided first. Only the branch with a
positive-evidence witness computes conditional extrema. A null model
can coexist with these extrema without acquiring a conditional value. -/
def solveConditionalBounds : ConditionalBoundResult (graph := graph) observed intervention evidence event :=
  match districts.solveEventBounds observed intervention evidence with
  | .incompatible excluded => .incompatible excluded
  | .bounded evidenceBounds =>
    if upperPositive : (evidenceBounds.upperModel.model.interventionalDist intervention).EventPositive evidence then
      match (districts.independentProblem observed).solveConditionalBounds
          (districts.eventIndicator intervention evidence) (districts.eventIndicator intervention event) with
      | .unsupported excluded =>
        let witness : SupportedModel (graph := graph) observed intervention evidence :=
          ⟨evidenceBounds.upperModel, evidenceBounds.upperFits, upperPositive⟩
        False.elim (excluded (districts.toProductPoint observed intervention evidence witness)
          (districts.nativeLaws_fit observed witness.model witness.fits))
      | .bounded sharp =>
        .bounded (districts.boundsOfProduct observed intervention evidence event sharp)
          (if lowerPositive : (evidenceBounds.lowerModel.model.interventionalDist intervention).EventPositive evidence then
            .allSupported (fun original fits => QProb.num_pos_of_le (evidenceBounds.bounds original fits).1 lowerPositive)
          else .mixed evidenceBounds.lowerModel evidenceBounds.lowerFits lowerPositive)
    else
      .unsupported evidenceBounds.upperModel evidenceBounds.upperFits
        (fun original fits positive => upperPositive (QProb.num_pos_of_le (evidenceBounds.bounds original fits).2 positive))

/-- Realize a rational probability between the two certified endpoints.
Map both native endpoints to fitted factor laws, take a supported
district-wise interpolation, and realize its actual native model. -/
def ConditionalBounds.pointBetween
    (sharp : ConditionalBounds (graph := graph) observed intervention evidence event)
    (value : QProb)
    (lowerBound : QProb.LE (sharp.lower.conditionalValue event) value)
    (upperBound : QProb.LE value (sharp.upper.conditionalValue event)) :
    {point : SupportedModel (graph := graph) observed intervention evidence //
      QProb.Equiv (point.conditionalValue event) value} := by
  let lower := districts.toProductPoint observed intervention evidence sharp.lower
  let upper := districts.toProductPoint observed intervention evidence sharp.upper
  have lowerFit := districts.nativeLaws_fit observed sharp.lower.model sharp.lower.fits
  have upperFit := districts.nativeLaws_fit observed sharp.upper.model sharp.upper.fits
  have preserved (native : SupportedModel (graph := graph) observed intervention evidence) :
      QProb.Equiv ((districts.toProductPoint observed intervention evidence native).conditionalValue
        (districts.eventIndicator intervention event)) (native.conditionalValue event) :=
    districts.productValue_eq_native observed intervention evidence event _ native
      (fun test => QProb.equiv_trans (districts.eventIndicator_probVal _ intervention test)
        (districts.lawsOfNative_interventionalValue native.model intervention test))
  let attained := (districts.independentProblem observed).pointBetween
    (districts.eventIndicator intervention evidence) lower upper lowerFit upperFit
    (districts.eventIndicator intervention event) value
    (QProb.le_congr (QProb.equiv_symm (preserved sharp.lower)) (QProb.equiv_refl _) lowerBound)
    (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (preserved sharp.upper)) upperBound)
  let point := districts.ofProductPoint observed intervention evidence attained.val attained.property.1
  exact ⟨point, QProb.equiv_trans
    (QProb.equiv_symm (districts.productValue_eq_native observed intervention evidence event attained.val point
      (districts.eventIndicator_probVal _ intervention))) attained.property.2⟩

include districts in
/-- The attained set at a fixed observed law consists of every rational
probability in the closed interval, with the original support condition. -/
theorem ConditionalBounds.attainable_iff_bounds
    (sharp : ConditionalBounds (graph := graph) observed intervention evidence event) (value : QProb) :
    (∃ point : SupportedModel (graph := graph) observed intervention evidence,
      QProb.Equiv (point.conditionalValue event) value) ↔
      QProb.LE (sharp.lower.conditionalValue event) value ∧
        QProb.LE value (sharp.upper.conditionalValue event) := by
  constructor
  · rintro ⟨point, same⟩
    exact ⟨QProb.le_congr (QProb.equiv_refl _) same (sharp.bounds point).1,
      QProb.le_congr same (QProb.equiv_refl _) (sharp.bounds point).2⟩
  · rintro ⟨lowerBound, upperBound⟩
    let attained := ConditionalBounds.pointBetween observed intervention evidence event districts sharp value lowerBound upperBound
    exact ⟨attained.val, attained.property⟩

section EntropyMinimum

variable {B : Type v} [DecidableEq B] (readout : S.Assignment → B) (grid : EntropyGrid B)
variable (complete : ∀ value, value ∈ grid.cells)

/-- Entropy of the actual outcome readout at the supported intervention
and evidence of a native fitted model. -/
def SupportedModel.readoutEntropy {observed : FiniteProbRecord S.Assignment}
    {intervention : HardIntervention S} {evidence : Event S.Assignment}
    (point : SupportedModel (graph := graph) observed intervention evidence) : ExactLog :=
  conditionalReadoutEntropy (point.model.model.interventionalDist intervention) evidence point.positive readout grid complete

private theorem productEntropy_eq_native (point : districts.ProductPoint intervention evidence)
    (native : SupportedModel (graph := graph) observed intervention evidence)
    (same : ∀ test, QProb.Equiv
      ((districts.responseModel point.val).prior.probVal (districts.eventIndicator intervention test))
      (native.model.model.interventionalValue intervention test)) :
    ExactLog.Equiv (point.readoutEntropy (districts.eventIndicator intervention evidence)
      (fun unit => readout (districts.interventionAssignment intervention unit)) grid complete)
      (native.readoutEntropy readout grid complete) := by
  apply Distro.entropy_sameLaw _ grid (fun atom _ _ => complete atom.1) (fun atom _ _ => complete atom.1)
  intro query
  let event := fun x => query (readout x)
  let prior := (districts.responseModel point.val).prior
  let law := native.model.model.interventionalDist intervention
  exact QProb.equiv_trans ((prior.conditionOn (districts.eventIndicator intervention evidence) point.property).map_probVal
    (fun unit => readout (districts.interventionAssignment intervention unit)) query)
    (QProb.equiv_trans (districts.productValue_eq_native observed intervention evidence event point native same)
      (QProb.equiv_symm ((law.conditionOn evidence native.positive).map_probVal readout query)))

/-- The actual native entropy minimizer has a compatible law and positive
evidence. Its bound ranges over every native model where the conditional
readout is defined. -/
structure ConditionalEntropyMinimum where
  minimizer : SupportedModel (graph := graph) observed intervention evidence
  lower : ∀ point : SupportedModel (graph := graph) observed intervention evidence,
    ExactLog.LE (minimizer.readoutEntropy readout grid complete) (point.readoutEntropy readout grid complete)

inductive ConditionalEntropyMinimumResult where
  | incompatible (excluded : ∀ model : ProjectedHiddenDAGModel graph, ¬ NativeFits observed model)
  | unsupported (model : ProjectedHiddenDAGModel graph) (fits : NativeFits observed model)
      (excluded : ∀ model : ProjectedHiddenDAGModel graph, NativeFits observed model →
        ¬ (model.model.interventionalDist intervention).EventPositive evidence)
  | minimum (sharp : ConditionalEntropyMinimum (graph := graph) observed intervention evidence readout grid complete)
      (support : PositiveEvidenceSupport (graph := graph) observed intervention evidence)

private def entropyMinimumOfProduct
    (sharp : (districts.independentProblem observed).SharpConditionalEntropyMinimum
      (districts.eventIndicator intervention evidence)
      (fun unit => readout (districts.interventionAssignment intervention unit)) grid complete) :
    ConditionalEntropyMinimum (graph := graph) observed intervention evidence readout grid complete where
  minimizer := districts.ofProductPoint observed intervention evidence sharp.minimizer sharp.fits
  lower := by
    intro native
    let point := districts.toProductPoint observed intervention evidence native
    have fit := districts.nativeLaws_fit observed native.model native.fits
    have first := districts.productEntropy_eq_native observed intervention evidence readout grid complete sharp.minimizer
      (districts.ofProductPoint observed intervention evidence sharp.minimizer sharp.fits)
      (districts.eventIndicator_probVal _ intervention)
    have second := districts.productEntropy_eq_native observed intervention evidence readout grid complete point native
      (fun event => QProb.equiv_trans (districts.eventIndicator_probVal _ intervention event)
        (districts.lawsOfNative_interventionalValue native.model intervention event))
    exact (ExactLog.le_congr first second).mp (sharp.bound point fit)

/-- Exact supported minimum for clique districts and a fixed evidence
event under intervention. A compatible class with both supported and
null models still returns the attaining supported model, along with a
null witness. An entirely null class has no entropy result. -/
def solveConditionalEntropyMinimum :
    ConditionalEntropyMinimumResult (graph := graph) observed intervention evidence readout grid complete :=
  match districts.solveEventBounds observed intervention evidence with
  | .incompatible excluded => .incompatible excluded
  | .bounded support =>
    if positive : (support.upperModel.model.interventionalDist intervention).EventPositive evidence then
      match (districts.independentProblem observed).solveConditionalEntropyMinimum
          (districts.eventIndicator intervention evidence)
          (fun unit => readout (districts.interventionAssignment intervention unit)) grid complete with
      | .unsupported excluded =>
        let witness : SupportedModel (graph := graph) observed intervention evidence :=
          ⟨support.upperModel, support.upperFits, positive⟩
        False.elim (excluded (districts.toProductPoint observed intervention evidence witness)
          (districts.nativeLaws_fit observed witness.model witness.fits))
      | .minimum sharp =>
        .minimum (districts.entropyMinimumOfProduct observed intervention evidence readout grid complete sharp)
          (if lowerPositive : (support.lowerModel.model.interventionalDist intervention).EventPositive evidence then
            .allSupported (fun original fits => QProb.num_pos_of_le (support.bounds original fits).1 lowerPositive)
          else .mixed support.lowerModel support.lowerFits lowerPositive)
    else
      .unsupported support.upperModel support.upperFits
        (fun original fits supported => positive (QProb.num_pos_of_le (support.bounds original fits).2 supported))

end EntropyMinimum

section EntropyUpper

variable {B : Type v} [DecidableEq B] (readout : S.Assignment → B) (grid : EntropyGrid B)
variable (complete : ∀ value, value ∈ grid.cells) (tolerance : QProb)

/-- Certified upper endpoint in bits for the whole fitted native
clique-district class. Both transfer directions preserve the complete
interventional law, hence also the evidence and every conditional
readout event. The witness is a fitted native model with support. -/
structure ConditionalEntropyUpper where
  witness : SupportedModel (graph := graph) observed intervention evidence
  lower : SignedRatio
  upper : SignedRatio
  lower_bound : ExactLog.LE (ExactLog.ofSignedRatio lower) (witness.readoutEntropy readout grid complete)
  upper_bound : ∀ point : SupportedModel (graph := graph) observed intervention evidence,
    ExactLog.LE (point.readoutEntropy readout grid complete) (ExactLog.ofSignedRatio upper)
  width : SignedRatio.LE (SignedRatio.sub upper lower) tolerance.toSignedRatio

inductive ConditionalEntropyUpperResult where
  | incompatible (excluded : ∀ model : ProjectedHiddenDAGModel graph, ¬ NativeFits observed model)
  | unsupported (model : ProjectedHiddenDAGModel graph) (fits : NativeFits observed model)
      (excluded : ∀ model : ProjectedHiddenDAGModel graph, NativeFits observed model →
        ¬ (model.model.interventionalDist intervention).EventPositive evidence)
  | bounded (sharp : ConditionalEntropyUpper (graph := graph) observed intervention evidence readout grid complete tolerance)
      (support : PositiveEvidenceSupport (graph := graph) observed intervention evidence)

private def entropyUpperOfProduct
    (sharp : (districts.independentProblem observed).SharpConditionalEntropyUpper
      (districts.eventIndicator intervention evidence)
      (fun unit => readout (districts.interventionAssignment intervention unit)) grid complete tolerance) :
    ConditionalEntropyUpper (graph := graph) observed intervention evidence readout grid complete tolerance where
  witness := districts.ofProductPoint observed intervention evidence sharp.witness sharp.fits
  lower := sharp.lower
  upper := sharp.upper
  lower_bound := by
    have same := districts.productEntropy_eq_native observed intervention evidence readout grid complete sharp.witness
      (districts.ofProductPoint observed intervention evidence sharp.witness sharp.fits)
      (districts.eventIndicator_probVal _ intervention)
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) same).mp sharp.lower_bound
  upper_bound := by
    intro native
    let point := districts.toProductPoint observed intervention evidence native
    have fit := districts.nativeLaws_fit observed native.model native.fits
    have same := districts.productEntropy_eq_native observed intervention evidence readout grid complete point native
      (fun event => QProb.equiv_trans (districts.eventIndicator_probVal _ intervention event)
        (districts.lawsOfNative_interventionalValue native.model intervention event))
    exact (ExactLog.le_congr same (ExactLog.equiv_refl _)).mp (sharp.upper_bound point fit)
  width := sharp.width

/-- A readout may be fixed by the evidence itself. Check all observed
assignments, including those absent from the sample. This avoids chart
search for a conditional law that is already known to be a point mass. -/
private def constantEvidenceReadout :
    Option {value : B // ∀ state, evidence state = true → readout state = value} :=
  match S.assignmentEnumeration.find? evidence with
  | none => none
  | some first =>
    if checked : S.assignmentEnumeration.all
        (fun state => !evidence state || decide (readout state = readout first)) = true then
      some ⟨readout first, fun state selected => by
        have same := List.all_eq_true.mp checked state (S.assignmentEnumeration_complete state)
        simpa only [selected, Bool.not_true, Bool.false_or, decide_eq_true_eq] using same⟩
    else none

private theorem conditionalEntropy_constant (point : SupportedModel (graph := graph) observed intervention evidence)
    (value : B) (constant : ∀ state, evidence state = true → readout state = value) :
    ExactLog.Equiv (point.readoutEntropy readout grid complete) ExactLog.zero := by
  let law := point.model.model.interventionalDist intervention
  change ExactLog.Equiv (ExactLog.listSum (grid.cells.map fun cell =>
    entropyTerm ((conditionalReadout law evidence point.positive readout).pmf cell))) ExactLog.zero
  rw [← ExactLog.listSum_map_zero grid.cells]
  apply ExactLog.listSum_map_congr
  intro cell _
  let query := FiniteProbRecord.singletonEvent cell
  have mass := QProb.equiv_trans ((law.conditionOn evidence point.positive).map_probVal readout query)
    (law.conditionOn_probVal evidence (fun state => query (readout state)) point.positive)
  refine ExactLog.equiv_trans (entropyTerm_congr mass) ?_
  cases holds : query value with
  | false =>
    have same : (fun state => evidence state && query (readout state)) = (fun _ => false) := by
      funext state
      cases selected : evidence state
      · rfl
      · rw [constant state selected, holds]
        rfl
    rw [same]
    have zero := QProb.div_congr law.probVal_false (QProb.equiv_refl (law.probVal evidence)) point.positive point.positive
    refine ExactLog.equiv_trans (entropyTerm_congr zero) ?_
    have zeroDiv : QProb.Equiv (QProb.div QProb.zero (law.probVal evidence) point.positive) QProb.zero := by
      simp only [QProb.Equiv, QProb.div, QProb.zero, Nat.zero_mul]
    exact entropyTerm_congr zeroDiv
  | true =>
    have same : (fun state => evidence state && query (readout state)) = evidence := by
      funext state
      cases selected : evidence state
      · rfl
      · rw [constant state selected, holds]
        rfl
    rw [same]
    exact ExactLog.equiv_trans (entropyTerm_congr (QProb.div_self (law.probVal evidence) point.positive)) (ExactLog.equiv_refl _)

/-- Certified approximation to the supremum, which can be unattained
when admissible laws approach zero evidence. District representation
is used twice: it covers every fitted native law by admissible
independent factors and realizes the returned fitted factors as a
native model. Support classification remains the exact event result. -/
def solveConditionalEntropyUpper (positiveTolerance : 0 < tolerance.num) :
    ConditionalEntropyUpperResult (graph := graph) observed intervention evidence readout grid complete tolerance :=
  match districts.solveEventBounds observed intervention evidence with
  | .incompatible excluded => .incompatible excluded
  | .bounded support =>
    if positive : (support.upperModel.model.interventionalDist intervention).EventPositive evidence then
      let witness : SupportedModel (graph := graph) observed intervention evidence :=
        ⟨support.upperModel, support.upperFits, positive⟩
      let classification : PositiveEvidenceSupport (graph := graph) observed intervention evidence :=
        if lowerPositive : (support.lowerModel.model.interventionalDist intervention).EventPositive evidence then
          .allSupported (fun original fits => QProb.num_pos_of_le (support.bounds original fits).1 lowerPositive)
        else .mixed support.lowerModel support.lowerFits lowerPositive
      match constantEvidenceReadout evidence readout with
      | some constant =>
        .bounded {
          witness := witness
          lower := SignedRatio.zero
          upper := SignedRatio.zero
          lower_bound := ((ExactLog.equiv_iff_le _ _).mp (conditionalEntropy_constant observed intervention evidence readout grid complete witness
            constant.val constant.property)).2
          upper_bound := fun point => ((ExactLog.equiv_iff_le _ _).mp (conditionalEntropy_constant observed intervention evidence readout grid complete point
            constant.val constant.property)).1
          width := (SignedRatio.zero_le_iff_nonnegative _).mpr (QProb.toSignedRatio_nonnegative tolerance)
        } classification
      | none =>
        match (districts.independentProblem observed).solveConditionalEntropyUpper
            (districts.eventIndicator intervention evidence)
            (fun unit => readout (districts.interventionAssignment intervention unit)) grid complete tolerance positiveTolerance with
        | .unsupported excluded =>
          False.elim (excluded (districts.toProductPoint observed intervention evidence witness)
            (districts.nativeLaws_fit observed witness.model witness.fits))
        | .bounded sharp =>
          .bounded (districts.entropyUpperOfProduct observed intervention evidence readout grid complete tolerance sharp) classification
    else
      .unsupported support.upperModel support.upperFits
        (fun original fits supported => positive (QProb.num_pos_of_le (support.bounds original fits).2 supported))

end EntropyUpper

end Thesis.Causality.CliqueDistrictPartition
