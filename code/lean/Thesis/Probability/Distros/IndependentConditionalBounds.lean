import Thesis.Probability.Distros.IndependentMomentBounds
import Thesis.Probability.FiniteConditionalContrastOrder

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct

/-!
# Sharp supported conditional bounds on independent moment problems

The catalogue for joint rational readouts also suffices for conditional
events. Fix a proposed bound and subtract that bound times the evidence
mass from the joint mass. This contrast is a joint rational readout, so its
sign on the finite catalogue controls its sign on every fitted product.
Null-evidence products contribute zero to each contrast.

The solver scans the supported catalogue products using their actual
conditional values. Both extrema come with the product laws that attain
them. The absence of a supported catalogue product excludes positive
evidence throughout the fitted class.
-/

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

/-- A tuple of factor laws equipped with the evidence needed to condition
its joint record. Fitting the moment problem is a separate condition. -/
abbrev SupportedFactors (evidence : Event (Assignment n Value)) :=
  {laws : Factors Value // (record n Value laws).EventPositive evidence}

def SupportedFactors.conditionalValue {evidence : Event (Assignment n Value)}
    (point : SupportedFactors evidence) (event : Event (Assignment n Value)) : QProb :=
  ((record n Value point.val).conditionOn evidence point.property).probVal event

variable (evidence : Event (Assignment n Value))

/-- Retain only the catalogue products whose evidence is supported.
Null products remain available through the original catalogue. -/
def supportedCatalogue : List (SupportedFactors evidence) :=
  problem.catalogue.filterMap (fun laws =>
    if positive : (record n Value laws).EventPositive evidence then some ⟨laws, positive⟩ else none)

theorem mem_supportedCatalogue_iff (point : SupportedFactors evidence) :
    point ∈ problem.supportedCatalogue evidence ↔ point.val ∈ problem.catalogue := by
  rw [supportedCatalogue, List.mem_filterMap]
  constructor
  · rintro ⟨laws, listed, selected⟩
    split at selected
    · have same : laws = point.val := congrArg Subtype.val (Option.some.inj selected)
      exact same ▸ listed
    · cases selected
  · intro listed
    exact ⟨point.val, listed, dif_pos point.property⟩

/-- If any fitted product has positive evidence, one catalogue product
also has positive evidence. Use the evidence indicator as the readout. -/
private theorem supportedCatalogue_nonempty (point : SupportedFactors evidence)
    (fit : problem.Fits point.val) : ∃ candidate, candidate ∈ problem.supportedCatalogue evidence := by
  let indicator : Assignment n Value → SignedRatio := fun unit =>
    if evidence unit then SignedRatio.one else SignedRatio.zero
  obtain ⟨candidate, listed, upper⟩ := problem.catalogue_upper point.val fit indicator
  have asMean (laws : Factors Value) :
      SignedRatio.Equiv (mean laws indicator) ((record n Value laws).probVal evidence).toSignedRatio :=
    (⟨record n Value laws⟩ : Distro (Assignment n Value)).rationalExpectation_indicator evidence
  have probs := (SignedRatio.toSignedRatio_le_iff _ _).mp
    ((SignedRatio.le_congr (asMean point.val) (asMean candidate)).mp upper)
  have positive : (record n Value candidate).EventPositive evidence := QProb.num_pos_of_le probs point.property
  exact ⟨⟨candidate, positive⟩, (problem.mem_supportedCatalogue_iff evidence _).mpr listed⟩

variable (event : Event (Assignment n Value))

private def contrast (value : QProb) (unit : Assignment n Value) : SignedRatio :=
  ⟨FiniteProbRecord.conditionalContrast evidence event value unit, 1, Nat.zero_lt_one⟩

/-- A bound on the supported catalogue is valid for every supported
fitted product. Use contrast order to include null products in the
unconditional catalogue theorem without dividing by their evidence. -/
private theorem conditional_upper (value : QProb)
    (covers : ∀ candidate ∈ problem.supportedCatalogue evidence, QProb.LE (candidate.conditionalValue event) value)
    (point : SupportedFactors evidence) (fit : problem.Fits point.val) :
    QProb.LE (point.conditionalValue event) value := by
  obtain ⟨candidate, listed, upper⟩ := problem.catalogue_upper point.val fit (contrast evidence event value)
  apply ((record n Value point.val).rationalMean_conditionalContrast_le_zero_iff evidence event value point.property).mp
  apply SignedRatio.le_trans upper
  by_cases positive : (record n Value candidate).EventPositive evidence
  · let candidatePoint : SupportedFactors evidence := ⟨candidate, positive⟩
    exact ((record n Value candidate).rationalMean_conditionalContrast_le_zero_iff evidence event value positive).mpr
      (covers candidatePoint ((problem.mem_supportedCatalogue_iff evidence candidatePoint).mpr listed))
  · exact (SignedRatio.le_congr ((record n Value candidate).rationalMean_conditionalContrast_zero_of_not_positive
      evidence event value positive) (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl _)

private theorem conditional_lower (value : QProb)
    (covers : ∀ candidate ∈ problem.supportedCatalogue evidence, QProb.LE value (candidate.conditionalValue event))
    (point : SupportedFactors evidence) (fit : problem.Fits point.val) :
    QProb.LE value (point.conditionalValue event) := by
  obtain ⟨candidate, listed, lower⟩ := problem.catalogue_lower point.val fit (contrast evidence event value)
  apply ((record n Value point.val).zero_le_rationalMean_conditionalContrast_iff evidence event value point.property).mp
  refine SignedRatio.le_trans ?_ lower
  by_cases positive : (record n Value candidate).EventPositive evidence
  · let candidatePoint : SupportedFactors evidence := ⟨candidate, positive⟩
    exact ((record n Value candidate).zero_le_rationalMean_conditionalContrast_iff evidence event value positive).mpr
      (covers candidatePoint ((problem.mem_supportedCatalogue_iff evidence candidatePoint).mpr listed))
  · exact (SignedRatio.le_congr (SignedRatio.equiv_refl _)
      ((record n Value candidate).rationalMean_conditionalContrast_zero_of_not_positive
        evidence event value positive)).mpr (SignedRatio.le_refl _)

structure SharpConditionalBounds where
  lower : SupportedFactors evidence
  upper : SupportedFactors evidence
  lowerFits : problem.Fits lower.val
  upperFits : problem.Fits upper.val
  bounds : ∀ point : SupportedFactors evidence, problem.Fits point.val →
    QProb.LE (lower.conditionalValue event) (point.conditionalValue event) ∧
    QProb.LE (point.conditionalValue event) (upper.conditionalValue event)

inductive ConditionalBoundResult where
  | unsupported (excluded : ∀ point : SupportedFactors evidence, ¬ problem.Fits point.val)
  | bounded (sharp : problem.SharpConditionalBounds evidence event)

/-- Compute exact endpoints among products with positive evidence. An
unsupported result excludes a supported fit, and may also occur when the
unconditioned fitting problem itself is infeasible. -/
def solveConditionalBounds : problem.ConditionalBoundResult evidence event :=
  match listed : problem.supportedCatalogue evidence with
  | [] => .unsupported (fun point fit => by
      obtain ⟨candidate, member⟩ := problem.supportedCatalogue_nonempty evidence point fit
      rw [listed] at member
      exact List.not_mem_nil member)
  | first :: rest =>
    let high := maximizing (fun point => (point.conditionalValue event).toSignedRatio) first rest
    let low := maximizing (fun point => SignedRatio.neg (point.conditionalValue event).toSignedRatio) first rest
    .bounded ⟨low.val, high.val,
      problem.catalogue_fits _ ((problem.mem_supportedCatalogue_iff evidence low.val).mp
        (by rw [listed]; exact low.property.1)),
      problem.catalogue_fits _ ((problem.mem_supportedCatalogue_iff evidence high.val).mp
        (by rw [listed]; exact high.property.1)),
      fun point fit => ⟨
        problem.conditional_lower evidence event _ (fun candidate member => by
          rw [listed] at member
          exact (SignedRatio.toSignedRatio_le_iff _ _).mp
            ((SignedRatio.neg_le_neg_iff _ _).mp (low.property.2 candidate member))) point fit,
        problem.conditional_upper evidence event _ (fun candidate member => by
          rw [listed] at member
          exact (SignedRatio.toSignedRatio_le_iff _ _).mp (high.property.2 candidate member)) point fit⟩⟩

end Thesis.Probability.Distros.IndependentMomentProblem
