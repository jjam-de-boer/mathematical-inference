import Thesis.CausalTransport.HiddenDAGPolynomialRealization
import Thesis.CausalTransport.ProjectionTemplateRepresentation

namespace Thesis.Causality

open Probability

/-!
# Finite polynomial feasibility at a fixed observed projection

For a fixed observed law and finite list of queries, the projection has a
finite catalogue of structural templates. Each template contributes one
system of polynomial constraints on independent rational source weights.
A satisfying assignment constructs an actual model in the original class.
Conversely, every model in the original class is represented in the
catalogue with exactly the observed law and the requested query values.

Existence of a model meeting a condition on the requested values is
equivalent to existence of an assignment meeting that condition on one
system, provided the condition respects rational equivalence. The
assignment has no denominator bound. Deciding its existence is separate.
-/

variable {S : ObservedSignature.{0}}

/-- A template can be instantiated precisely when each source alphabet
has a value. Zero-cardinality candidates have no finite probability law. -/
abbrev PolynomialTemplate (graph : ObservedGraph S) :=
  { template : graph.cliqueRootProjection.hiddenDAG.CodeNativeTemplate //
    ∀ node, 0 < template.entry.shape.sourceCard node }

def ObservedGraph.polynomialTemplates (graph : ObservedGraph S) (queryCount : Nat) :
    List (PolynomialTemplate graph) :=
  (graph.cliqueRootProjection.hiddenDAG.nativeTemplateCatalogue
    (FiniteHiddenDAGSCM.representationNodeBound graph.cliqueRootProjection queryCount)
    (FiniteHiddenDAGSCM.representationSourceBound S queryCount)).filterMap fun template =>
      if inhabited : ∀ node, 0 < template.entry.shape.sourceCard node then some ⟨template, inhabited⟩ else none

namespace PolynomialTemplate

variable {graph : ObservedGraph S}

/-- The seed law only instantiates the template's interface. The
polynomials depend on the source alphabet and mechanism, and the
fitted model replaces this law by the reconstructed source factors. -/
def seed (template : PolynomialTemplate graph) : FiniteHiddenDAGSCM S graph.cliqueRootProjection :=
  template.val.model fun node => ⟨[(⟨0, template.property node⟩, 1)], 1, Nat.zero_lt_one, rfl⟩

private theorem factor_card_pos {card : Nat} (factor : FiniteProbRecord (Fin card)) : 0 < card := by
  cases atoms : factor.atoms with
  | nil =>
      have mass := factor.total_mass
      rw [atoms] at mass
      change 0 = factor.den at mass
      exact False.elim (Nat.ne_of_gt factor.den_pos mass.symm)
  | cons first _ => exact Nat.zero_lt_of_lt first.1.isLt

private theorem represented_mem {original : ProjectedHiddenDAGModel graph} {queries : List (NativeProbabilityQuery S)}
    (represented : ProjectionTemplateRepresentation original queries) :
    (⟨represented.template, fun node => factor_card_pos (represented.factors node)⟩ : PolynomialTemplate graph) ∈
      graph.polynomialTemplates queries.length := by
  apply List.mem_filterMap.mpr
  exact ⟨represented.template, represented.listed, dif_pos _⟩

/-- The finite query values at a rational source assignment. -/
def values (template : PolynomialTemplate graph) (queries : List (NativeProbabilityQuery S))
    (parameters : Fin template.seed.polynomialEncoding.card → SignedRatio)
    (index : Fin queries.length) : SignedRatio :=
  RationalPolynomial.evaluate (template.seed.expressionPolynomial (.probability (queries.get index))) parameters

theorem values_realize (template : PolynomialTemplate graph) (queries : List (NativeProbabilityQuery S))
    {parameters : Fin template.seed.polynomialEncoding.card → SignedRatio}
    (valid : template.seed.SourceAssignment parameters) (index : Fin queries.length) :
    (template.values queries parameters index).Equiv
      (((template.seed.realizeParameters valid).interventionalValue
        (queries.get index).intervention (queries.get index).event).toSignedRatio) :=
  template.seed.realizeParameters_expression valid (.probability (queries.get index))

end PolynomialTemplate

namespace ObservedGraph

variable (graph : ObservedGraph S)

/-- Exact probabilities on the finite list of native queries, including
zero evidence masses. Conditional division belongs to a later comparison. -/
def modelQueryValues {projection : FiniteLatentProjection S} (model : FiniteHiddenDAGSCM S projection)
    (queries : List (NativeProbabilityQuery S)) (index : Fin queries.length) : SignedRatio :=
  (model.interventionalValue (queries.get index).intervention (queries.get index).event).toSignedRatio

/-- The finite family is exact for every rationally invariant condition
on the listed query values. For example, the list can include both a
causal evidence event and its conjunction with the outcome. The public
observed law is always enforced on the entire assignment space. -/
theorem exists_fitted_queryValues_iff (observed : FiniteProbRecord S.Assignment)
    (queries : List (NativeProbabilityQuery S)) (condition : (Fin queries.length → SignedRatio) → Prop)
    (invariant : ∀ left right, (∀ index, (left index).Equiv (right index)) → condition left → condition right) :
    (∃ model : ProjectedHiddenDAGModel graph,
      (∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) ∧
        condition (modelQueryValues model.model queries)) ↔
    (∃ template ∈ graph.polynomialTemplates queries.length,
      ∃ parameters, template.seed.PolynomialFit (FiniteHiddenDAGSCM.observationalEquations S observed) parameters ∧
        condition (template.values queries parameters)) := by
  constructor
  · rintro ⟨original, observedFit, conditionHolds⟩
    let represented := original.projectionTemplateRepresentation queries
    let template : PolynomialTemplate graph :=
      ⟨represented.template, fun node => PolynomialTemplate.factor_card_pos (represented.factors node)⟩
    let model := represented.model
    let parameters := model.polynomialParameters
    have fit : model.SatisfiesProbabilityEquations (FiniteHiddenDAGSCM.observationalEquations S observed) :=
      (model.satisfies_observationalEquations_iff observed).mpr fun event =>
        QProb.equiv_trans (represented.observational event) (observedFit event)
    refine ⟨template, PolynomialTemplate.represented_mem represented, parameters, ⟨?_, ?_⟩, ?_⟩
    · exact model.polynomialParameters_nonnegative
    · intro index
      rw [← template.seed.polynomialEvidenceEquations_withSourceLaw model.sourceLaw]
      change (RationalPolynomial.evaluate (model.polynomialEvidenceEquations _ index) parameters).Equiv .zero
      exact model.polynomialEvidenceEquations_vanish _ fit index
    · apply invariant _ _ _ conditionHolds
      intro index
      have preserved := QProb.toSignedRatio_congr (represented.preserved (queries.get index) (List.get_mem _ _))
      have samePolynomial := template.seed.expressionPolynomial_withSourceLaw model.sourceLaw
        (.probability (queries.get index))
      change model.expressionPolynomial _ = template.seed.expressionPolynomial _ at samePolynomial
      have sound := model.expressionPolynomial_sound (.probability (queries.get index))
      rw [samePolynomial] at sound
      exact SignedRatio.equiv_symm (SignedRatio.equiv_trans sound preserved)
  · rintro ⟨template, _, parameters, fit, conditionHolds⟩
    let valid := fit.sourceAssignment template.seed
    let model := template.seed.realizeParameters valid
    have fits := (model.satisfies_observationalEquations_iff observed).mp (fit.realize template.seed)
    exact ⟨ProjectedHiddenDAGModel.onCliqueGraph model, fits,
      invariant _ _ (template.values_realize queries valid) conditionHolds⟩

end ObservedGraph
end Thesis.Causality
