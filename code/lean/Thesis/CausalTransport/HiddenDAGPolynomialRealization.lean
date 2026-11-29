import Thesis.CausalTransport.HiddenDAGPolynomialEvidence
import Thesis.Probability.FiniteProbabilityPolynomialRealization

namespace Thesis.Causality.FiniteHiddenDAGSCM

open Probability

/-!
# Realize polynomial witnesses on a native causal template

The polynomial encoding is exact in both directions on a supplied
structure. Its source equations and nonnegativity suffice to reconstruct
finite rational source laws. The data equations then force the specified
probabilities, including every singleton of a supplied observational law.

This realization keeps the template's readouts under each intervention.
In particular, the reconstructed model evaluates any additional causal
polynomial at the supplied parameters, even if some source cells have
zero mass.
-/

variable {S : ObservedSignature.{u}} {projection : FiniteLatentProjection S}
variable (template : FiniteHiddenDAGSCM S projection)

/-- Evaluation depends on the rational values of the parameters, even
when a realization uses a different common-denominator presentation. -/
private theorem evaluate_congr (polynomial : RationalPolynomial.Polynomial variables) {left right : Fin variables → SignedRatio}
    (same : ∀ index, (left index).Equiv (right index)) :
    (RationalPolynomial.evaluate polynomial left).Equiv (RationalPolynomial.evaluate polynomial right) := by
  apply SignedRatio.listSum_map_congr
  intro term
  apply SignedRatio.mul_congr (SignedRatio.equiv_refl _)
  apply RationalMonomial.product_congr
  intro index
  have power : ∀ n, (RationalMonomial.power (left index) n).Equiv
      (RationalMonomial.power (right index) n) := by
    intro n
    induction n with
    | zero => exact SignedRatio.equiv_refl _
    | succ n ih => exact SignedRatio.mul_congr (same index) ih
  exact power (term.powers index)

abbrev SourceAssignment (parameters : Fin template.polynomialEncoding.card → SignedRatio) :=
  FiniteProbabilityPolynomial.SourceAssignment template.noiseEnumeration template.noiseDecidableEq
    (FiniteProbabilityPolynomial.sourceCode template.polynomialEncoding) parameters

def realizeParameters {parameters : Fin template.polynomialEncoding.card → SignedRatio}
    (valid : template.SourceAssignment parameters) : FiniteHiddenDAGSCM S projection :=
  template.withSourceLaw (valid.law template.noise_complete)

theorem realizeParameters_parameters {parameters : Fin template.polynomialEncoding.card → SignedRatio}
    (valid : template.SourceAssignment parameters) (index : Fin template.polynomialEncoding.card) :
    ((template.realizeParameters valid).polynomialParameters index).Equiv (parameters index) := by
  let cell := template.polynomialEncoding.decode index
  have bound := valid.cellProbability_exact template.noise_complete cell.1 cell.2
  have same : FiniteProbabilityPolynomial.sourceCode template.polynomialEncoding cell.1 cell.2 = index := by
    exact template.polynomialEncoding.encode_decode index
  rw [same] at bound
  exact bound

/-- The reconstructed record agrees on every expression, so extra
queries can be evaluated without imposing them as fitting constraints. -/
theorem realizeParameters_expression {parameters : Fin template.polynomialEncoding.card → SignedRatio}
    (valid : template.SourceAssignment parameters) (expression : NativePolynomialExpression S) :
    (RationalPolynomial.evaluate (template.expressionPolynomial expression) parameters).Equiv
      ((template.realizeParameters valid).expressionValue expression) := by
  have expressionSame : (template.realizeParameters valid).expressionPolynomial expression =
      template.expressionPolynomial expression :=
    template.expressionPolynomial_withSourceLaw _ expression
  rw [← expressionSame]
  exact SignedRatio.equiv_trans (evaluate_congr _ (fun index =>
    SignedRatio.equiv_symm (template.realizeParameters_parameters valid index)))
    ((template.realizeParameters valid).expressionPolynomial_sound expression)

/-- The complete parameter constraints for fitting a finite data table;
the first block of equations normalizes the source factors. -/
def PolynomialFit {count : Nat} (equations : Fin count → NativeProbabilityEquation S)
    (parameters : Fin template.polynomialEncoding.card → SignedRatio) : Prop :=
  (∀ index, (parameters index).Nonnegative) ∧
  ∀ index, (RationalPolynomial.evaluate (template.polynomialEvidenceEquations equations index)
    parameters).Equiv .zero

def PolynomialFit.sourceAssignment {count : Nat} {equations : Fin count → NativeProbabilityEquation S}
    {parameters : Fin template.polynomialEncoding.card → SignedRatio}
    (fit : template.PolynomialFit equations parameters) : template.SourceAssignment parameters :=
  ⟨fit.1, fun index => by
    have row := fit.2 (index.castAdd count)
    simpa only [polynomialEvidenceEquations, Fin.val_castAdd, dif_pos index.isLt] using row⟩

theorem PolynomialFit.realize {count : Nat} {equations : Fin count → NativeProbabilityEquation S}
    {parameters : Fin template.polynomialEncoding.card → SignedRatio}
    (fit : template.PolynomialFit equations parameters) :
    (template.realizeParameters (fit.sourceAssignment template)).SatisfiesProbabilityEquations equations := by
  intro index
  let selected : Fin (projection.hiddenDAG.count + count) :=
    ⟨projection.hiddenDAG.count + index.val, Nat.add_lt_add_left index.isLt _⟩
  have isData : ¬ selected.val < projection.hiddenDAG.count :=
    Nat.not_lt.mpr (Nat.le_add_right _ _)
  have row := fit.2 selected
  change (RationalPolynomial.evaluate (template.polynomialEvidenceEquations equations selected)
    parameters).Equiv .zero at row
  unfold polynomialEvidenceEquations at row
  rw [dif_neg isData] at row
  have identified : (⟨selected.val - projection.hiddenDAG.count, by
      have h := selected.isLt
      omega⟩ : Fin count) = index := by
    apply Fin.eq_of_val_eq
    exact Nat.add_sub_cancel_left _ _
  rw [identified] at row
  have difference := SignedRatio.equiv_trans (SignedRatio.equiv_symm
    (RationalPolynomial.evaluate_sub _ _ parameters)) row
  have equality := (SignedRatio.sub_equiv_zero_iff _ _).mp difference
  have sound := template.realizeParameters_expression (fit.sourceAssignment template)
    (.probability (equations index).query)
  exact (QProb.toSignedRatio_equiv_iff _ _).mp
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm sound)
      (SignedRatio.equiv_trans equality (RationalPolynomial.evaluate_constant _ _)))

/-- Exact unrestricted rational fitting of the full observed law on
this structure, in both directions. The reverse direction starts
from any independent law on the same source alphabets. -/
theorem polynomial_observed_fit_iff (observed : FiniteProbRecord S.Assignment) :
    (∃ parameters, template.PolynomialFit (observationalEquations S observed) parameters) ↔
      ∃ law : FiniteProduct.IndependentLaw template.Noise,
        ∀ event, QProb.Equiv ((template.withSourceLaw law).observationalValue event) (observed.probVal event) := by
  constructor
  · rintro ⟨parameters, fit⟩
    let valid := fit.sourceAssignment template
    exact ⟨valid.law template.noise_complete,
      (satisfies_observationalEquations_iff _ observed).mp (fit.realize template)⟩
  · rintro ⟨law, fits⟩
    let model := template.withSourceLaw law
    have observedFit := (satisfies_observationalEquations_iff model observed).mpr fits
    refine ⟨model.polynomialParameters, model.polynomialParameters_nonnegative, ?_⟩
    intro index
    rw [← template.polynomialEvidenceEquations_withSourceLaw law]
    exact model.polynomialEvidenceEquations_vanish _ observedFit index

end Thesis.Causality.FiniteHiddenDAGSCM
