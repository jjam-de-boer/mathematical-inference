import Thesis.CausalTransport.ProjectionPolynomialFeasibility
import Thesis.Probability.NonnegativePolynomialSystem
import Thesis.Probability.RationalPolynomialClearing

namespace Thesis.Causality

open Probability

/-!
# Rational zero tests for compatibility and evidence support

For a fixed observed projection and full observed law, compile one
integer-polynomial zero problem per admissible finite template. The
three tests ask for a fitting model, one with null causal evidence,
or one with positive causal evidence. The latter two test the actual
mass under the supplied intervention at an arbitrary rational source
assignment.

Solvability preserves witnesses, including when the observed law
contains zeros and the sources have unbounded rational denominators.
This file compiles instances of rational zero testing. It does not
assume an oracle or decide arbitrary rational polynomial solvability.
-/

variable {S : ObservedSignature.{0}}

inductive FixedLawZeroTest (S : ObservedSignature.{0}) where
  | compatible
  | nullEvidence (query : NativeProbabilityQuery S)
  | positiveEvidence (query : NativeProbabilityQuery S)

namespace FixedLawZeroTest

def queries : FixedLawZeroTest S → List (NativeProbabilityQuery S)
  | .compatible => []
  | .nullEvidence query => [query]
  | .positiveEvidence query => [query]

def holds : (test : FixedLawZeroTest S) → (Fin test.queries.length → SignedRatio) → Prop
  | .compatible, _ => True
  | .nullEvidence _, values => (values ⟨0, Nat.zero_lt_one⟩).Equiv .zero
  | .positiveEvidence _, values => ¬ (values ⟨0, Nat.zero_lt_one⟩).Equiv .zero

theorem holds_congr (test : FixedLawZeroTest S)
    (left right : Fin test.queries.length → SignedRatio)
    (same : ∀ i, (left i).Equiv (right i)) (valid : test.holds left) : test.holds right := by
  cases test with
  | compatible => trivial
  | nullEvidence _ => exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (same ⟨0, Nat.zero_lt_one⟩)) valid
  | positiveEvidence _ => exact fun zero => valid (SignedRatio.equiv_trans (same ⟨0, Nat.zero_lt_one⟩) zero)

/-- State the requested evidence status directly on an actual causal law. -/
def modelHolds {P : FiniteLatentProjection S} (model : FiniteHiddenDAGSCM S P) :
    FixedLawZeroTest S → Prop
  | .compatible => True
  | .nullEvidence query => (model.interventionalValue query.intervention query.event).num = 0
  | .positiveEvidence query => (model.interventionalDist query.intervention).EventPositive query.event

theorem holds_model_iff {P : FiniteLatentProjection S} (model : FiniteHiddenDAGSCM S P)
    (test : FixedLawZeroTest S) :
    test.holds (ObservedGraph.modelQueryValues model test.queries) ↔ test.modelHolds model := by
  cases test with
  | compatible => exact Iff.rfl
  | nullEvidence query =>
      change ((model.interventionalValue query.intervention query.event).toSignedRatio).Equiv .zero ↔ _
      rw [SignedRatio.equiv_zero_iff]
      exact ⟨Int.ofNat_inj.mp, Int.ofNat_inj.mpr⟩
  | positiveEvidence query =>
      let mass := (model.interventionalValue query.intervention query.event).num
      change (¬ ((model.interventionalValue query.intervention query.event).toSignedRatio).Equiv .zero) ↔
        0 < mass
      rw [SignedRatio.equiv_zero_iff]
      exact ⟨fun nonzero => Nat.pos_of_ne_zero (fun zero => nonzero (Int.ofNat_inj.mpr zero)),
        fun positive zero => (Nat.ne_of_gt positive) (Int.ofNat_inj.mp zero)⟩

end FixedLawZeroTest

namespace PolynomialTemplate

variable {graph : ObservedGraph S}
variable (template : PolynomialTemplate graph)

/-- Clear the equations for source normalization and every observed
assignment. All original variables are source probabilities. -/
def observedSystem (observed : FiniteProbRecord S.Assignment) :
    NonnegativePolynomialSystem template.seed.polynomialEncoding.card :=
  ⟨List.ofFn (fun index => (RationalPolynomial.clear
    (template.seed.polynomialEvidenceEquations (FiniteHiddenDAGSCM.observationalEquations S observed) index)).expression), []⟩

theorem observedSystem_exact (observed : FiniteProbRecord S.Assignment)
    (parameters : Fin template.seed.polynomialEncoding.card → SignedRatio) :
    (template.observedSystem observed).Satisfies parameters ↔
      template.seed.PolynomialFit (FiniteHiddenDAGSCM.observationalEquations S observed) parameters := by
  constructor
  · intro fit
    refine ⟨fit.1, fun index => ?_⟩
    let row := RationalPolynomial.clear
      (template.seed.polynomialEvidenceEquations (FiniteHiddenDAGSCM.observationalEquations S observed) index)
    exact (row.zero_iff parameters).mp (fit.2.1 row.expression (List.mem_ofFn.mpr ⟨index, rfl⟩))
  · intro fit
    refine ⟨fit.1, ?_, fun _ listed => nomatch listed⟩
    intro equation listed
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp listed
    exact ((RationalPolynomial.clear _).zero_iff parameters).mpr (fit.2 index)

def clearedQuery (query : NativeProbabilityQuery S) :=
  RationalPolynomial.clear (template.seed.expressionPolynomial (.probability query))

def zeroTestSystem (observed : FiniteProbRecord S.Assignment) :
    FixedLawZeroTest S → NonnegativePolynomialSystem template.seed.polynomialEncoding.card
  | .compatible => template.observedSystem observed
  | .nullEvidence query =>
      let fit := template.observedSystem observed
      { fit with equations := (template.clearedQuery query).expression :: fit.equations }
  | .positiveEvidence query =>
      { template.observedSystem observed with nonzeros := [(template.clearedQuery query).expression] }

theorem zeroTestSystem_exact (observed : FiniteProbRecord S.Assignment) (test : FixedLawZeroTest S)
    (parameters : Fin template.seed.polynomialEncoding.card → SignedRatio) :
    (template.zeroTestSystem observed test).Satisfies parameters ↔
      template.seed.PolynomialFit (FiniteHiddenDAGSCM.observationalEquations S observed) parameters ∧
        test.holds (template.values test.queries parameters) := by
  cases test with
  | compatible =>
      exact (template.observedSystem_exact observed parameters).trans
        ⟨fun fit => ⟨fit, True.intro⟩, fun fit => fit.1⟩
  | nullEvidence query =>
      let row := template.clearedQuery query
      constructor
      · intro fit
        have data : (template.observedSystem observed).Satisfies parameters :=
          ⟨fit.1, fun eq listed => fit.2.1 eq (List.Mem.tail _ listed), fun _ listed => nomatch listed⟩
        exact ⟨(template.observedSystem_exact observed parameters).mp data,
          (row.zero_iff parameters).mp (fit.2.1 row.expression (List.Mem.head _))⟩
      · rintro ⟨fit, null⟩
        have data := (template.observedSystem_exact observed parameters).mpr fit
        refine ⟨data.1, ?_, data.2.2⟩
        intro eq listed
        rcases List.mem_cons.mp listed with rfl | old
        · exact (row.zero_iff parameters).mpr null
        · exact data.2.1 eq old
  | positiveEvidence query =>
      let row := template.clearedQuery query
      constructor
      · intro fit
        have data : (template.observedSystem observed).Satisfies parameters :=
          ⟨fit.1, fit.2.1, fun _ listed => nomatch listed⟩
        exact ⟨(template.observedSystem_exact observed parameters).mp data,
          fun zero => fit.2.2 row.expression (List.Mem.head _) ((row.zero_iff parameters).mpr zero)⟩
      · rintro ⟨fit, positive⟩
        have data := (template.observedSystem_exact observed parameters).mpr fit
        refine ⟨data.1, data.2.1, ?_⟩
        intro polynomial listed zero
        have equal : polynomial = row.expression := List.mem_singleton.mp listed
        rw [equal] at zero
        exact positive ((row.zero_iff parameters).mp zero)

/-- Decode a root of this template's compiled polynomial to a fitting
model. The returned evidence status refers to its reconstructed law. -/
def modelOfZero (observed : FiniteProbRecord S.Assignment) (test : FixedLawZeroTest S)
    (valuation : Fin (template.zeroTestSystem observed test).zeroProblem.count → SignedRatio)
    (zero : ((template.zeroTestSystem observed test).zeroProblem.polynomial.evaluate valuation).Equiv .zero) :
    { model : ProjectedHiddenDAGModel graph //
      (∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) ∧
        test.modelHolds model.model } := by
  let system := template.zeroTestSystem observed test
  let parameters := system.readInputs valuation
  have fit := (template.zeroTestSystem_exact observed test parameters).mp (system.solution_of_zero valuation zero)
  let valid := fit.1.sourceAssignment template.seed
  let model := template.seed.realizeParameters valid
  have fits := (model.satisfies_observationalEquations_iff observed).mp (fit.1.realize template.seed)
  have holds := test.holds_congr _ _ (template.values_realize test.queries valid) fit.2
  exact ⟨ProjectedHiddenDAGModel.onCliqueGraph model, fits, (test.holds_model_iff model).mp holds⟩

end PolynomialTemplate

namespace ObservedGraph

variable (graph : ObservedGraph S)

def fixedLawZeroProblems (observed : FiniteProbRecord S.Assignment) (test : FixedLawZeroTest S) :
    List RationalZeroProblem :=
  (graph.polynomialTemplates test.queries.length).map fun template =>
    (template.zeroTestSystem observed test).zeroProblem

/-- An original fitting model with the requested evidence status exists
exactly when one of the compiled integer polynomials has a rational zero. -/
theorem fixedLawZeroProblems_exact (observed : FiniteProbRecord S.Assignment) (test : FixedLawZeroTest S) :
    (∃ problem ∈ graph.fixedLawZeroProblems observed test, problem.Solvable) ↔
    ∃ model : ProjectedHiddenDAGModel graph,
      (∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) ∧
        test.modelHolds model.model := by
  have semantic :
      (∃ model : ProjectedHiddenDAGModel graph,
        (∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) ∧
          test.modelHolds model.model) ↔
      (∃ model : ProjectedHiddenDAGModel graph,
        (∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) ∧
          test.holds (modelQueryValues model.model test.queries)) := by
    constructor
    · rintro ⟨model, fit, holds⟩
      exact ⟨model, fit, (test.holds_model_iff model.model).mpr holds⟩
    · rintro ⟨model, fit, holds⟩
      exact ⟨model, fit, (test.holds_model_iff model.model).mp holds⟩
  rw [semantic, graph.exists_fitted_queryValues_iff observed test.queries test.holds test.holds_congr]
  constructor
  · rintro ⟨problem, listed, soluble⟩
    obtain ⟨template, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨parameters, fit⟩ := ((template.zeroTestSystem observed test).zeroProblem_exact).mp soluble
    exact ⟨template, member, parameters, (template.zeroTestSystem_exact observed test parameters).mp fit⟩
  · rintro ⟨template, member, parameters, fit⟩
    refine ⟨(template.zeroTestSystem observed test).zeroProblem, List.mem_map_of_mem member, ?_⟩
    exact ((template.zeroTestSystem observed test).zeroProblem_exact).mpr
      ⟨parameters, (template.zeroTestSystem_exact observed test parameters).mpr fit⟩

end ObservedGraph
end Thesis.Causality
