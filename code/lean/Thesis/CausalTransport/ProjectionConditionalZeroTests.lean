import Thesis.CausalTransport.ProjectionPolynomialZeroTests
import Thesis.CausalTransport.BoundedNativeConditionalInspection

namespace Thesis.Causality

open Probability

/-!
# Rational zero tests for conditional disagreement at a fixed law

Each instance fits two independent source assignments, potentially on
different structural templates of the same projection. Both models must
have positive causal evidence. A third nonvanishing constraint compares
the two conditionals by their cross product. Coefficient clearing
supplies a separate positive scale for each primitive probability, so
the comparison restores a common scale before subtraction.

A zero reconstructs two actual models of the original projection. The
reverse direction uses exact finite representation of each model,
retaining its full observed law and both requested masses.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}

namespace NativeConditionalQuery

def evidenceQuery (query : NativeConditionalQuery S) : NativeProbabilityQuery S :=
  ⟨query.intervention, query.evidence⟩

def jointQuery (query : NativeConditionalQuery S) : NativeProbabilityQuery S :=
  ⟨query.intervention, fun value => query.evidence value && query.event value⟩

def massQueries (query : NativeConditionalQuery S) : List (NativeProbabilityQuery S) :=
  [query.jointQuery, query.evidenceQuery]

end NativeConditionalQuery

private abbrev Masses := Fin 2 → SignedRatio

private def crossDiffers (left right : Masses) : Prop :=
  ¬ ((left 0).mul (right 1)).Equiv ((right 0).mul (left 1))

private theorem crossDiffers_congr {left right otherLeft otherRight : Masses}
    (leftSame : ∀ i, (left i).Equiv (otherLeft i))
    (rightSame : ∀ i, (right i).Equiv (otherRight i))
    (different : crossDiffers left right) : crossDiffers otherLeft otherRight := by
  intro equal
  exact different (SignedRatio.equiv_trans (SignedRatio.mul_congr (leftSame 0) (rightSame 1))
    (SignedRatio.equiv_trans equal (SignedRatio.mul_congr (SignedRatio.equiv_symm (rightSame 0))
      (SignedRatio.equiv_symm (leftSame 1)))))

private theorem model_support {P : FiniteLatentProjection S} (query : NativeConditionalQuery S)
    (model : FiniteHiddenDAGSCM S P) :
    (¬ (ObservedGraph.modelQueryValues model query.massQueries ⟨1, Nat.lt_succ_self 1⟩).Equiv .zero) ↔ query.Supported model :=
  (FixedLawZeroTest.positiveEvidence query.evidenceQuery).holds_model_iff model

private theorem div_cross_iff (a b c d : QProb) (bPositive : 0 < b.num) (dPositive : 0 < d.num) :
    QProb.Equiv (QProb.div a b bPositive) (QProb.div c d dPositive) ↔
      QProb.Equiv (QProb.mul a d) (QProb.mul c b) := by
  constructor
  · intro same
    change a.num * b.den * (c.den * d.num) = c.num * d.den * (a.den * b.num) at same
    change a.num * d.num * (c.den * b.den) = c.num * b.num * (a.den * d.den)
    calc
      _ = a.num * b.den * (c.den * d.num) := by ac_rfl
      _ = c.num * d.den * (a.den * b.num) := same
      _ = _ := by ac_rfl
  · exact QProb.div_equiv_of_cross bPositive dPositive

private theorem model_disagreement {L R : FiniteLatentProjection S} (query : NativeConditionalQuery S)
    (left : FiniteHiddenDAGSCM S L) (right : FiniteHiddenDAGSCM S R)
    (leftSupport : query.Supported left) (rightSupport : query.Supported right) :
    crossDiffers (ObservedGraph.modelQueryValues left query.massQueries)
      (ObservedGraph.modelQueryValues right query.massQueries) ↔
      ¬ QProb.Equiv (query.value left leftSupport) (query.value right rightSupport) := by
  let a := left.interventionalValue query.intervention query.jointQuery.event
  let b := left.interventionalValue query.intervention query.evidence
  let c := right.interventionalValue query.intervention query.jointQuery.event
  let d := right.interventionalValue query.intervention query.evidence
  have lValue : QProb.Equiv (query.value left leftSupport) (QProb.div a b leftSupport) :=
    (left.interventionalDist query.intervention).conditionOn_probVal query.evidence query.event leftSupport
  have rValue : QProb.Equiv (query.value right rightSupport) (QProb.div c d rightSupport) :=
    (right.interventionalDist query.intervention).conditionOn_probVal query.evidence query.event rightSupport
  change (¬ (a.toSignedRatio.mul d.toSignedRatio).Equiv
    (c.toSignedRatio.mul b.toSignedRatio)) ↔ _
  rw [← QProb.toSignedRatio_mul, ← QProb.toSignedRatio_mul, QProb.toSignedRatio_equiv_iff,
    ← div_cross_iff a b c d leftSupport rightSupport]
  constructor
  · intro different same
    exact different (QProb.equiv_trans (QProb.equiv_symm lValue) (QProb.equiv_trans same rValue))
  · intro different same
    exact different (QProb.equiv_trans lValue (QProb.equiv_trans same (QProb.equiv_symm rValue)))

/-- Two fitting models, with actual evidence and proof-carrying
conditional values under the requested intervention. -/
structure FittedConditionalDisagreement (graph : ObservedGraph S)
    (observed : FiniteProbRecord S.Assignment) (query : NativeConditionalQuery S) where
  left : ProjectedHiddenDAGModel graph
  right : ProjectedHiddenDAGModel graph
  leftFits : ∀ event, QProb.Equiv (left.model.observationalValue event) (observed.probVal event)
  rightFits : ∀ event, QProb.Equiv (right.model.observationalValue event) (observed.probVal event)
  leftSupport : query.Supported left.model
  rightSupport : query.Supported right.model
  different : ¬ QProb.Equiv (query.value left.model leftSupport) (query.value right.model rightSupport)

namespace PolynomialTemplate

private def naturalRatio (value : Nat) : SignedRatio := ⟨value, 1, Nat.zero_lt_one⟩

private theorem scale_product (first second extra : Nat) (left right : SignedRatio) :
    ((naturalRatio extra).mul (((naturalRatio first).mul left).mul ((naturalRatio second).mul right))).Equiv
      ((naturalRatio (first * second * extra)).mul (left.mul right)) := by
  simp only [SignedRatio.Equiv, SignedRatio.mul, naturalRatio, Int.natCast_mul, Nat.one_mul]
  ac_rfl

private theorem scale_eq_iff (scale : Nat) (positive : 0 < scale) (left right : SignedRatio) :
    ((naturalRatio scale).mul left).Equiv ((naturalRatio scale).mul right) ↔ left.Equiv right := by
  change (scale : Int) * left.num * ((1 * right.den : Nat) : Int) =
    (scale : Int) * right.num * ((1 * left.den : Nat) : Int) ↔ _
  simp only [Nat.one_mul, SignedRatio.Equiv, Int.mul_assoc]
  exact ⟨Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.natCast_pos.mpr positive)),
    congrArg (fun value => (scale : Int) * value)⟩

variable (left right : PolynomialTemplate graph)

private abbrev blockSize (template : PolynomialTemplate graph) : Nat :=
  template.seed.polynomialEncoding.card

private abbrev pairSize := blockSize left + blockSize right

private def leftWeights (values : Fin (pairSize left right) → SignedRatio) :
    Fin (blockSize left) → SignedRatio :=
  values ∘ Fin.castAdd (blockSize right)

private def rightWeights (values : Fin (pairSize left right) → SignedRatio) :
    Fin (blockSize right) → SignedRatio :=
  values ∘ Fin.natAdd (blockSize left)

/-- Form the difference of the two cross products after compensating
for the independent coefficient scales used to clear each mass. -/
private def contrast (query : NativeConditionalQuery S) : IntegerPolynomial (Fin (pairSize left right)) :=
  let a := left.clearedQuery query.jointQuery
  let b := left.clearedQuery query.evidenceQuery
  let c := right.clearedQuery query.jointQuery
  let d := right.clearedQuery query.evidenceQuery
  let leftCross := IntegerPolynomial.mul (a.expression.rename (Fin.castAdd (blockSize right)))
    (d.expression.rename (Fin.natAdd (blockSize left)))
  let rightCross := IntegerPolynomial.mul (c.expression.rename (Fin.natAdd (blockSize left)))
    (b.expression.rename (Fin.castAdd (blockSize right)))
  (IntegerPolynomial.mul (.constant (c.denominator * b.denominator : Nat)) leftCross).sub
    (.mul (.constant (a.denominator * d.denominator : Nat)) rightCross)

private theorem contrast_nonzero_iff (query : NativeConditionalQuery S)
    (values : Fin (pairSize left right) → SignedRatio) :
    (¬ ((left.contrast right query).evaluate values).Equiv .zero) ↔
      crossDiffers (left.values query.massQueries (leftWeights left right values))
        (right.values query.massQueries (rightWeights left right values)) := by
  let a := left.clearedQuery query.jointQuery
  let b := left.clearedQuery query.evidenceQuery
  let c := right.clearedQuery query.jointQuery
  let d := right.clearedQuery query.evidenceQuery
  let l := leftWeights left right values
  let r := rightWeights left right values
  let leftValues : Masses := left.values query.massQueries l
  let rightValues : Masses := right.values query.massQueries r
  let dL := a.denominator * d.denominator
  let dR := c.denominator * b.denominator
  let scale := dL * dR
  let A := (naturalRatio dR).mul ((a.expression.evaluate l).mul (d.expression.evaluate r))
  let B := (naturalRatio dL).mul ((c.expression.evaluate r).mul (b.expression.evaluate l))
  let lhs := (leftValues 0).mul (rightValues 1)
  let rhs := (rightValues 0).mul (leftValues 1)
  have AExact : A.Equiv ((naturalRatio scale).mul lhs) :=
    SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _)
      (SignedRatio.mul_congr (a.exact_value l) (d.exact_value r)))
      (scale_product a.denominator d.denominator dR (leftValues 0) (rightValues 1))
  have BExact : B.Equiv ((naturalRatio scale).mul rhs) := by
    have scaled := SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl (naturalRatio dL))
      (SignedRatio.mul_congr (c.exact_value r) (b.exact_value l)))
      (scale_product c.denominator b.denominator dL (rightValues 0) (leftValues 1))
    have swap : dR * dL = scale := Nat.mul_comm dR dL
    change B.Equiv ((naturalRatio (dR * dL)).mul rhs) at scaled
    rw [swap] at scaled
    exact scaled
  have positive : 0 < scale := Nat.mul_pos (Nat.mul_pos a.positive d.positive)
    (Nat.mul_pos c.positive b.positive)
  unfold contrast
  simp only [IntegerPolynomial.sub, IntegerPolynomial.evaluate, IntegerPolynomial.evaluate_rename]
  change (¬ (A.sub B).Equiv .zero) ↔ ¬ lhs.Equiv rhs
  rw [SignedRatio.sub_equiv_zero_iff]
  constructor
  · intro diff same
    exact diff (SignedRatio.equiv_trans AExact
      (SignedRatio.equiv_trans ((scale_eq_iff scale positive lhs rhs).mpr same) (SignedRatio.equiv_symm BExact)))
  · intro diff same
    exact diff ((scale_eq_iff scale positive lhs rhs).mp
      (SignedRatio.equiv_trans (SignedRatio.equiv_symm AExact) (SignedRatio.equiv_trans same BExact)))

/-- Retain both observational fits and both evidence witnesses, with
one additional nonzero row to establish conditional disagreement. -/
def disagreementSystem (observed : FiniteProbRecord S.Assignment) (query : NativeConditionalQuery S) :
    NonnegativePolynomialSystem (pairSize left right) :=
  let base := (left.zeroTestSystem observed (.positiveEvidence query.evidenceQuery)).pair
    (right.zeroTestSystem observed (.positiveEvidence query.evidenceQuery))
  { base with nonzeros := left.contrast right query :: base.nonzeros }

private theorem disagreementSystem_exact (observed : FiniteProbRecord S.Assignment)
    (query : NativeConditionalQuery S) (values : Fin (pairSize left right) → SignedRatio) :
    (left.disagreementSystem right observed query).Satisfies values ↔
      (left.zeroTestSystem observed (.positiveEvidence query.evidenceQuery)).Satisfies (leftWeights left right values) ∧
      (right.zeroTestSystem observed (.positiveEvidence query.evidenceQuery)).Satisfies (rightWeights left right values) ∧
      crossDiffers (left.values query.massQueries (leftWeights left right values))
        (right.values query.massQueries (rightWeights left right values)) := by
  let base := (left.zeroTestSystem observed (.positiveEvidence query.evidenceQuery)).pair
    (right.zeroTestSystem observed (.positiveEvidence query.evidenceQuery))
  constructor
  · intro fits
    have baseFit : base.Satisfies values := ⟨fits.1, fits.2.1,
      fun p listed => fits.2.2 p (List.Mem.tail _ listed)⟩
    have both := (NonnegativePolynomialSystem.pair_exact _ _ values).mp baseFit
    exact ⟨both.1, both.2,
      (left.contrast_nonzero_iff right query values).mp (fits.2.2 _ (List.Mem.head _))⟩
  · rintro ⟨l, r, different⟩
    have baseFit : base.Satisfies values := (NonnegativePolynomialSystem.pair_exact _ _ values).mpr ⟨l, r⟩
    refine ⟨baseFit.1, baseFit.2.1, ?_⟩
    intro p listed
    rcases List.mem_cons.mp listed with rfl | old
    · exact (left.contrast_nonzero_iff right query values).mpr different
    · exact baseFit.2.2 p old

/-- Decode a supplied rational zero to a pair of actual fitted models and
their supported conditional disagreement. -/
def disagreementOfZero (observed : FiniteProbRecord S.Assignment) (query : NativeConditionalQuery S)
    (valuation : Fin (left.disagreementSystem right observed query).zeroProblem.count → SignedRatio)
    (zero : ((left.disagreementSystem right observed query).zeroProblem.polynomial.evaluate valuation).Equiv .zero) :
    FittedConditionalDisagreement graph observed query := by
  let system := left.disagreementSystem right observed query
  let values := system.readInputs valuation
  have fits := (left.disagreementSystem_exact right observed query values).mp (system.solution_of_zero valuation zero)
  have lFit := (left.zeroTestSystem_exact observed (.positiveEvidence query.evidenceQuery) _).mp fits.1
  have rFit := (right.zeroTestSystem_exact observed (.positiveEvidence query.evidenceQuery) _).mp fits.2.1
  let lValid := lFit.1.sourceAssignment left.seed
  let rValid := rFit.1.sourceAssignment right.seed
  let lModel := left.seed.realizeParameters lValid
  let rModel := right.seed.realizeParameters rValid
  have lFits := (lModel.satisfies_observationalEquations_iff observed).mp (lFit.1.realize left.seed)
  have rFits := (rModel.satisfies_observationalEquations_iff observed).mp (rFit.1.realize right.seed)
  have lSame := left.values_realize query.massQueries lValid
  have rSame := right.values_realize query.massQueries rValid
  have lSupport := (model_support query lModel).mp (fun zero =>
    lFit.2 (SignedRatio.equiv_trans (lSame ⟨1, Nat.lt_succ_self 1⟩) zero))
  have rSupport := (model_support query rModel).mp (fun zero =>
    rFit.2 (SignedRatio.equiv_trans (rSame ⟨1, Nat.lt_succ_self 1⟩) zero))
  have different := crossDiffers_congr lSame rSame fits.2.2
  exact ⟨.onCliqueGraph lModel, .onCliqueGraph rModel, lFits, rFits, lSupport, rSupport,
    (model_disagreement query lModel rModel lSupport rSupport).mp different⟩

end PolynomialTemplate

namespace ObservedGraph

variable (graph : ObservedGraph S)

/-- Each ordered template pair contributes one rational zero problem.
Their shape and support constraints are independent across the pair. -/
def conditionalDisagreementProblems (observed : FiniteProbRecord S.Assignment) (query : NativeConditionalQuery S) :
    List RationalZeroProblem :=
  let templates := graph.polynomialTemplates query.massQueries.length
  templates.flatMap fun left => templates.map fun right => (left.disagreementSystem right observed query).zeroProblem

private theorem fit_matching_masses (observed : FiniteProbRecord S.Assignment)
    (query : NativeConditionalQuery S) (original : ProjectedHiddenDAGModel graph)
    (observedFit : ∀ event, QProb.Equiv (original.model.observationalValue event) (observed.probVal event))
    (support : query.Supported original.model) :
    ∃ template ∈ graph.polynomialTemplates query.massQueries.length,
      ∃ values, (template.zeroTestSystem observed (.positiveEvidence query.evidenceQuery)).Satisfies values ∧
        ∀ i, (template.values query.massQueries values i).Equiv (modelQueryValues original.model query.massQueries i) := by
  let preserved : Masses → Prop := fun candidate =>
    ∀ i, (candidate i).Equiv (modelQueryValues original.model query.massQueries i)
  have inv : ∀ (first second : Masses), (∀ i, (first i).Equiv (second i)) → preserved first → preserved second :=
    fun _ _ same preservedFirst i => SignedRatio.equiv_trans (SignedRatio.equiv_symm (same i)) (preservedFirst i)
  obtain ⟨template, listed, values, fit, same⟩ :=
    (graph.exists_fitted_queryValues_iff observed query.massQueries preserved inv).mp
      ⟨original, observedFit, fun _ => SignedRatio.equiv_refl _⟩
  have positive := (model_support query original.model).mpr support
  refine ⟨template, listed, values, (template.zeroTestSystem_exact observed (.positiveEvidence query.evidenceQuery) values).mpr
    ⟨fit, ?_⟩, same⟩
  exact fun zero => positive (SignedRatio.equiv_trans (SignedRatio.equiv_symm (same ⟨1, Nat.lt_succ_self 1⟩)) zero)

/-- The finite zero problems exactly characterize disagreement among
original models fitting the same full observed law. -/
theorem conditionalDisagreementProblems_exact (observed : FiniteProbRecord S.Assignment)
    (query : NativeConditionalQuery S) :
    (∃ problem ∈ graph.conditionalDisagreementProblems observed query, problem.Solvable) ↔
      Nonempty (FittedConditionalDisagreement graph observed query) := by
  constructor
  · rintro ⟨problem, listed, soluble⟩
    obtain ⟨left, _, matched⟩ := List.mem_flatMap.mp listed
    obtain ⟨right, _, rfl⟩ := List.mem_map.mp matched
    obtain ⟨valuation, zero⟩ := soluble
    exact ⟨left.disagreementOfZero right observed query valuation zero⟩
  · rintro ⟨witness⟩
    obtain ⟨left, leftListed, leftValues, leftFit, leftSame⟩ :=
      graph.fit_matching_masses observed query witness.left witness.leftFits witness.leftSupport
    obtain ⟨right, rightListed, rightValues, rightFit, rightSame⟩ :=
      graph.fit_matching_masses observed query witness.right witness.rightFits witness.rightSupport
    let system := left.disagreementSystem right observed query
    let values : Fin (PolynomialTemplate.pairSize left right) → SignedRatio := Fin.addCases leftValues rightValues
    have leftRead : PolynomialTemplate.leftWeights left right values = leftValues := by
      funext index
      simp only [PolynomialTemplate.leftWeights, Function.comp_def, values, Fin.addCases_left]
    have rightRead : PolynomialTemplate.rightWeights left right values = rightValues := by
      funext index
      simp only [PolynomialTemplate.rightWeights, Function.comp_def, values, Fin.addCases_right]
    have different := (model_disagreement query witness.left.model witness.right.model
      witness.leftSupport witness.rightSupport).mpr witness.different
    have fit : system.Satisfies values := by
      apply (left.disagreementSystem_exact right observed query values).mpr
      rw [leftRead, rightRead]
      exact ⟨leftFit, rightFit, crossDiffers_congr (fun i => SignedRatio.equiv_symm (leftSame i))
        (fun i => SignedRatio.equiv_symm (rightSame i)) different⟩
    exact ⟨system.zeroProblem, List.mem_flatMap.mpr ⟨left, leftListed, List.mem_map_of_mem rightListed⟩,
      system.zeroProblem_exact.mpr ⟨values, fit⟩⟩

/-- A refutation of all compiled zero problems proves agreement among
supported compatible models. A separate positive-evidence witness is
needed to report an attained common value. -/
theorem noConditionalDisagreement_iff (observed : FiniteProbRecord S.Assignment)
    (query : NativeConditionalQuery S) :
    (¬ ∃ problem ∈ graph.conditionalDisagreementProblems observed query, problem.Solvable) ↔
    ∀ left right : ProjectedHiddenDAGModel graph,
      (∀ event, QProb.Equiv (left.model.observationalValue event) (observed.probVal event)) →
      (∀ event, QProb.Equiv (right.model.observationalValue event) (observed.probVal event)) →
      ∀ (lSupport : query.Supported left.model) (rSupport : query.Supported right.model),
        QProb.Equiv (query.value left.model lSupport) (query.value right.model rSupport) := by
  have exactTest := graph.conditionalDisagreementProblems_exact observed query
  constructor
  · intro noRoot left right lFit rFit lSupport rSupport
    by_cases same : QProb.Equiv (query.value left.model lSupport) (query.value right.model rSupport)
    · exact same
    · exact False.elim (noRoot (exactTest.mpr ⟨⟨left, right, lFit, rFit, lSupport, rSupport, same⟩⟩))
  · intro agree root
    obtain ⟨witness⟩ := exactTest.mp root
    exact witness.different (agree witness.left witness.right witness.leftFits witness.rightFits
      witness.leftSupport witness.rightSupport)

end ObservedGraph
end Thesis.Causality
