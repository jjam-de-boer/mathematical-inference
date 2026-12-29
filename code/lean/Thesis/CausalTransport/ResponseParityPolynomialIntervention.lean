import Thesis.CausalTransport.ProjectedHiddenDAGModels
import Thesis.CausalTransport.ResponseParityPolynomialContrast
import Thesis.CausalTransport.ResponseParityMenuCopiedWitness

namespace Thesis.Causality.ResponseParityMeasurement.PolynomialIntervention

open Probability QualitativeTies

/-!
# Rational zeros and single-intervention disagreement at a compatible law

The switched native circuit always has a fitted model. The observed
terminal copy reads the switch response table at a separate input.
Both inputs agree in the reference observation. One hard intervention
splits them, and the event compares the two observed outputs in that
intervention.

Restriction and lifting transfer fits in both directions. The copy
does not impose a parametric restriction on candidate hidden DAGs:
the converse covers every finite rational hidden DAG with the
declared observed projection.
-/

private abbrev commands := PolynomialContrast.commands

private def panelSize {n : Nat} (program : List (BoundedConstraint n)) : Nat :=
  RegisterWiring.count n program.length

private def defaultMenu (problem : RationalZeroProblem) :=
  (BoundedCircuit.program (commands problem)).defaultMenu

private def main (problem : RationalZeroProblem) : Fin (panelSize (commands problem)) :=
  RegisterWiring.register (commands problem).length (PolynomialContrast.switchIndex problem)

private def spareArm {n : Nat} (program : List (BoundedConstraint n)) : Fin (panelSize program) :=
  RegisterWiring.spare n program.length

private def proxy (problem : RationalZeroProblem) : Fin (panelSize (commands problem)) :=
  spareArm (commands problem)

private theorem separateArm {n : Nat} (program : List (BoundedConstraint n)) (i : Fin n) :
    RegisterWiring.register program.length i ≠ spareArm program := by
  intro same
  have values := congrArg Fin.val same
  change 3 * i.val + 0 = 3 * n + 35 * program.length at values
  have bound := i.isLt
  omega

private theorem different (problem : RationalZeroProblem) : main problem ≠ proxy problem :=
  separateArm (commands problem) (PolynomialContrast.switchIndex problem)

/-- The compiled graph adds one binary output to the arithmetic
observation. Its input is a distinct, already observed setting arm. -/
def signature (problem : RationalZeroProblem) : ObservedSignature :=
  (MenuNative.CopiedReadout.spec (defaultMenu problem) (proxy problem)).extendSignature

def graph (problem : RationalZeroProblem) : ObservedGraph (signature problem) :=
  MenuNative.CopiedReadout.graph (defaultMenu problem) (main problem) (proxy problem)

def reference (problem : RationalZeroProblem) : FiniteProbRecord (signature problem).Assignment :=
  MenuNative.CopiedReadout.reference (defaultMenu problem) (BoundedCircuit.program (commands problem)).law
    (main problem) (proxy problem)

private def readout (problem : RationalZeroProblem) : CopiedInputs (signature problem) :=
  MenuNative.CopiedReadout.pair (defaultMenu problem) (main problem) (proxy problem) (different problem)

def intervention (problem : RationalZeroProblem) : HardIntervention (signature problem) :=
  (readout problem).setting false true

def event (problem : RationalZeroProblem) : Event (signature problem).Assignment :=
  (readout problem).readParity true

/-- All finite rational models of the declared projection whose
observational law agrees with the compiled reference on every event. -/
def NativeFit (problem : RationalZeroProblem) :=
  { native : ProjectedHiddenDAGModel (graph problem) //
    ∀ e, (native.model.observationalValue e).Equiv ((reference problem).probVal e) }

variable {problem : RationalZeroProblem}

def risk (fit : NativeFit problem) : QProb :=
  fit.val.model.interventionalValue (intervention problem) (event problem)

private theorem settings (problem : RationalZeroProblem) :
    (BoundedCircuit.program (commands problem)).law.settings = MenuLaw.endpointSettings (panelSize (commands problem)) :=
  rfl

/-- Drop the extra output from any fitting native DAG. The old
observational law and graph are exactly the switched circuit's. -/
def restrict (fit : NativeFit problem) : PolynomialContrast.NativeFit problem :=
  let default := defaultMenu problem
  let root := MenuNative.CopiedReadout.restricted default (proxy problem) fit.val.model
  ⟨root.latent.rootProjection, LatentRootNative.model root,
    fun i j => (MenuNative.CopiedReadout.restricted_projected default (proxy problem) fit.val.model i j).trans
      ((fit.val.projected i.castSucc j.castSucc).trans (MenuNative.CopiedReadout.graph_old default (main problem) (proxy problem) i j)),
    MenuNative.CopiedReadout.restricted_fits default _ (main problem) (proxy problem) fit.val.model fit.property⟩

theorem risk_restrict (fit : NativeFit problem) :
    (risk fit).Equiv (PolynomialContrast.disagreement problem (restrict fit)) :=
  MenuNative.CopiedReadout.fitted_split_risk (defaultMenu problem) _ (main problem) (proxy problem)
    (different problem) (settings problem) fit.val.model fit.property (graph problem) fit.val.projected
    (MenuNative.CopiedReadout.graph_left_separate _ _ _) (MenuNative.CopiedReadout.graph_right_separate _ _ _)

/-- Every fitting switched-circuit model gives a copied native fit on
the fixed projected graph, preserving its contrast as an ordinary
single-intervention event probability. -/
def lift (fit : PolynomialContrast.NativeFit problem) : NativeFit problem :=
  let default := defaultMenu problem
  let extended := MenuNative.CopiedReadout.lift default (main problem) (proxy problem) fit.model
  ⟨⟨_,
    MenuNative.CopiedReadout.lift_projected default (main problem) (proxy problem) fit.model fit.projected, extended⟩,
    MenuNative.CopiedReadout.lift_fits default _ (main problem) (proxy problem) (settings problem)
      fit.model fit.observed⟩

theorem lift_risk (fit : PolynomialContrast.NativeFit problem) :
    (risk (lift fit)).Equiv (PolynomialContrast.disagreement problem fit) :=
  MenuNative.CopiedReadout.lift_risk (defaultMenu problem) (main problem) (proxy problem) (different problem) fit.model

def lower : QProb := ⟨1, 16, by decide⟩
def upper : QProb := ⟨1, 8, by decide⟩

/-- This actual fitted model supplies an attainable risk of 1/16 for
every input, including a polynomial with no rational zero. -/
def baseline (problem : RationalZeroProblem) : NativeFit problem :=
  lift (PolynomialContrast.baseline problem)

theorem baseline_value (problem : RationalZeroProblem) : (risk (baseline problem)).Equiv lower :=
  QProb.equiv_trans (lift_risk (PolynomialContrast.baseline problem)) (PolynomialContrast.baseline_value problem)

/-- Over all fits to the one compatible law, the only possible risks
are 1/16 and 1/8, and the latter is attained exactly at a soluble
rational zero problem. -/
theorem attainable_risks (problem : RationalZeroProblem) (value : QProb) :
    (∃ fit : NativeFit problem, (risk fit).Equiv value) ↔
      value.Equiv lower ∨ (value.Equiv upper ∧ problem.Solvable) := by
  constructor
  · rintro ⟨fit, same⟩
    have read := risk_restrict fit
    rcases PolynomialContrast.disagreement_values problem (restrict fit) with low | high
    · exact Or.inl (QProb.equiv_trans (QProb.equiv_symm same) (QProb.equiv_trans read low))
    · exact Or.inr ⟨QProb.equiv_trans (QProb.equiv_symm same) (QProb.equiv_trans read high),
        (PolynomialContrast.upper_attained_iff problem).mp ⟨restrict fit, high⟩⟩
  · rintro (low | ⟨high, root⟩)
    · exact ⟨baseline problem, QProb.equiv_trans (baseline_value problem) (QProb.equiv_symm low)⟩
    · obtain ⟨fit, attained⟩ := (PolynomialContrast.upper_attained_iff problem).mpr root
      exact ⟨lift fit, QProb.equiv_trans (lift_risk fit) (QProb.equiv_trans attained (QProb.equiv_symm high))⟩

/-- This is disagreement of one ordinary hard-intervention event at
a fixed, always compatible observed law. -/
theorem fits_disagree_iff_rational_zero (problem : RationalZeroProblem) :
    (∃ first second : NativeFit problem, ¬ (risk first).Equiv (risk second)) ↔ problem.Solvable := by
  constructor
  · rintro ⟨first, second, disagree⟩
    apply (PolynomialContrast.fits_disagree_iff_rational_zero problem).mp
    exact ⟨restrict first, restrict second, fun same =>
      disagree (QProb.equiv_trans (risk_restrict first) (QProb.equiv_trans same (QProb.equiv_symm (risk_restrict second))))⟩
  · intro root
    obtain ⟨first, second, disagree⟩ := (PolynomialContrast.fits_disagree_iff_rational_zero problem).mpr root
    exact ⟨lift first, lift second, fun same =>
      disagree (QProb.equiv_trans (QProb.equiv_symm (lift_risk first)) (QProb.equiv_trans same (lift_risk second)))⟩

/-- A fixed-law point-identification checker on compatible inputs
would decide rational zero testing by checking this event. -/
theorem point_identified_iff_no_rational_zero (problem : RationalZeroProblem) :
    (∀ first second : NativeFit problem, (risk first).Equiv (risk second)) ↔ ¬ problem.Solvable := by
  constructor
  · intro identified root
    obtain ⟨first, second, disagree⟩ := (fits_disagree_iff_rational_zero problem).mpr root
    exact disagree (identified first second)
  · intro noRoot first second
    by_cases same : (risk first).Equiv (risk second)
    · exact same
    · exact False.elim (noRoot ((fits_disagree_iff_rational_zero problem).mp ⟨first, second, same⟩))

/-- At the compiled observed law, the constant formula `1/16`
agrees with the intervention risk in every native fit exactly when
there is no rational zero. This quantifies over fits to this law. -/
theorem constant_lower_correct_iff_no_rational_zero (problem : RationalZeroProblem) :
    (∀ fit : NativeFit problem, (risk fit).Equiv lower) ↔ ¬ problem.Solvable := by
  rw [← point_identified_iff_no_rational_zero problem]
  exact ⟨fun correct first second =>
    QProb.equiv_trans (correct first) (QProb.equiv_symm (correct second)),
    fun identified fit => QProb.equiv_trans (identified fit (baseline problem)) (baseline_value problem)⟩

end Thesis.Causality.ResponseParityMeasurement.PolynomialIntervention
