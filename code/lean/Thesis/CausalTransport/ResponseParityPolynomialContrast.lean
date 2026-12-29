import Thesis.CausalTransport.ResponseParityPolynomialCompatibility
import Thesis.CausalTransport.ResponseParitySwitchedCircuit

namespace Thesis.Causality.ResponseParityMeasurement.PolynomialContrast

open Probability FiniteProbRecord

/-!
# Rational zeros and same-unit disagreement at a compatible law

Every compiled observation has the all-zero, switch-off witness.
An input polynomial has a rational zero exactly when a native fit
can also enable the switch. The two switch values give different
probabilities that the arm's responses under its two settings
disagree on the same latent unit.

This readout uses two settings on the same unit. A representation
as a single-intervention event requires an additional native
measurement construction.
-/

def commands (problem : RationalZeroProblem) :=
  SwitchedCircuit.compile (PolynomialCompatibility.commands problem)

def NativeFit (problem : RationalZeroProblem) := BoundedCircuit.NativeFit (commands problem)

def switchIndex (problem : RationalZeroProblem) :=
  SwitchedCircuit.switchIndex (PolynomialCompatibility.commands problem)

private def lower : QProb := ⟨1, 16, by decide⟩
private def upper : QProb := ⟨1, 8, by decide⟩

/-- The query compares the two potential responses of the very same
arm and unit, using the native prior. -/
def disagreement (problem : RationalZeroProblem) (fit : NativeFit problem) : QProb :=
  let arm := RegisterWiring.register (commands problem).length (switchIndex problem)
  fit.model.prior.probVal (fun unit => singletonEvent true
    (MenuNative.armResponseParity (BoundedCircuit.program (commands problem)).defaultMenu fit.model arm unit))

theorem disagreement_eq_encode (problem : RationalZeroProblem) (fit : NativeFit problem) :
    (disagreement problem fit).Equiv (RegisterRate.encode (fit.read (switchIndex problem)).val) :=
  QProb.equiv_trans
    (QProb.equiv_symm (MenuNative.nativeResponseParities_probVal
      (BoundedCircuit.program (commands problem)).defaultMenu fit.model fit.projected
      (RegisterWiring.register (commands problem).length (switchIndex problem)) (singletonEvent true)))
    (QProb.equiv_symm (fit.read_encoded (switchIndex problem)))

/-- The all-zero bounded assignment gives a fitted reference for every
polynomial, regardless of rational solvability. -/
def baseline (problem : RationalZeroProblem) : NativeFit problem :=
  let base := PolynomialCompatibility.commands problem
  let values := SwitchedCircuit.extend false (fun _ => SwitchedCircuit.zero)
  BoundedCircuit.realize (commands problem) values
    (SwitchedCircuit.extend_solution base false _ (fun impossible => by cases impossible))

theorem baseline_value (problem : RationalZeroProblem) :
    (disagreement problem (baseline problem)).Equiv lower := by
  let base := PolynomialCompatibility.commands problem
  have observed : ((baseline problem).read (switchIndex problem)).val.Equiv QProb.zero := by
    have read := BoundedCircuit.read_realize (commands problem)
      (SwitchedCircuit.extend false (fun _ => SwitchedCircuit.zero))
      (SwitchedCircuit.extend_solution base false _ (fun impossible => by cases impossible)) (switchIndex problem)
    rw [show switchIndex problem = SwitchedCircuit.switch _ from rfl, SwitchedCircuit.extend_switch] at read
    exact read
  exact QProb.equiv_trans (disagreement_eq_encode problem (baseline problem))
    (QProb.equiv_trans (RegisterRate.encode_congr observed) (by decide))

theorem disagreement_values (problem : RationalZeroProblem) (fit : NativeFit problem) :
    (disagreement problem fit).Equiv lower ∨ (disagreement problem fit).Equiv upper := by
  have casesSwitch := SwitchedCircuit.switch_cases (PolynomialCompatibility.commands problem) fit.read fit.read_correct
  rcases casesSwitch with off | on
  · exact Or.inl (QProb.equiv_trans (disagreement_eq_encode problem fit)
      (QProb.equiv_trans (RegisterRate.encode_congr off) (by decide)))
  · exact Or.inr (QProb.equiv_trans (disagreement_eq_encode problem fit)
      (QProb.equiv_trans (RegisterRate.encode_congr on) (by decide)))

/-- The upper response-contrast value is attainable precisely when
the input polynomial has a rational zero. -/
theorem upper_attained_iff (problem : RationalZeroProblem) :
    (∃ fit : NativeFit problem, (disagreement problem fit).Equiv upper) ↔ problem.Solvable := by
  constructor
  · rintro ⟨fit, value⟩
    have chart := QProb.equiv_trans (QProb.equiv_symm (disagreement_eq_encode problem fit)) value
    have on : (fit.read (switchIndex problem)).val.Equiv QProb.one :=
      RegisterRate.encode_injective (QProb.equiv_trans chart (by decide))
    apply (PolynomialCompatibility.solution_iff_rational_zero problem).mp
    exact ⟨_, SwitchedCircuit.enabled_solution (PolynomialCompatibility.commands problem) fit.read fit.read_correct on⟩
  · intro root
    obtain ⟨baseValues, sound⟩ := (PolynomialCompatibility.solution_iff_rational_zero problem).mpr root
    let values := SwitchedCircuit.extend true baseValues
    have correct : BoundedCircuit.Solution (commands problem) values :=
      SwitchedCircuit.extend_solution (PolynomialCompatibility.commands problem) true baseValues (fun _ => sound)
    let fit := BoundedCircuit.realize (commands problem) values correct
    refine ⟨fit, QProb.equiv_trans (disagreement_eq_encode problem fit) ?_⟩
    have read := BoundedCircuit.read_realize (commands problem) values correct (switchIndex problem)
    change (fit.read (switchIndex problem)).val.Equiv
      (SwitchedCircuit.extend true baseValues (SwitchedCircuit.switch _)).val at read
    rw [SwitchedCircuit.extend_switch] at read
    exact QProb.equiv_trans (RegisterRate.encode_congr read) (by decide)

/-- Every compiled instance is compatible. Its same-unit response
contrast admits disagreement between fits exactly on a rational zero. -/
theorem fits_disagree_iff_rational_zero (problem : RationalZeroProblem) :
    (∃ left right : NativeFit problem, ¬ (disagreement problem left).Equiv (disagreement problem right)) ↔
      problem.Solvable := by
  have distinct : ¬ lower.Equiv upper := by decide
  constructor
  · rintro ⟨left, right, different⟩
    rcases disagreement_values problem left with lowLeft | highLeft
    · rcases disagreement_values problem right with lowRight | highRight
      · exact False.elim (different (QProb.equiv_trans lowLeft (QProb.equiv_symm lowRight)))
      · exact (upper_attained_iff problem).mp ⟨right, highRight⟩
    · exact (upper_attained_iff problem).mp ⟨left, highLeft⟩
  · intro root
    obtain ⟨fit, high⟩ := (upper_attained_iff problem).mpr root
    refine ⟨baseline problem, fit, fun equal => distinct ?_⟩
    exact QProb.equiv_trans (QProb.equiv_symm (baseline_value problem)) (QProb.equiv_trans equal high)

end Thesis.Causality.ResponseParityMeasurement.PolynomialContrast
