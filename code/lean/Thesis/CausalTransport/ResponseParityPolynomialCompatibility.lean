import Thesis.CausalTransport.ResponseParityBoundedCircuit
import Thesis.Causality.RationalEquationClearing

namespace Thesis.Causality.ResponseParityMeasurement.PolynomialCompatibility

open Probability QualitativeTies

/-!
# Reduce rational polynomial zero testing to native observational fitting

The existing elementary compiler names rational intermediates, then
the Pell constraint supplies a common nonzero denominator without
any fixed denominator bound. The bounded monomial compiler translates
the resulting comparisons into rational unit-interval constraints.
This module places those constraints in the native graph and observed
law of the shared register circuit.

The observational fit quantifies over every finite hidden DAG of the
compiled projection. In the converse direction a rational zero
constructs such a fit. The theorem is a reduction of solvability.
-/

def monomials (problem : RationalZeroProblem) : MonomialSystem :=
  RationalEquationClearing.compile (ElementaryRationalEquations.compile problem)

def commands (problem : RationalZeroProblem) :=
  BoundedMonomialEquations.compile (monomials problem)

/-- The graph and reference law are determined by the polynomial, and
allow arbitrary finite rational model parameters. -/
def NativeFit (problem : RationalZeroProblem) := BoundedCircuit.NativeFit (commands problem)

/-- The arithmetic compiler preserves and reflects rational
solvability before the register instructions are placed on a graph. -/
theorem solution_iff_rational_zero (problem : RationalZeroProblem) :
    (∃ values, BoundedCircuit.Solution (commands problem) values) ↔ problem.Solvable :=
  (BoundedMonomialEquations.compile_correct (monomials problem)).trans
    ((RationalEquationClearing.compile_correct (ElementaryRationalEquations.compile problem)).trans
      (ElementaryRationalEquations.compile_correct problem))

/-- One exact observed law has a rational native fit precisely when
the input integer polynomial has a rational zero. -/
theorem native_fit_iff_rational_zero (problem : RationalZeroProblem) :
    Nonempty (NativeFit problem) ↔ problem.Solvable :=
  (BoundedCircuit.native_fit_iff (commands problem)).trans (solution_iff_rational_zero problem)

end Thesis.Causality.ResponseParityMeasurement.PolynomialCompatibility
