import Thesis.CausalTransport.WholeHostCoverage
import Thesis.CausalTransport.ReplacementExperimentBoundaries

/-!
# Certify a fixed macro against the whole class

Coverage preserves every evidence-compatible original joint law. A
separate test of every compatible installed coupling ensures that the
existence of a safe extension cannot admit a dangerous installation.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse
open CoupledSerialHost ReplacementExperimentDesign

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable (install : Installation base coarse)

def Installation.safetyRowsOn (problem : PartialMomentProblem install.Cell)
    (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) : List (Inequality problem.cells.length) :=
  tests.flatMap (fun test => (install.safetyMoment tolerance test).rows problem.cells problem.default)

def Installation.safetyRows (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    List (Inequality install.problem.cells.length) := install.safetyRowsOn install.problem tolerance tests

theorem Installation.safety_iff_native (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (tolerance : QProb) (test : Test I O V J U W E firstWorlds nextWorlds) :
    (install.safetyMoment tolerance test).LawHolds law ↔ Within tolerance ((install.replay old coarseLaw law).change test) := by
  have eq := equiv_symm (install.replay_change old coarseLaw law test)
  exact and_congr (le_congr (equiv_refl _) eq) (le_congr eq (equiv_refl _))

theorem Installation.safetyRowsOn_iff (problem : PartialMomentProblem install.Cell)
    (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (vector : Fin problem.cells.length → SignedRatio)
    (expectations : ∀ test : Test I O V J U W E firstWorlds nextWorlds,
      Equiv (dot _ (problem.objectiveCoefficients (install.changeResponse test)) vector)
        (law.rationalExpectation (integerResponse (install.changeResponse test)))) :
    Satisfies (install.safetyRowsOn problem tolerance tests) vector ↔ Safe tolerance tests (install.replay old coarseLaw law) := by
  have rowIff (test : Test I O V J U W E firstWorlds nextWorlds) :
      Satisfies ((install.safetyMoment tolerance test).rows problem.cells problem.default) vector ↔
        Within tolerance ((install.replay old coarseLaw law).change test) :=
    ((install.safetyMoment tolerance test).rows_iff problem.cells problem.default vector).trans
      ((and_congr (le_congr (equiv_refl _) (expectations test))
        (le_congr (expectations test) (equiv_refl _))).trans
        (install.safety_iff_native old coarseLaw law tolerance test))
  constructor
  · intro satisfied test listed
    exact (rowIff test).mp (fun row mem => satisfied row (List.mem_flatMap.mpr ⟨test, listed, mem⟩))
  · intro safe row listed
    obtain ⟨test, member, generated⟩ := List.mem_flatMap.mp listed
    exact (rowIff test).mpr (safe test member) row generated

theorem Installation.safetyRows_iff (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (vector : Fin install.problem.cells.length → SignedRatio)
    (expectations : ∀ test : Test I O V J U W E firstWorlds nextWorlds,
      Equiv (dot _ (install.problem.objectiveCoefficients (install.changeResponse test)) vector)
        (law.rationalExpectation (integerResponse (install.changeResponse test)))) :
    Satisfies (install.safetyRows tolerance tests) vector ↔ Safe tolerance tests (install.replay old coarseLaw law) :=
  install.safetyRowsOn_iff install.problem old coarseLaw law tolerance tests vector expectations

/-- A feasible law and a concrete test whose native risk change exceeds
the tolerance. Its old prior is the one induced by the violating law. -/
structure UnsafeInstallation (install : Installation base coarse) (coarseLaw : Distro (TaggedUnit coarse V))
    (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  law : Distro install.Cell
  fits : install.FixedFits coarseLaw law
  test : Test I O V J U W E firstWorlds nextWorlds
  listed : test ∈ tests
  violates : ¬ Within tolerance ((install.replay (install.project law) coarseLaw law).change test)

theorem UnsafeInstallation.nativeFits {coarseLaw : Distro (TaggedUnit coarse V)}
    {tolerance : QProb} {tests : Tests I O V J U W E firstWorlds nextWorlds}
    (failure : UnsafeInstallation install coarseLaw tolerance tests) :
    (install.nativeLedger (install.project failure.law) coarseLaw).Fits
      (install.replay (install.project failure.law) coarseLaw failure.law) :=
  install.replay_fits _ _ _ failure.fits (Distro.SameLaw.refl _)

/-- The successful contract includes a nonvacuous installed class, a
checked lift at each original law, and safety for every installed law. -/
structure FixedCertificate (install : Installation base coarse) (coarseLaw : Distro (TaggedUnit coarse V))
    (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  original : Distro base.Cell
  originalFits : base.Fits original
  lift : ∀ old : Distro base.Cell, base.Fits old →
    {law : Distro install.Cell // install.FixedFits coarseLaw law ∧ (install.project law).SameLaw old}
  safe : ∀ law : Distro install.Cell, install.FixedFits coarseLaw law →
    Safe tolerance tests (install.replay (install.project law) coarseLaw law)

/-- Materialize feasibility by lifting the stored original witness.
Checking a macro need not construct an unused installed population. -/
def FixedCertificate.reference {install : Installation base coarse}
    {coarseLaw : Distro (TaggedUnit coarse V)} {tolerance : QProb}
    {tests : Tests I O V J U W E firstWorlds nextWorlds}
    (certificate : FixedCertificate install coarseLaw tolerance tests) : Distro install.Cell :=
  (certificate.lift certificate.original certificate.originalFits).val

theorem FixedCertificate.feasible {install : Installation base coarse}
    {coarseLaw : Distro (TaggedUnit coarse V)} {tolerance : QProb}
    {tests : Tests I O V J U W E firstWorlds nextWorlds}
    (certificate : FixedCertificate install coarseLaw tolerance tests) : install.FixedFits coarseLaw certificate.reference :=
  (certificate.lift certificate.original certificate.originalFits).property.1

/-- Safety can be used directly on the native replay of a lift at its
requested original law. Every replay uses the same pointwise tests. -/
theorem FixedCertificate.safe_replay {install : Installation base coarse}
    {coarseLaw : Distro (TaggedUnit coarse V)} {tolerance : QProb}
    {tests : Tests I O V J U W E firstWorlds nextWorlds}
    (certificate : FixedCertificate install coarseLaw tolerance tests)
    (old : Distro base.Cell) (law : Distro install.Cell) (fits : install.FixedFits coarseLaw law) :
    Safe tolerance tests (install.replay old coarseLaw law) := by
  intro test listed
  exact (install.safety_iff_native old coarseLaw law tolerance test).mp
    ((install.safety_iff_native (install.project law) coarseLaw law tolerance test).mpr
      (certificate.safe law fits test listed))

inductive FixedCheck (install : Installation base coarse) (coarseLaw : Distro (TaggedUnit coarse V))
    (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  | inconsistent (excluded : ¬ ∃ old : Distro base.Cell, base.Fits old)
  | uncovered (witness : ExcludedOriginal install coarseLaw)
  | violation (witness : UnsafeInstallation install coarseLaw tolerance tests)
  | certified (certificate : FixedCertificate install coarseLaw tolerance tests)

def Installation.checkFixed (coarseLaw : Distro (TaggedUnit coarse V)) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) : FixedCheck install coarseLaw tolerance tests :=
  match install.checkCoverage coarseLaw with
  | .inconsistent proof => .inconsistent proof
  | .uncovered failure => .uncovered failure
  | .covered old oldFits lift =>
    let problem := install.fixedProblem coarseLaw
    match checkContainment problem.rows (install.safetyRows tolerance tests) with
    | .included proof =>
      .certified ⟨old, oldFits, lift, fun law fits => by
        letI := install.cells.labels.decidableEq
        apply (install.safetyRows_iff (install.project law) coarseLaw law tolerance tests
          (install.fixedMasses coarseLaw law) (fun test =>
            equiv_symm (gridMasses_integer_expectation law _ _ problem.distinct
              (grid_support install.cells install.moments law) (install.changeResponse test)))).mp
        exact proof _ (install.fixedMasses_fit coarseLaw law fits)⟩
    | .excluded bad compatible row listed violates => by
      let record := problem.decode bad compatible
      let law := record.distro
      have fits := (install.fixedMoments_iff coarseLaw law).mp record.moments
      let replay := install.replay (install.project law) coarseLaw law
      have failsSafety : ¬ Safe tolerance tests replay := fun safe => by
        apply violates
        apply (install.safetyRows_iff (install.project law) coarseLaw law tolerance tests bad
          (fun test => equiv_symm (simplexGrid_integer_expectation problem.cells problem.default bad
            ((problem.rows_iff bad).mp compatible).1 problem.nonempty (install.changeResponse test)))).mpr safe
        exact listed
      let failure := PairProblem.findViolation tolerance replay tests failsSafety
      exact .violation ⟨law, fits, failure.val, failure.property.1, failure.property.2⟩

end Thesis.Causality.WholeHost
