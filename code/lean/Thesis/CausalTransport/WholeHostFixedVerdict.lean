import Thesis.CausalTransport.WholeHostFixedMacro
import Thesis.Probability.Distros.RationalLinearVerdict

/-!
# Coverage and the decision on the same installed class

Nonextendability of one compatible original population and the safety
status of the installations that do exist answer separate questions.
Check both against `fixedProblem`, keeping the old projection in the
coverage certificate and all admitted couplings in the verdict.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse
open CoupledSerialHost ReplacementExperimentDesign

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable (install : Installation base coarse) (coarseLaw : Distro (TaggedUnit coarse V))
variable (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)

structure SafeInstallation where
  law : Distro install.Cell
  fits : install.FixedFits coarseLaw law
  safe : Safe tolerance tests (install.replay (install.project law) coarseLaw law)

theorem SafeInstallation.nativeFits (witness : SafeInstallation install coarseLaw tolerance tests) :
    (install.nativeLedger (install.project witness.law) coarseLaw).Fits
      (install.replay (install.project witness.law) coarseLaw witness.law) :=
  install.replay_fits _ _ _ witness.fits (Distro.SameLaw.refl _)

inductive InstallationVerdict where
  | inconsistent (refutes : ∀ law : Distro install.Cell, ¬ install.FixedFits coarseLaw law)
  | safe (reference : SafeInstallation install coarseLaw tolerance tests)
      (proof : ∀ law : Distro install.Cell, install.FixedFits coarseLaw law →
        Safe tolerance tests (install.replay (install.project law) coarseLaw law))
  | violation (counterexample : UnsafeInstallation install coarseLaw tolerance tests)
      (proof : ∀ law : Distro install.Cell, install.FixedFits coarseLaw law →
        ¬ Safe tolerance tests (install.replay (install.project law) coarseLaw law))
  | unresolved (safeWitness : SafeInstallation install coarseLaw tolerance tests)
      (unsafeWitness : UnsafeInstallation install coarseLaw tolerance tests)

private theorem encodedSafety (law : Distro install.Cell) :
    Satisfies (install.safetyRows tolerance tests) (install.fixedMasses coarseLaw law) ↔
      Safe tolerance tests (install.replay (install.project law) coarseLaw law) := by
  letI := install.cells.labels.decidableEq
  let problem := install.fixedProblem coarseLaw
  exact install.safetyRows_iff _ _ _ tolerance tests _ (fun test =>
    equiv_symm (gridMasses_integer_expectation law _ _ problem.distinct
      (grid_support install.cells install.moments law) (install.changeResponse test)))

private theorem decodedSafety (point : Point (install.fixedProblem coarseLaw).cells.length)
    (fits : Satisfies (install.fixedProblem coarseLaw).rows point) :
    let law := ((install.fixedProblem coarseLaw).decode point fits).distro
    Satisfies (install.safetyRows tolerance tests) point ↔
      Safe tolerance tests (install.replay (install.project law) coarseLaw law) := by
  let problem := install.fixedProblem coarseLaw
  exact install.safetyRows_iff _ _ _ tolerance tests point (fun test =>
    equiv_symm (simplexGrid_integer_expectation _ _ point ((problem.rows_iff point).mp fits).1
      problem.nonempty (install.changeResponse test)))

private def safeWitness (point : Point (install.fixedProblem coarseLaw).cells.length)
    (fits : Satisfies (install.fixedProblem coarseLaw).rows point)
    (safe : Satisfies (install.safetyRows tolerance tests) point) :
    SafeInstallation install coarseLaw tolerance tests :=
  let record := (install.fixedProblem coarseLaw).decode point fits
  ⟨record.distro, (install.fixedMoments_iff _ _).mp record.moments,
    (decodedSafety install coarseLaw tolerance tests point fits).mp safe⟩

private def badWitness (bad : ViolatingPoint (install.fixedProblem coarseLaw).rows (install.safetyRows tolerance tests)) :
    UnsafeInstallation install coarseLaw tolerance tests :=
  let record := (install.fixedProblem coarseLaw).decode bad.point bad.compatible
  let law := record.distro
  let host := install.replay (install.project law) coarseLaw law
  let failed := PairProblem.findViolation tolerance host tests (fun safe =>
    bad.notSafe ((decodedSafety install coarseLaw tolerance tests bad.point bad.compatible).mpr safe))
  ⟨law, (install.fixedMoments_iff _ _).mp record.moments, failed.val, failed.property.1, failed.property.2⟩

def Installation.checkInstalled : InstallationVerdict install coarseLaw tolerance tests :=
  match checkVerdict (install.fixedProblem coarseLaw).rows (install.safetyRows tolerance tests) with
  | .inconsistent refutes => .inconsistent (fun law fits =>
      refutes _ (install.fixedMasses_fit coarseLaw law fits))
  | .safe point fits universal =>
    .safe (safeWitness install coarseLaw tolerance tests point fits (universal point fits)) (fun law admitted =>
      (encodedSafety install coarseLaw tolerance tests law).mp (universal _ (install.fixedMasses_fit coarseLaw law admitted)))
  | .violation bad universal => .violation (badWitness install coarseLaw tolerance tests bad) (fun law fits safe =>
      universal _ (install.fixedMasses_fit coarseLaw law fits) ((encodedSafety install coarseLaw tolerance tests law).mpr safe))
  | .unresolved point fits safe bad =>
    .unresolved (safeWitness install coarseLaw tolerance tests point fits safe) (badWitness install coarseLaw tolerance tests bad)

structure FixedAssessment where
  coverage : CoverageCheck install coarseLaw
  verdict : InstallationVerdict install coarseLaw tolerance tests

/-- Compute both results even if some original populations cannot lift.
If the original ledger is inconsistent its refutation already excludes
every installed law. The covered branch keeps its executable lift. -/
def Installation.assessFixed : FixedAssessment install coarseLaw tolerance tests :=
  match install.checkCoverage coarseLaw with
  | .inconsistent excludes => ⟨.inconsistent excludes, .inconsistent (fun law fits =>
      excludes ⟨install.project law, fits.1.1⟩)⟩
  | .uncovered failure => ⟨.uncovered failure, install.checkInstalled coarseLaw tolerance tests⟩
  | .covered old fits lift => ⟨.covered old fits lift, install.checkInstalled coarseLaw tolerance tests⟩

end Thesis.Causality.WholeHost
