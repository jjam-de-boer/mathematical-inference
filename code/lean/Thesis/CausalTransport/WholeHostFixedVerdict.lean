import Thesis.CausalTransport.WholeHostFixedMacro
import Thesis.Probability.Distros.RationalLinearVerdict
import Thesis.Probability.Distros.PartialMomentZeroSupport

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

private def verdictProblem : PartialMomentProblem install.Cell := (install.fixedProblem coarseLaw).reduced

private theorem supported (law : Distro install.Cell) (fits : install.FixedFits coarseLaw law) :
    law.AlmostSurely (fun cell => cell ∈ (verdictProblem install coarseLaw).cells) :=
  (install.fixedProblem coarseLaw).reduced_support law (grid_support install.cells install.moments law)
    ((install.fixedMoments_iff coarseLaw law).mpr fits)

private def verdictMasses (law : Distro install.Cell) : Point (verdictProblem install coarseLaw).cells.length :=
  letI := install.cells.labels.decidableEq
  gridMasses law (verdictProblem install coarseLaw).cells (verdictProblem install coarseLaw).default

private theorem verdictMasses_fit (law : Distro install.Cell) (fits : install.FixedFits coarseLaw law) :
    Satisfies (verdictProblem install coarseLaw).rows (verdictMasses install coarseLaw law) := by
  letI := install.cells.labels.decidableEq
  let problem := verdictProblem install coarseLaw
  have moments := (install.fixedMoments_iff coarseLaw law).mpr fits
  exact (problem.rows_iff _).mpr (problem.vectorOfLaw law (supported install coarseLaw law fits)
    (fun row mem => moments row ((install.fixedProblem coarseLaw).reduced_intervals ▸ mem)))

private theorem decodedFits (point : Point (verdictProblem install coarseLaw).cells.length)
    (fits : Satisfies (verdictProblem install coarseLaw).rows point) :
    install.FixedFits coarseLaw ((verdictProblem install coarseLaw).decode point fits).distro := by
  let record := (verdictProblem install coarseLaw).decode point fits
  apply (install.fixedMoments_iff coarseLaw record.distro).mp
  intro row mem
  exact record.moments row ((install.fixedProblem coarseLaw).reduced_intervals.symm ▸ mem)

private theorem encodedSafety (law : Distro install.Cell) (fits : install.FixedFits coarseLaw law) :
    Satisfies (install.safetyRowsOn (verdictProblem install coarseLaw) tolerance tests) (verdictMasses install coarseLaw law) ↔
      Safe tolerance tests (install.replay (install.project law) coarseLaw law) := by
  letI := install.cells.labels.decidableEq
  let problem := verdictProblem install coarseLaw
  exact install.safetyRowsOn_iff problem _ _ _ tolerance tests _ (fun test =>
    equiv_symm (gridMasses_integer_expectation law _ _ problem.distinct
      (supported install coarseLaw law fits) (install.changeResponse test)))

private theorem decodedSafety (point : Point (verdictProblem install coarseLaw).cells.length)
    (fits : Satisfies (verdictProblem install coarseLaw).rows point) :
    let law := ((verdictProblem install coarseLaw).decode point fits).distro
    Satisfies (install.safetyRowsOn (verdictProblem install coarseLaw) tolerance tests) point ↔
      Safe tolerance tests (install.replay (install.project law) coarseLaw law) := by
  let problem := verdictProblem install coarseLaw
  exact install.safetyRowsOn_iff problem _ _ _ tolerance tests point (fun test =>
    equiv_symm (simplexGrid_integer_expectation _ _ point ((problem.rows_iff point).mp fits).1
      problem.nonempty (install.changeResponse test)))

private def safeWitness (point : Point (verdictProblem install coarseLaw).cells.length)
    (fits : Satisfies (verdictProblem install coarseLaw).rows point)
    (safe : Satisfies (install.safetyRowsOn (verdictProblem install coarseLaw) tolerance tests) point) :
    SafeInstallation install coarseLaw tolerance tests :=
  let record := (verdictProblem install coarseLaw).decode point fits
  ⟨record.distro, decodedFits install coarseLaw point fits,
    (decodedSafety install coarseLaw tolerance tests point fits).mp safe⟩

private def badWitness (bad : ViolatingPoint (verdictProblem install coarseLaw).rows
    (install.safetyRowsOn (verdictProblem install coarseLaw) tolerance tests)) :
    UnsafeInstallation install coarseLaw tolerance tests :=
  let record := (verdictProblem install coarseLaw).decode bad.point bad.compatible
  let law := record.distro
  let host := install.replay (install.project law) coarseLaw law
  let failed := PairProblem.findViolation tolerance host tests (fun safe =>
    bad.notSafe ((decodedSafety install coarseLaw tolerance tests bad.point bad.compatible).mpr safe))
  ⟨law, decodedFits install coarseLaw bad.point bad.compatible, failed.val, failed.property.1, failed.property.2⟩

/-- For the existence of a safe witness, the risk bounds are additional
moment constraints. Their zeros may reduce this grid further. -/
def Installation.safeWitnessProblem : PartialMomentProblem install.Cell :=
  let problem := verdictProblem install coarseLaw
  { problem with intervals := problem.intervals ++ tests.map (install.safetyMoment tolerance) }

private theorem safeMoments_iff (law : Distro install.Cell) :
    (∀ row ∈ (install.safeWitnessProblem coarseLaw tolerance tests).intervals, row.LawHolds law) ↔
      install.FixedFits coarseLaw law ∧ Safe tolerance tests (install.replay (install.project law) coarseLaw law) := by
  change (∀ row ∈ ((verdictProblem install coarseLaw).intervals ++ tests.map (install.safetyMoment tolerance)),
    row.LawHolds law) ↔ _
  unfold verdictProblem
  rw [PartialMomentProblem.reduced_intervals]
  constructor
  · intro rows
    refine ⟨(install.fixedMoments_iff coarseLaw law).mp (fun row mem => rows row (List.mem_append_left _ mem)), ?_⟩
    intro test mem
    exact (install.safety_iff_native _ _ _ _ _).mp (rows _ (List.mem_append_right _ (List.mem_map_of_mem mem)))
  · rintro ⟨fits, safe⟩ row mem
    rcases List.mem_append.mp mem with old | testRow
    · exact (install.fixedMoments_iff coarseLaw law).mpr fits row old
    · obtain ⟨test, listed, rfl⟩ := List.mem_map.mp testRow
      exact (install.safety_iff_native _ _ _ _ _).mpr (safe test listed)

private def findSafe : SafeFeasibility (verdictProblem install coarseLaw).rows
    (install.safetyRowsOn (verdictProblem install coarseLaw) tolerance tests) :=
  letI := install.cells.labels.decidableEq
  match (install.safeWitnessProblem coarseLaw tolerance tests).solveZeroSupport with
  | .ok fitted =>
    let law := fitted.distro
    let valid := (safeMoments_iff install coarseLaw tolerance tests law).mp fitted.moments
    .feasible (verdictMasses install coarseLaw law) (verdictMasses_fit install coarseLaw law valid.1)
      ((encodedSafety install coarseLaw tolerance tests law valid.1).mpr valid.2)
  | .error excludes => .infeasible (fun point fits safe =>
    let fitted := (verdictProblem install coarseLaw).decode point fits
    let law := fitted.distro
    let moments := (safeMoments_iff install coarseLaw tolerance tests law).mpr
      ⟨decodedFits install coarseLaw point fits, (decodedSafety install coarseLaw tolerance tests point fits).mp safe⟩
    excludes ⟨(install.safeWitnessProblem coarseLaw tolerance tests).completeLaw law fitted.support moments⟩)

/-- Remove cells whose mass is forced to zero in the fixed class. The
same full-law predicate governs all decoded safety witnesses, including
when a removed link's native probability is queried. -/
def Installation.checkInstalled : InstallationVerdict install coarseLaw tolerance tests :=
  let problem := verdictProblem install coarseLaw
  match checkVerdictWith problem.rows (install.safetyRowsOn problem tolerance tests)
      (fun _ => findSafe install coarseLaw tolerance tests) with
  | .inconsistent refutes => .inconsistent (fun law fits =>
      refutes _ (verdictMasses_fit install coarseLaw law fits))
  | .safe point fits universal =>
    .safe (safeWitness install coarseLaw tolerance tests point fits (universal point fits)) (fun law admitted =>
      (encodedSafety install coarseLaw tolerance tests law admitted).mp (universal _ (verdictMasses_fit install coarseLaw law admitted)))
  | .violation bad universal => .violation (badWitness install coarseLaw tolerance tests bad) (fun law fits safe =>
      universal _ (verdictMasses_fit install coarseLaw law fits) ((encodedSafety install coarseLaw tolerance tests law fits).mpr safe))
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
