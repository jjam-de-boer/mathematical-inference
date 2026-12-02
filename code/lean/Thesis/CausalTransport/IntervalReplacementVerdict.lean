import Thesis.CausalTransport.CoupledIntervalLedger
import Thesis.CausalTransport.ReplacementExperimentBoundaries
import Thesis.Probability.Distros.RationalLinearVerdict

/-!
# Native replacement verdicts under interval evidence

The interval ledger describes one feasible population class. A safety
row has the same meaning on that class as in the exact experiment
checker. Feasible vectors decode to native hosts, including the two
witnesses needed to show that uncertain evidence leaves the verdict open.
-/

namespace Thesis.Causality.CoupledSerialHost.IntervalLedger

open Probability Probability.Distros RationalLinear SignedRatio ReplacementExperimentDesign

variable {I O V J U W E : Type} {setup : Setup I O V J U W E}
variable {firstWorlds nextWorlds : Nat}
variable (ledger : IntervalLedger setup firstWorlds nextWorlds)

private def masses (host : Host setup) : Point ledger.problem.cells.length :=
  letI := setup.cellAlphabet.labels.decidableEq
  gridMasses host.responseLaw ledger.problem.cells ledger.problem.default

private theorem encode (host : Host setup) (fits : ledger.Fits host) :
    Satisfies ledger.problem.rows (ledger.masses host) := by
  letI := setup.cellAlphabet.labels.decidableEq
  exact (ledger.problem.rows_iff _).mpr (ledger.problem.vectorOfLaw host.responseLaw
    (ledger.exactPart.full_support _) ((ledger.moments_iff _).mpr ((ledger.fits_iff_responseFits _).mp fits)))

private def decodedLaw (values : Point ledger.problem.cells.length)
    (fits : Satisfies ledger.problem.rows values) : ledger.problem.CompatibleLaw :=
  ledger.problem.lawOfVector values ((ledger.problem.rows_iff _).mp fits)

private def decode (values : Point ledger.problem.cells.length)
    (fits : Satisfies ledger.problem.rows values) : Host setup :=
  Host.ofLaw (ledger.decodedLaw values fits).distro

private theorem decode_fits (values : Point ledger.problem.cells.length)
    (fits : Satisfies ledger.problem.rows values) : ledger.Fits (ledger.decode values fits) := by
  apply (ledger.fits_iff_responseFits _).mpr
  exact (ledger.moments_iff _).mp (by
    simp only [decode, Host.ofLaw, Host.responseLaw, Distro.map_id]
    exact (ledger.decodedLaw values fits).moments)

private def rows (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    List (Inequality ledger.problem.cells.length) :=
  tests.flatMap (fun test => (safetyMoment setup tolerance test).rows ledger.problem.cells ledger.problem.default)

private theorem rows_iff_safe (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (values : Point ledger.problem.cells.length) (host : Host setup)
    (rates : ∀ test : Test I O V J U W E firstWorlds nextWorlds,
      Equiv (dot _ (ledger.problem.objectiveCoefficients (setup.changeResponse test)) values)
      (host.change test)) :
    Satisfies (ledger.rows tolerance tests) values ↔ Safe tolerance tests host := by
  have rowIff (test : Test I O V J U W E firstWorlds nextWorlds) :
      Satisfies ((safetyMoment setup tolerance test).rows ledger.problem.cells ledger.problem.default) values ↔
        Within tolerance (host.change test) :=
    ((safetyMoment setup tolerance test).rows_iff ledger.problem.cells ledger.problem.default values).trans
      (and_congr (le_congr (equiv_refl _) (rates test)) (le_congr (rates test) (equiv_refl _)))
  constructor
  · intro holds test listed
    exact (rowIff test).mp (fun row uses => holds row (List.mem_flatMap.mpr ⟨test, listed, uses⟩))
  · intro safe row listed
    obtain ⟨test, uses, generated⟩ := List.mem_flatMap.mp listed
    exact (rowIff test).mpr (safe test uses) row generated

private theorem encode_safe (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (host : Host setup) :
    Satisfies (ledger.rows tolerance tests) (ledger.masses host) ↔ Safe tolerance tests host := by
  letI := setup.cellAlphabet.labels.decidableEq
  apply ledger.rows_iff_safe tolerance tests _ host
  intro test
  exact equiv_trans (equiv_symm (gridMasses_integer_expectation host.responseLaw _ _
    ledger.problem.distinct (ledger.exactPart.full_support _) _))
    (equiv_symm (host.change_eq_expectation test))

private theorem decode_safe (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (values : Point ledger.problem.cells.length) (fits : Satisfies ledger.problem.rows values) :
    Satisfies (ledger.rows tolerance tests) values ↔ Safe tolerance tests (ledger.decode values fits) := by
  apply ledger.rows_iff_safe tolerance tests values _
  intro test
  have actual := (ledger.decode values fits).change_eq_expectation test
  have objective := simplexGrid_integer_expectation ledger.problem.cells ledger.problem.default values
    ((ledger.problem.rows_iff values).mp fits).1 ledger.problem.nonempty (setup.changeResponse test)
  exact equiv_trans (equiv_symm objective) (equiv_symm (by
    simpa only [decode, Host.ofLaw, Host.responseLaw, Distro.map_id] using actual))

structure Violation (ledger : IntervalLedger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  host : Host setup
  fits : ledger.Fits host
  test : Test I O V J U W E firstWorlds nextWorlds
  listed : test ∈ tests
  violates : ¬ Within tolerance (host.change test)

inductive Verdict (ledger : IntervalLedger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  | inconsistent (proof : ∀ host, ¬ ledger.Fits host)
  | safe (reference : Host setup) (fits : ledger.Fits reference)
      (proof : ∀ host, ledger.Fits host → Safe tolerance tests host)
  | violation (witness : Violation ledger tolerance tests)
      (proof : ∀ host, ledger.Fits host → ¬ Safe tolerance tests host)
  | unresolved (safeHost : Host setup) (fits : ledger.Fits safeHost) (safe : Safe tolerance tests safeHost)
      (witness : Violation ledger tolerance tests)

private def witnessOf {tolerance : QProb} {tests : Tests I O V J U W E firstWorlds nextWorlds}
    (witness : ViolatingPoint ledger.problem.rows (ledger.rows tolerance tests)) : Violation ledger tolerance tests :=
  let host := ledger.decode witness.point witness.compatible
  have failsSafety : ¬ Safe tolerance tests host := fun safe =>
    witness.notSafe ((ledger.decode_safe tolerance tests witness.point witness.compatible).mpr safe)
  let test := PairProblem.findViolation tolerance host tests failsSafety
  ⟨host, ledger.decode_fits witness.point witness.compatible, test.val, test.property.1, test.property.2⟩

/-- Decide which verdicts are possible. Even an empty test list requires
compatible evidence before returning a certificate of safety. -/
def check (tolerance : QProb) (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    Verdict ledger tolerance tests :=
  match RationalLinear.checkVerdict ledger.problem.rows (ledger.rows tolerance tests) with
  | .inconsistent refutes => .inconsistent (fun host fits => refutes _ (ledger.encode host fits))
  | .safe point fits proof =>
    .safe (ledger.decode point fits) (ledger.decode_fits point fits)
      (fun host valid => (ledger.encode_safe tolerance tests host).mp (proof _ (ledger.encode host valid)))
  | .violation witness proof =>
    .violation (ledger.witnessOf witness) (fun host fits safe =>
      proof _ (ledger.encode host fits) ((ledger.encode_safe tolerance tests host).mpr safe))
  | .unresolved point fits safe witness =>
    .unresolved (ledger.decode point fits) (ledger.decode_fits point fits)
      ((ledger.decode_safe tolerance tests point fits).mp safe) (ledger.witnessOf witness)

end Thesis.Causality.CoupledSerialHost.IntervalLedger
