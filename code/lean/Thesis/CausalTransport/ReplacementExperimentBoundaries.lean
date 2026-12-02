import Thesis.CausalTransport.ReplacementExperimentPairs
import Thesis.Probability.Distros.RationalToleranceBoundarySearch

/-!
# Tolerance boundaries in the native replacement checker

One response-mass vector supplies all native host risks and all exact
trial outcomes. The signed risk rows and the readout rows use the same
grid as the complete two-population checker. The bridge transports both
deciding proofs and ambiguity witnesses to actual executable hosts.
-/

namespace Thesis.Causality.ReplacementExperimentDesign

open Probability Probability.Distros CoupledSerialHost RationalLinear

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat} {ledger : Ledger setup firstWorlds nextWorlds}

namespace PairProblem

def safetyRows (pair : PairProblem ledger) : List (Inequality pair.size) :=
  pair.tests.flatMap (fun test =>
    (safetyMoment setup pair.tolerance test).rows ledger.problem.cells ledger.problem.default)

def readoutRows (pair : PairProblem ledger) : List (Fin pair.size → Int) :=
  (designEvents setup pair.trials).map (fun event => ledger.problem.objectiveCoefficients (eventResponse event))

private theorem nativeSafety (pair : PairProblem ledger) (host : Host setup) (values : Assignment pair.size)
    (risk : ∀ test : Test I O V J P W E firstWorlds nextWorlds,
      SignedRatio.Equiv (host.change test)
        (dot pair.size (ledger.problem.objectiveCoefficients (setup.changeResponse test)) values)) :
    Satisfies pair.safetyRows values ↔ Safe pair.tolerance pair.tests host := by
  have localTest (test : Test I O V J P W E firstWorlds nextWorlds) :
      Satisfies ((safetyMoment setup pair.tolerance test).rows ledger.problem.cells ledger.problem.default) values
        ↔ Within pair.tolerance (host.change test) :=
    ((safetyMoment setup pair.tolerance test).rows_iff _ _ values).trans
      (and_congr (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm (risk test)))
        (SignedRatio.le_congr (SignedRatio.equiv_symm (risk test)) (SignedRatio.equiv_refl _)))
  constructor
  · intro rows test listed
    exact (localTest test).mp (fun row member => rows row (List.mem_flatMap.mpr ⟨test, listed, member⟩))
  · intro safe row member
    obtain ⟨test, listed, inclusion⟩ := List.mem_flatMap.mp member
    exact (localTest test).mpr (safe test listed) row inclusion

private theorem nativeReadouts (pair : PairProblem ledger) (left right : Host setup)
    (x y : Assignment pair.size)
    (leftEvent : ∀ event : Event setup.Cell,
      SignedRatio.Equiv (left.responseLaw.record.probVal event).toSignedRatio
        (dot pair.size (ledger.problem.objectiveCoefficients (eventResponse event)) x))
    (rightEvent : ∀ event : Event setup.Cell,
      SignedRatio.Equiv (right.responseLaw.record.probVal event).toSignedRatio
        (dot pair.size (ledger.problem.objectiveCoefficients (eventResponse event)) y)) :
    EqualReadings pair.readoutRows x y ↔ Indistinguishable pair.trials left right := by
  rw [indistinguishable_iff_events]
  constructor
  · intro readings event listed
    exact (QProb.toSignedRatio_equiv_iff _ _).mp
      (SignedRatio.equiv_trans (leftEvent event) (SignedRatio.equiv_trans
        (readings _ (List.mem_map_of_mem listed)) (SignedRatio.equiv_symm (rightEvent event))))
  · intro same read listed
    obtain ⟨event, member, rfl⟩ := List.mem_map.mp listed
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (leftEvent event))
      (SignedRatio.equiv_trans (QProb.toSignedRatio_congr (same event member)) (rightEvent event))

private theorem encodeFits (host : Host setup) (fits : ledger.Fits host) :
    Satisfies ledger.problem.rows (masses ledger host) := by
  letI := setup.cellAlphabet.labels.decidableEq
  exact (ledger.problem.rows_iff _).mpr (ledger.problem.vectorOfLaw host.responseLaw
    (ledger.full_support _) ((ledger.moments_iff _).mpr ((ledger.fits_iff_responseFits host).mp fits)))

private theorem encodeSafety (pair : PairProblem ledger) (host : Host setup) :
    Satisfies pair.safetyRows (masses ledger host) ↔ Safe pair.tolerance pair.tests host :=
  pair.nativeSafety host _ (fun test => SignedRatio.equiv_trans (host.change_eq_expectation test)
    (masses_expectation ledger host _))

private def decode (values : Fin ledger.problem.cells.length → SignedRatio)
    (valid : Satisfies ledger.problem.rows values) : ledger.problem.CompatibleLaw :=
  ledger.problem.lawOfVector values ((ledger.problem.rows_iff _).mp valid)

private theorem decodeSafety (pair : PairProblem ledger) (values : Assignment pair.size)
    (valid : Satisfies ledger.problem.rows values) :
    Satisfies pair.safetyRows values ↔ Safe pair.tolerance pair.tests (Host.ofLaw (decode values valid).distro) :=
  pair.nativeSafety _ _ (fun test => SignedRatio.equiv_trans (ofLaw_expected_change _ test)
    (simplexGrid_integer_expectation _ _ _ ((ledger.problem.rows_iff _).mp valid).1 ledger.problem.nonempty _))

private theorem decodeEvent (values : Fin ledger.problem.cells.length → SignedRatio)
    (valid : Satisfies ledger.problem.rows values) (event : Event setup.Cell) :
    SignedRatio.Equiv ((Host.ofLaw (decode values valid).distro).responseLaw.record.probVal event).toSignedRatio
      (dot ledger.problem.cells.length (ledger.problem.objectiveCoefficients (eventResponse event)) values) := by
  letI := setup.cellAlphabet.labels.decidableEq
  exact SignedRatio.equiv_trans (QProb.toSignedRatio_congr ((decode values valid).distro.map_probVal id event))
    (grid_event ledger.problem _ ((ledger.problem.rows_iff _).mp valid) event)

theorem settles_of_rows (pair : PairProblem ledger)
    (proof : SettlesRows ledger.problem.rows pair.safetyRows pair.readoutRows) :
    Settles ledger pair.tolerance pair.tests pair.trials := by
  intro left right leftFits rightFits indistinguishable
  let x := masses ledger left
  let y := masses ledger right
  have equal : EqualReadings pair.readoutRows x y :=
    (pair.nativeReadouts left right x y (masses_event ledger left) (masses_event ledger right)).mpr indistinguishable
  exact (pair.encodeSafety left).symm.trans
    ((proof x y (encodeFits left leftFits) (encodeFits right rightFits) equal).trans (pair.encodeSafety right))

/-- Recover a listed native test from a refutation of safety. -/
def findViolation (tolerance : QProb) (host : Host setup) :
    (tests : Tests I O V J P W E firstWorlds nextWorlds) → ¬ Safe tolerance tests host →
      {test // test ∈ tests ∧ ¬ Within tolerance (host.change test)}
  | [], impossible => False.elim (impossible (fun _ member => False.elim (List.not_mem_nil member)))
  | test :: rest, fails =>
    if holds : Within tolerance (host.change test) then
      let tail := findViolation tolerance host rest (fun remaining => fails (fun other member =>
        (List.mem_cons.mp member).elim (fun equal => equal ▸ holds) (remaining other)))
      ⟨tail.val, List.mem_cons_of_mem _ tail.property.1, tail.property.2⟩
    else ⟨test, List.mem_cons_self .., holds⟩

def decodeAmbiguity (pair : PairProblem ledger)
    (witness : RowAmbiguity ledger.problem.rows pair.safetyRows pair.readoutRows) :
    Ambiguity ledger pair.tolerance pair.tests pair.trials := by
  let left := decode witness.safe witness.safeFits
  let right := decode witness.unsafeValues witness.unsafeFits
  let leftHost : Host setup := Host.ofLaw left.distro
  let rightHost : Host setup := Host.ofLaw right.distro
  have safe := (pair.decodeSafety witness.safe witness.safeFits).mp witness.safeHolds
  have fails : ¬ Safe pair.tolerance pair.tests rightHost := fun allSafe =>
    witness.violation ((pair.decodeSafety witness.unsafeValues witness.unsafeFits).mpr allSafe
      witness.violated witness.listed)
  let broken := findViolation pair.tolerance rightHost pair.tests fails
  refine ⟨leftHost, rightHost, ledger.realize_fits left, ledger.realize_fits right, ?_,
    safe, broken.val, broken.property.1, broken.property.2⟩
  exact (pair.nativeReadouts leftHost rightHost witness.safe witness.unsafeValues
    (decodeEvent witness.safe witness.safeFits) (decodeEvent witness.unsafeValues witness.unsafeFits)).mp witness.same

inductive NativeBoundaryCheck (pair : PairProblem ledger) where
  | decides (proof : Settles ledger pair.tolerance pair.tests pair.trials)
  | ambiguous (witness : Ambiguity ledger pair.tolerance pair.tests pair.trials)
  | noInterior (excluded : ¬ ∃ values, RelativeInterior ledger.problem.rows values ∧ Satisfies pair.safetyRows values)

/-- Check the boundary criterion after the ordinary replacement procedure
has found a feasible safe host. The fallback retains its original input. -/
def checkNativeBoundaries (pair : PairProblem ledger) (seed : Host setup)
    (fits : ledger.Fits seed) (safe : Safe pair.tolerance pair.tests seed) : NativeBoundaryCheck pair :=
  match checkBoundaries ledger.problem.rows pair.safetyRows pair.readoutRows (masses ledger seed)
      (encodeFits seed fits) ((pair.encodeSafety seed).mpr safe) with
  | .decides proof => .decides (pair.settles_of_rows proof)
  | .ambiguous witness => .ambiguous (pair.decodeAmbiguity witness)
  | .noInterior excluded => .noInterior excluded

inductive NativeProperFaceCheck (pair : PairProblem ledger) where
  | decides (proof : Settles ledger pair.tolerance pair.tests pair.trials)
  | crossesFace (witness : Ambiguity ledger pair.tolerance pair.tests pair.trials)
  | crossesTolerance (witness : Ambiguity ledger pair.tolerance pair.tests pair.trials)

/-- Continue on the smallest safe face. In either failure branch, decode
the rational pair against the original ledger and the native test suite. -/
def checkNativeProperFace (pair : PairProblem ledger) (seed : Host setup)
    (fits : ledger.Fits seed) (safe : Safe pair.tolerance pair.tests seed) : NativeProperFaceCheck pair :=
  match checkProperFace ledger.problem.rows pair.safetyRows pair.readoutRows (masses ledger seed)
      (encodeFits seed fits) ((pair.encodeSafety seed).mpr safe) with
  | .decides proof => .decides (pair.settles_of_rows proof)
  | .crossesFace witness => .crossesFace (pair.decodeAmbiguity witness)
  | .crossesTolerance witness => .crossesTolerance (pair.decodeAmbiguity witness)

end PairProblem

end Thesis.Causality.ReplacementExperimentDesign
