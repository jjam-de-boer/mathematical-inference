import Thesis.CausalTransport.ReplacementExperimentDesign

/-!
# Two compatible populations with the same proposed measurements

The first block must satisfy every replacement tolerance. The second
must fit the same baseline ledger. Each proposed outcome cell adds
two inequalities equating its probability across the blocks. The two
directions below connect this finite system to actual native hosts.
-/

namespace Thesis.Causality.ReplacementExperimentDesign

open Probability Probability.Distros CoupledSerialHost RationalLinear

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}

structure PairProblem (ledger : Ledger setup firstWorlds nextWorlds) where
  tolerance : QProb
  tests : Tests I O V J P W E firstWorlds nextWorlds
  trials : Trials I O V J P W E firstWorlds nextWorlds

namespace PairProblem

variable {ledger : Ledger setup firstWorlds nextWorlds}

abbrev size (_pair : PairProblem ledger) : Nat := ledger.problem.cells.length

abbrev Weights (pair : PairProblem ledger) := Fin (pair.size + pair.size) → SignedRatio

def left (pair : PairProblem ledger) (values : pair.Weights) : Fin pair.size → SignedRatio :=
  fun i => values (i.castAdd pair.size)

def right (pair : PairProblem ledger) (values : pair.Weights) : Fin pair.size → SignedRatio :=
  fun i => values (Fin.natAdd pair.size i)

def rows (pair : PairProblem ledger) : List (Inequality (pair.size + pair.size)) :=
  let safeRows : List (Inequality (pair.size + pair.size)) :=
    (safeProblem ledger pair.tolerance pair.tests).rows.map (Inequality.leftBlock pair.size)
  (safeRows ++ ledger.problem.rows.map (Inequality.rightBlock pair.size)) ++
    (designEvents setup pair.trials).flatMap (fun event =>
      agreementRows (ledger.problem.objectiveCoefficients (eventResponse event)))

theorem rows_iff (pair : PairProblem ledger) (values : pair.Weights) :
    Satisfies pair.rows values ↔
      (safeProblem ledger pair.tolerance pair.tests).VectorHolds (pair.left values) ∧
      ledger.problem.VectorHolds (pair.right values) ∧
      ∀ event ∈ designEvents setup pair.trials,
        let coeff := ledger.problem.objectiveCoefficients (eventResponse event)
        SignedRatio.Equiv (dot pair.size coeff (pair.left values)) (dot pair.size coeff (pair.right values)) := by
  constructor
  · intro fits
    refine ⟨?_, ?_, ?_⟩
    · apply ((safeProblem ledger pair.tolerance pair.tests).rows_iff _).mp
      intro row listed
      exact (row.leftBlock_iff pair.size values).mp
        (fits _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem listed))))
    · apply (ledger.problem.rows_iff _).mp
      intro row listed
      exact (row.rightBlock_iff pair.size values).mp
        (fits _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem listed))))
    · intro event listed
      apply (agreementRows_iff _ values).mp
      intro row member
      exact fits row (List.mem_append_right _ (List.mem_flatMap.mpr ⟨event, listed, member⟩))
  · rintro ⟨before, after, agrees⟩ row listed
    rcases List.mem_append.mp listed with marginals | measurements
    · rcases List.mem_append.mp marginals with inLeft | inRight
      · obtain ⟨original, member, rfl⟩ := List.mem_map.mp inLeft
        exact (original.leftBlock_iff pair.size values).mpr
          (((safeProblem ledger pair.tolerance pair.tests).rows_iff _).mpr before original member)
      · obtain ⟨original, member, rfl⟩ := List.mem_map.mp inRight
        exact (original.rightBlock_iff pair.size values).mpr
          ((ledger.problem.rows_iff _).mpr after original member)
    · obtain ⟨event, member, rowMember⟩ := List.mem_flatMap.mp measurements
      exact (agreementRows_iff _ values).mpr (agrees event member) row rowMember

def masses (ledger : Ledger setup firstWorlds nextWorlds) (host : Host setup) :
    Fin ledger.problem.cells.length → SignedRatio :=
  letI := setup.cellAlphabet.labels.decidableEq
  gridMasses host.responseLaw ledger.problem.cells ledger.problem.default

theorem masses_expectation (ledger : Ledger setup firstWorlds nextWorlds) (host : Host setup)
    (response : setup.Cell → Int) :
    SignedRatio.Equiv (host.responseLaw.rationalExpectation (integerResponse response))
      (dot ledger.problem.cells.length (ledger.problem.objectiveCoefficients response) (masses ledger host)) := by
  letI := setup.cellAlphabet.labels.decidableEq
  exact gridMasses_integer_expectation host.responseLaw _ _ ledger.problem.distinct
    (ledger.full_support host.responseLaw) response

theorem masses_event (ledger : Ledger setup firstWorlds nextWorlds) (host : Host setup)
    (event : Event setup.Cell) :
    SignedRatio.Equiv (host.responseLaw.record.probVal event).toSignedRatio
      (dot ledger.problem.cells.length (ledger.problem.objectiveCoefficients (eventResponse event))
        (masses ledger host)) :=
  SignedRatio.equiv_trans (SignedRatio.equiv_symm (eventResponse_expectation _ _))
    (masses_expectation ledger host _)

theorem encode (pair : PairProblem ledger) (safeHost other : Host setup)
    (safeFits : ledger.Fits safeHost) (otherFits : ledger.Fits other)
    (safe : Safe pair.tolerance pair.tests safeHost)
    (same : Indistinguishable pair.trials safeHost other) :
    Satisfies pair.rows (Fin.addCases (masses ledger safeHost) (masses ledger other)) := by
  letI := setup.cellAlphabet.labels.decidableEq
  let values : pair.Weights := Fin.addCases (masses ledger safeHost) (masses ledger other)
  change Satisfies pair.rows values
  have first : pair.left values = masses ledger safeHost := by
    funext index
    simp only [PairProblem.left, values, Fin.addCases_left]
  have second : pair.right values = masses ledger other := by
    funext index
    simp only [PairProblem.right, values, Fin.addCases_right]
  apply (pair.rows_iff values).mpr
  rw [first, second]
  refine ⟨?_, ?_, ?_⟩
  · exact (safeProblem ledger pair.tolerance pair.tests).vectorOfLaw safeHost.responseLaw
      (ledger.full_support _) (safeMoments_of_host ledger _ _ _ safeFits safe)
  · exact ledger.problem.vectorOfLaw other.responseLaw (ledger.full_support _)
      ((ledger.moments_iff _).mpr ((ledger.fits_iff_responseFits other).mp otherFits))
  · intro event listed
    have part := (indistinguishable_iff_events _ _ _).mp same event listed
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (masses_event ledger safeHost event))
      (SignedRatio.equiv_trans (QProb.toSignedRatio_congr part) (masses_event ledger other event))

def leftLaw (pair : PairProblem ledger) (values : pair.Weights) (fits : Satisfies pair.rows values) :
    (safeProblem ledger pair.tolerance pair.tests).CompatibleLaw :=
  letI := setup.cellAlphabet.labels.decidableEq
  (safeProblem ledger pair.tolerance pair.tests).lawOfVector _ ((pair.rows_iff values).mp fits).1

def rightLaw (pair : PairProblem ledger) (values : pair.Weights) (fits : Satisfies pair.rows values) :
    ledger.problem.CompatibleLaw :=
  letI := setup.cellAlphabet.labels.decidableEq
  ledger.problem.lawOfVector _ ((pair.rows_iff values).mp fits).2.1

/-- Decoded populations both use the native host constructor. Its map by
identity keeps the event probabilities of the rational solver's law. -/
private theorem grid_event (problem : PartialMomentProblem A) [DecidableEq A]
    (values : Fin problem.cells.length → SignedRatio) (fits : problem.VectorHolds values)
    (event : Event A) :
    SignedRatio.Equiv ((problem.lawOfVector values fits).distro.record.probVal event).toSignedRatio
      (dot problem.cells.length (problem.objectiveCoefficients (eventResponse event)) values) :=
  SignedRatio.equiv_trans (SignedRatio.equiv_symm (eventResponse_expectation _ _))
    (simplexGrid_integer_expectation _ _ _ fits.1 problem.nonempty _)

theorem decoded_same (pair : PairProblem ledger) (values : pair.Weights)
    (fits : Satisfies pair.rows values) :
    Indistinguishable pair.trials (Host.ofLaw (pair.leftLaw values fits).distro)
      (Host.ofLaw (pair.rightLaw values fits).distro) := by
  letI := setup.cellAlphabet.labels.decidableEq
  apply (indistinguishable_iff_events _ _ _).mpr
  intro event listed
  have lhs := grid_event (safeProblem ledger pair.tolerance pair.tests) (pair.left values)
    ((pair.rows_iff values).mp fits).1 event
  have rhs := grid_event ledger.problem (pair.right values) ((pair.rows_iff values).mp fits).2.1 event
  have equal := ((pair.rows_iff values).mp fits).2.2 event listed
  have qprob := (QProb.toSignedRatio_equiv_iff _ _).mp
    (SignedRatio.equiv_trans lhs (SignedRatio.equiv_trans equal (SignedRatio.equiv_symm rhs)))
  exact QProb.equiv_trans ((pair.leftLaw values fits).distro.map_probVal id event)
    (QProb.equiv_trans qprob (QProb.equiv_symm ((pair.rightLaw values fits).distro.map_probVal id event)))

theorem decoded_change (pair : PairProblem ledger) (values : pair.Weights)
    (fits : Satisfies pair.rows values) (test : Test I O V J P W E firstWorlds nextWorlds) :
    SignedRatio.Equiv ((Host.ofLaw (pair.rightLaw values fits).distro).change test)
      (dot pair.size (ledger.problem.objectiveCoefficients (setup.changeResponse test)) (pair.right values)) := by
  letI := setup.cellAlphabet.labels.decidableEq
  exact SignedRatio.equiv_trans (ofLaw_expected_change _ test)
    (simplexGrid_integer_expectation _ _ _ ((pair.rows_iff values).mp fits).2.1.1 ledger.problem.nonempty _)

end PairProblem

end Thesis.Causality.ReplacementExperimentDesign
