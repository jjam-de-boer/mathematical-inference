import Thesis.CausalTransport.ReplacementExperimentBoundaries

/-!
# Decide whether a proposed measurement set settles replacement safety

Find a safe compatible population first. If such a population exists,
put it on both sides to seed the two-copy system. For each listed test
search for a strictly excessive right-hand risk change in either direction.
The optimization certificates cover all compatible couplings and exact
measurement outcomes, including boundaries and impossible evidence.
-/

namespace Thesis.Causality.ReplacementExperimentDesign

open Probability Probability.Distros CoupledSerialHost RationalLinear

variable {I O V J P W E : Type} {setup : Setup I O V J P W E}
variable {firstWorlds nextWorlds : Nat}
variable {ledger : Ledger setup firstWorlds nextWorlds}

private inductive Direction
  | high
  | low

private def Direction.orient (direction : Direction) (value : SignedRatio) : SignedRatio :=
  match direction with
  | .high => value
  | .low => SignedRatio.neg value

private def directedResponse (direction : Direction) (setup : Setup I O V J P W E)
    (test : Test I O V J P W E firstWorlds nextWorlds) : setup.Cell → Int :=
  match direction with
  | .high => setup.changeResponse test
  | .low => fun cell => -(setup.changeResponse test cell)

private def coefficients (pair : PairProblem ledger)
    (test : Test I O V J P W E firstWorlds nextWorlds) (direction : Direction) :
    Fin (pair.size + pair.size) → Int :=
  Fin.addCases (fun _ => 0) (ledger.problem.objectiveCoefficients (directedResponse direction setup test))

private theorem dot_direction (pair : PairProblem ledger)
    (test : Test I O V J P W E firstWorlds nextWorlds) (direction : Direction) (values : pair.Weights) :
    SignedRatio.Equiv (dot (pair.size + pair.size) (coefficients pair test direction) values)
      (direction.orient (dot pair.size (ledger.problem.objectiveCoefficients (setup.changeResponse test))
        (pair.right values))) := by
  refine SignedRatio.equiv_trans (dot_rightBlock pair.size _ values) ?_
  cases direction
  · exact SignedRatio.equiv_refl _
  · exact dot_neg_coefficients pair.size _ _

private theorem Direction.congr (direction : Direction) {a b : SignedRatio} (same : SignedRatio.Equiv a b) :
    SignedRatio.Equiv (direction.orient a) (direction.orient b) := by
  cases direction
  · exact same
  · exact SignedRatio.neg_congr same

private theorem orient_low_iff (value : SignedRatio) (tolerance : QProb) :
    SignedRatio.LE (Direction.low.orient value) tolerance.toSignedRatio ↔
      SignedRatio.LE (SignedRatio.neg tolerance.toSignedRatio) value :=
  (SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.neg_neg _)).symm.trans
    (SignedRatio.neg_le_neg_iff (SignedRatio.neg tolerance.toSignedRatio) value)

private theorem Direction.within (direction : Direction) {tolerance : QProb} {value : SignedRatio}
    (safe : Within tolerance value) : SignedRatio.LE (direction.orient value) tolerance.toSignedRatio := by
  cases direction
  · exact safe.2
  · exact (orient_low_iff _ _).mpr safe.1

private theorem dot_outer (pair : PairProblem ledger)
    (test : Test I O V J P W E firstWorlds nextWorlds) (direction : Direction)
    (values : pair.Weights) (fits : Satisfies pair.rows values) :
    let response := directedResponse direction setup test
    SignedRatio.LE (responseLower ledger.problem.cells response)
      (dot (pair.size + pair.size) (coefficients pair test direction) values) ∧
    SignedRatio.LE (dot (pair.size + pair.size) (coefficients pair test direction) values)
      (responseUpper ledger.problem.cells response) := by
  let response := directedResponse direction setup test
  let law := pair.rightLaw values fits
  have actual := response_expectation_bounds law.distro _ response law.support
  have matching := simplexGrid_integer_expectation ledger.problem.cells ledger.problem.default
    (pair.right values) ((pair.rows_iff values).mp fits).2.1.1 ledger.problem.nonempty response
  have equal := SignedRatio.equiv_trans matching (SignedRatio.equiv_symm
    (dot_rightBlock pair.size (ledger.problem.objectiveCoefficients response) values))
  exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) equal).mp actual.1,
    (SignedRatio.le_congr equal (SignedRatio.equiv_refl _)).mp actual.2⟩

private def decodeViolation (pair : PairProblem ledger)
    (test : Test I O V J P W E firstWorlds nextWorlds) (listed : test ∈ pair.tests)
    (direction : Direction) (values : pair.Weights) (fits : Satisfies pair.rows values)
    (violates : ¬ SignedRatio.LE (dot (pair.size + pair.size) (coefficients pair test direction) values)
      pair.tolerance.toSignedRatio) :
    Ambiguity ledger pair.tolerance pair.tests pair.trials := by
  let left := pair.leftLaw values fits
  let right := pair.rightLaw values fits
  have leftOK := host_of_safeMoments ledger pair.tolerance pair.tests left.distro left.moments
  have same := SignedRatio.equiv_trans (dot_direction pair test direction values)
    (direction.congr (SignedRatio.equiv_symm (pair.decoded_change values fits test)))
  exact ⟨Host.ofLaw left.distro, Host.ofLaw right.distro, leftOK.1, ledger.realize_fits right,
    pair.decoded_same values fits, leftOK.2, test, listed, fun safe =>
      violates ((SignedRatio.le_congr same (SignedRatio.equiv_refl _)).mpr (direction.within safe))⟩

private def boundedDirection (pair : PairProblem ledger)
    (test : Test I O V J P W E firstWorlds nextWorlds) (direction : Direction)
    (seed : pair.Weights) (fits : Satisfies pair.rows seed) :
    UpperCheck pair.rows (coefficients pair test direction) pair.tolerance.toSignedRatio :=
  let response := directedResponse direction setup test
  checkUpper pair.rows (coefficients pair test direction) pair.tolerance.toSignedRatio
    (responseLower ledger.problem.cells response) (responseUpper ledger.problem.cells response)
    seed fits (dot_outer pair test direction)

private theorem boundForHost (pair : PairProblem ledger)
    (test : Test I O V J P W E firstWorlds nextWorlds) (direction : Direction)
    (held : ∀ values, Satisfies pair.rows values →
      SignedRatio.LE (dot (pair.size + pair.size) (coefficients pair test direction) values)
        pair.tolerance.toSignedRatio)
    (left right : Host setup) (leftFits : ledger.Fits left) (rightFits : ledger.Fits right)
    (safe : Safe pair.tolerance pair.tests left) (same : Indistinguishable pair.trials left right) :
    SignedRatio.LE (direction.orient (right.change test)) pair.tolerance.toSignedRatio := by
  let values : pair.Weights := Fin.addCases (PairProblem.masses ledger left) (PairProblem.masses ledger right)
  have fits := pair.encode left right leftFits rightFits safe same
  have native := SignedRatio.equiv_trans (right.change_eq_expectation test)
    (PairProblem.masses_expectation ledger right _)
  have comparable := dot_direction pair test direction values
  have rightWeights : pair.right values = PairProblem.masses ledger right := by
    funext i
    simp only [PairProblem.right, values, Fin.addCases_right]
  rw [rightWeights] at comparable
  exact (SignedRatio.le_congr (SignedRatio.equiv_trans comparable (direction.congr
    (SignedRatio.equiv_symm native))) (SignedRatio.equiv_refl _)).mp (held values fits)

private def Implication (pair : PairProblem ledger) (tests : Tests I O V J P W E firstWorlds nextWorlds) : Prop :=
  ∀ left right, ledger.Fits left → ledger.Fits right → Safe pair.tolerance pair.tests left →
    Indistinguishable pair.trials left right → Safe pair.tolerance tests right

private inductive PairCheck (pair : PairProblem ledger)
    (tests : Tests I O V J P W E firstWorlds nextWorlds) where
  | separates (proof : Implication pair tests)
  | ambiguous (witness : Ambiguity ledger pair.tolerance pair.tests pair.trials)

private def checkTests (pair : PairProblem ledger) (seed : pair.Weights) (fits : Satisfies pair.rows seed) :
    (remaining : Tests I O V J P W E firstWorlds nextWorlds) →
    (∀ test ∈ remaining, test ∈ pair.tests) → PairCheck pair remaining
  | [], _ => .separates (fun _ _ _ _ _ _ _ inNil => False.elim (List.not_mem_nil inNil))
  | test :: tail, all =>
    let listed := all test (List.mem_cons_self ..)
    match boundedDirection pair test .high seed fits with
    | .violates values valid above => .ambiguous (decodeViolation pair test listed .high values valid above)
    | .bounded upper =>
      match boundedDirection pair test .low seed fits with
      | .violates values valid below => .ambiguous (decodeViolation pair test listed .low values valid below)
      | .bounded lower =>
        match checkTests pair seed fits tail (fun test member => all test (List.mem_cons_of_mem _ member)) with
        | .ambiguous witness => .ambiguous witness
        | .separates rest => .separates (by
          intro lhs rhs lhsFits rhsFits safe same target member
          rcases List.mem_cons.mp member with equal | later
          · subst target
            exact ⟨(orient_low_iff _ _).mp (boundForHost pair test .low lower
                lhs rhs lhsFits rhsFits safe same),
              boundForHost pair test .high upper lhs rhs lhsFits rhsFits safe same⟩
          · exact rest lhs rhs lhsFits rhsFits safe same target later)

private theorem settles_of_implication (pair : PairProblem ledger)
    (forward : Implication pair pair.tests) : Settles ledger pair.tolerance pair.tests pair.trials := by
  intro left right leftFits rightFits same
  exact ⟨fun safe => forward left right leftFits rightFits safe same,
    fun safe => forward right left rightFits leftFits safe (fun trial member => (same trial member).symm)⟩

inductive DesignCheck (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (trials : Trials I O V J P W E firstWorlds nextWorlds) where
  | incompatible (excluded : ¬ ∃ host, ledger.Fits host)
  | settles (host : Host setup) (fits : ledger.Fits host) (proof : Settles ledger tolerance tests trials)
  | ambiguous (witness : Ambiguity ledger tolerance tests trials)

/-- Structural separation is a shortcut when a trial exposes the entire
finite response cell. The general two-copy check still accepts designs
that separate the tolerance decision with less information. -/
private def Exposes (setup : Setup I O V J P W E) (trial : Trial I O V J P W E firstWorlds nextWorlds) : Prop :=
  ∀ a ∈ setup.cellAlphabet.labels.enumeration, ∀ b ∈ setup.cellAlphabet.labels.enumeration,
    trial.experiment.read setup.verdict a = trial.experiment.read setup.verdict b → a = b

private instance (setup : Setup I O V J P W E) (trial : Trial I O V J P W E firstWorlds nextWorlds) :
    Decidable (Exposes setup trial) := by
  letI := setup.cellAlphabet.labels.decidableEq
  letI := trial.experiment.labels.decidableEq
  unfold Exposes
  infer_instance

private theorem sameResponse_of_exposes (trial : Trial I O V J P W E firstWorlds nextWorlds)
    (exposes : Exposes setup trial) (left right : Host setup)
    (same : (trial.prediction left).SameLaw (trial.prediction right)) :
    left.responseLaw.SameLaw right.responseLaw := by
  let cells := setup.cellAlphabet.labels
  letI := cells.decidableEq
  letI := trial.experiment.labels.decidableEq
  apply FiniteProbRecord.probVal_extensional_of_singletons _ _ (deduplicate cells.enumeration)
    (deduplicate_nodup _) (fun value => (mem_deduplicate _ _).mpr (cells.enumeration_complete value))
  intro cell
  let read := trial.experiment.read setup.verdict
  let event := FiniteProbRecord.singletonEvent (read cell)
  have pointwise (other : setup.Cell) : (FiniteProbRecord.singletonEvent cell) other = event (read other) := by
    change decide (other = cell) = decide (read other = read cell)
    by_cases equal : other = cell
    · simp [equal]
    · have distinct : read other ≠ read cell := fun readings =>
        equal (exposes other (cells.enumeration_complete other) cell (cells.enumeration_complete cell) readings)
      simp [equal, distinct]
  exact QProb.equiv_trans (left.responseLaw.record.probVal_congr _ _ pointwise)
    (QProb.equiv_trans (QProb.equiv_symm (left.responseLaw.map_probVal read event))
      (QProb.equiv_trans (same event) (QProb.equiv_trans (right.responseLaw.map_probVal read event)
        (QProb.equiv_symm (right.responseLaw.record.probVal_congr _ _ pointwise)))))

private theorem settles_of_exposes (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (trials : Trials I O V J P W E firstWorlds nextWorlds)
    (present : ∃ trial ∈ trials, Exposes setup trial) : Settles ledger tolerance tests trials := by
  obtain ⟨trial, listed, exposes⟩ := present
  intro left right _ _ same
  have joint := sameResponse_of_exposes trial exposes left right (same trial listed)
  have risk (run : Run I O V J P W E firstWorlds nextWorlds) : QProb.Equiv (left.risk run) (right.risk run) :=
    QProb.equiv_trans (left.risk_eq_responseLaw run)
      (QProb.equiv_trans (joint _) (QProb.equiv_symm (right.risk_eq_responseLaw run)))
  have change (test : Test I O V J P W E firstWorlds nextWorlds) :
      Within tolerance (left.change test) ↔ Within tolerance (right.change test) := by
    have equal := ratio_sub_congr (QProb.toSignedRatio_congr (risk (.after, test)))
      (QProb.toSignedRatio_congr (risk (.before, test)))
    exact and_congr (SignedRatio.le_congr (SignedRatio.equiv_refl _) equal)
      (SignedRatio.le_congr equal (SignedRatio.equiv_refl _))
  exact ⟨fun safe test member => (change test).mp (safe test member),
    fun safe test member => (change test).mpr (safe test member)⟩

/-- The complete two-population reference check from a feasible safe
population. This also applies when the safe set has a proper face. -/
def checkTwoPopulations (pair : PairProblem ledger) (good : Host setup)
    (goodFits : ledger.Fits good) (goodSafe : Safe pair.tolerance pair.tests good) :
    DesignCheck ledger pair.tolerance pair.tests pair.trials :=
  have same : Indistinguishable pair.trials good good :=
    fun trial _ => Distro.SameLaw.refl (trial.prediction good)
  have feasible := pair.encode good good goodFits goodFits goodSafe same
  match checkTests pair _ feasible pair.tests (fun _ member => member) with
  | .ambiguous witness => .ambiguous witness
  | .separates separated => .settles good goodFits (settles_of_implication pair separated)

private def checkAgainstUsing {tolerance : QProb} {tests : Tests I O V J P W E firstWorlds nextWorlds}
    (baseline : Ambiguity ledger tolerance tests [])
    (trials : Trials I O V J P W E firstWorlds nextWorlds) (useFace : Bool) :
    DesignCheck ledger tolerance tests trials :=
  if enough : ∃ trial ∈ trials, Exposes setup trial then
    .settles baseline.safeHost baseline.safeFits (settles_of_exposes ledger tolerance tests trials enough)
  else if same : ∀ event ∈ designEvents setup trials,
      QProb.Equiv (baseline.safeHost.responseLaw.record.probVal event)
        (baseline.unsafeHost.responseLaw.record.probVal event) then
    .ambiguous { baseline with same := (indistinguishable_iff_events _ _ _).mpr same }
  else
    let pair : PairProblem ledger := ⟨tolerance, tests, trials⟩
    match pair.checkNativeBoundaries baseline.safeHost baseline.safeFits baseline.safe with
    | .decides proof => .settles baseline.safeHost baseline.safeFits proof
    | .ambiguous witness => .ambiguous witness
    | .noInterior _ =>
      if useFace then
        match pair.checkNativeProperFace baseline.safeHost baseline.safeFits baseline.safe with
        | .decides proof => .settles baseline.safeHost baseline.safeFits proof
        | .crossesFace witness | .crossesTolerance witness => .ambiguous witness
      else checkTwoPopulations pair baseline.safeHost baseline.safeFits baseline.safe

/-- Reuse a safe and an unsafe baseline population. When the initial
shortcuts are inconclusive, check the tolerance boundary either in the
relative interior of the baseline or on the smallest safe face. -/
def checkAgainst {tolerance : QProb} {tests : Tests I O V J P W E firstWorlds nextWorlds}
    (baseline : Ambiguity ledger tolerance tests [])
    (trials : Trials I O V J P W E firstWorlds nextWorlds) : DesignCheck ledger tolerance tests trials :=
  checkAgainstUsing baseline trials true

/-- Retain the complete two-population fallback after the same
interior-boundary check and structural shortcuts. -/
def checkAgainstWithTwoPopulationFallback {tolerance : QProb} {tests : Tests I O V J P W E firstWorlds nextWorlds}
    (baseline : Ambiguity ledger tolerance tests [])
    (trials : Trials I O V J P W E firstWorlds nextWorlds) : DesignCheck ledger tolerance tests trials :=
  checkAgainstUsing baseline trials false

/-- Decide tolerance ambiguity before any proposed experiment is observed.
Separate inconsistent and uniformly decided baselines before searching
for an ambiguous pair with the same readings. -/
def checkDesign (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds)
    (trials : Trials I O V J P W E firstWorlds nextWorlds) : DesignCheck ledger tolerance tests trials :=
  letI := setup.cellAlphabet.labels.decidableEq
  match ledger.checkReplacement tolerance tests with
  | .infeasible excluded => .incompatible excluded
  | .safe reference fits _ holds =>
    .settles reference fits (fun left right leftFits rightFits _ =>
      ⟨fun _ test listed => holds test listed right rightFits,
        fun _ test listed => holds test listed left leftFits⟩)
  | .counterexample test listed bad badFits violates _ =>
    match (safeProblem ledger tolerance tests).solveZeroSupport with
    | .error noneSafe =>
      let excluded : ∀ host, ledger.Fits host → ¬ Safe tolerance tests host := fun host fits safe =>
        noneSafe ⟨(safeProblem ledger tolerance tests).completeLaw host.responseLaw (ledger.full_support _)
          (safeMoments_of_host ledger tolerance tests host fits safe)⟩
      .settles bad badFits (fun left right leftFits rightFits _ =>
        ⟨fun claim => False.elim (excluded left leftFits claim),
          fun claim => False.elim (excluded right rightFits claim)⟩)
    | .ok law =>
      let good : Host setup := Host.ofLaw law.distro
      let valid : ledger.Fits good ∧ Safe tolerance tests good :=
        host_of_safeMoments ledger tolerance tests law.distro law.moments
      checkAgainst (ledger := ledger)
        ⟨good, bad, valid.1, badFits, (fun _ member => False.elim (List.not_mem_nil member)),
          valid.2, test, listed, violates⟩ trials

def DesignCheck.Decides {ledger : Ledger setup firstWorlds nextWorlds} {tolerance : QProb}
    {tests : Tests I O V J P W E firstWorlds nextWorlds} {trials : Trials I O V J P W E firstWorlds nextWorlds} :
    DesignCheck ledger tolerance tests trials → Prop
  | .settles .. => True
  | _ => False

/-- Success is exactly decision identifiability over a nonempty baseline
class. The two negative outcomes identify which requirement failed. -/
theorem checkDesign_decides_iff (ledger : Ledger setup firstWorlds nextWorlds) (tolerance : QProb)
    (tests : Tests I O V J P W E firstWorlds nextWorlds) (trials : Trials I O V J P W E firstWorlds nextWorlds) :
    (checkDesign ledger tolerance tests trials).Decides ↔
      (∃ host, ledger.Fits host) ∧ Settles ledger tolerance tests trials := by
  cases checkDesign ledger tolerance tests trials with
  | incompatible impossible =>
    exact ⟨fun contradiction => False.elim contradiction, fun claims => impossible claims.1⟩
  | settles witness fits settled =>
    exact ⟨fun _ => ⟨⟨witness, fits⟩, settled⟩, fun _ => True.intro⟩
  | ambiguous witness =>
    exact ⟨fun contradiction => False.elim contradiction, fun claims => witness.refutes claims.2⟩

end Thesis.Causality.ReplacementExperimentDesign
