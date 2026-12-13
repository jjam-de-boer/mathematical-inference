import Thesis.CausalTransport.WholeHostDesignCertificate
import Thesis.Probability.Distros.RationalHostReportReduction
import Thesis.Probability.FiniteProbabilityPolynomial

/-!
# Precision for declared native trials

Each single or paired trial contributes one categorical simplex.
Their product contains all rational empirical reports, including those
that violate the exact population constraints between trials.
-/

namespace Thesis.Causality.WholeHost.ObservationDesign

open Probability Probability.Distros RationalLinear SignedRatio
open CoupledSerialHost ReplacementExperimentDesign CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}
variable {install : Installation base coarse} (design : ObservationDesign install)

private abbrev Trial (_base : Base fine I O V J U W E firstWorlds nextWorlds) :=
  BeforeTrial (BeforeRun I O V J U W E firstWorlds nextWorlds)

private def events (base : Base fine I O V J U W E firstWorlds nextWorlds) (trials : List (Trial base)) :
    List (Event base.Cell) :=
  trials.flatMap (fun trial => readout (base := base) trial)

private theorem events_cons_length (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (trial : Trial base) (rest : List (Trial base)) :
    (readout (base := base) trial).length + (events base rest).length = (events base (trial :: rest)).length := by
  simp [events, List.flatMap_cons]

private def centerRows (base : Base fine I O V J U W E firstWorlds nextWorlds) :
    (trials : List (Trial base)) → List (Inequality (events base trials).length)
  | [] => []
  | trial :: rest =>
    let first := (readout (base := base) trial).length
    let later := (events base rest).length
    events_cons_length base trial rest ▸
      ((simplexRows first).map (Inequality.leftBlock later) ++ (centerRows base rest).map (Inequality.rightBlock first))

private def vectorOf (labels : List A) (mass : A → SignedRatio) (i : Fin labels.length) : SignedRatio :=
  mass labels[i.val]

private theorem cast_rows {a b : Nat} (size : a = b) (rows : List (Inequality a)) (point : Fin b → SignedRatio) :
    Satisfies (size ▸ rows : List (Inequality b)) point ↔ Satisfies rows (fun i => point (Fin.cast size i)) := by
  cases size
  rfl

private theorem leftRows (rows : List (Inequality a)) (x : Fin a → SignedRatio) (y : Fin b → SignedRatio)
    (fits : Satisfies rows x) :
    Satisfies (rows.map (Inequality.leftBlock b)) (Fin.addCases x y) := by
  intro row listed
  obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
  have eval := source.leftBlock_iff b (Fin.addCases x y)
  simp only [Fin.addCases_left] at eval
  exact eval.mpr (fits source member)

private theorem append_vector (first rest : List A) (all : List A) (contents : first ++ rest = all)
    (mass : A → SignedRatio) (size : first.length + rest.length = all.length) :
    (fun i => vectorOf all mass (Fin.cast size i)) =
      Fin.addCases (vectorOf first mass) (vectorOf rest mass) := by
  subst all
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.addCases_left, vectorOf, Fin.val_cast, Fin.val_castAdd]
    rw [List.getElem_append_left j.isLt]
  · simp only [Fin.addCases_right, vectorOf, Fin.val_cast, Fin.val_natAdd]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp

private theorem probabilityBlock (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (old : Distro base.Cell) (trial : Trial base) :
    Simplex (vectorOf (readout (base := base) trial) (fun event => (old.record.probVal event).toSignedRatio)) := by
  let alphabet := trial.experiment.labels
  letI := alphabet.decidableEq
  let applied := trial.experiment.read base.verdict
  let mapped := (old.map applied).record
  let f := fun event => (old.record.probVal event).toSignedRatio
  let reads := readout (base := base) trial
  have distinct : alphabet.enumeration.Nodup := by
    apply List.pairwise_map.mpr
    apply (finRange_nodup alphabet.card).imp
    intro a b different same
    apply different
    simpa only [alphabet.encode_decode] using congrArg alphabet.encode same
  have all : FiniteProbRecord.membershipEvent alphabet.enumeration = topEvent := by
    funext label
    exact decide_eq_true (alphabet.enumeration_complete label)
  have total := mapped.probVal_membership_equiv_listSum alphabet.enumeration distinct
  rw [all] at total
  have sums : QProb.Equiv (QProb.listSum (reads.map old.record.probVal)) QProb.one := by
    have whole : QProb.Equiv (mapped.probVal topEvent) QProb.one := by
      simp [FiniteProbRecord.probVal, FiniteProbRecord.eventMass_top, mapped.total_mass, QProb.Equiv, QProb.one]
    refine QProb.equiv_trans ?_ (QProb.equiv_trans (QProb.equiv_symm total) whole)
    change QProb.Equiv (QProb.listSum ((alphabet.enumeration.map _).map _)) _
    rw [List.map_map]
    exact QProb.listSum_map_congr _ _ _ (fun label => QProb.equiv_symm
      (old.map_probVal applied (FiniteProbRecord.singletonEvent label)))
  have enumerated : (List.finRange reads.length).map (vectorOf reads f) = reads.map f := by
    rw [List.finRange, List.map_ofFn]
    change List.ofFn (f ∘ fun i : Fin reads.length => reads[i.val]) = reads.map f
    rw [← List.map_ofFn]
    simp only [List.ofFn_getElem]
  refine ⟨fun _ => Int.natCast_nonneg _, equiv_trans (dot_sum _ _ _) ?_⟩
  refine equiv_trans (listSum_map_congr (List.finRange reads.length) _ (vectorOf reads f)
    (fun i => one_scaleInt (vectorOf reads f i))) ?_
  rw [enumerated]
  have embedded := QProb.toSignedRatio_congr sums
  rw [QProb.toSignedRatio_listSum, QProb.toSignedRatio_one, List.map_map] at embedded
  exact embedded

private theorem centerRows_exact (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (old : Distro base.Cell) (trials : List (Trial base)) :
    Satisfies (centerRows base trials) (vectorOf (events base trials) (fun event => (old.record.probVal event).toSignedRatio)) := by
  induction trials with
  | nil => exact fun _ mem => False.elim (List.not_mem_nil mem)
  | cons trial rest ih =>
    let f := fun event => (old.record.probVal event).toSignedRatio
    let first := readout (base := base) trial
    let later := events base rest
    have contents : first ++ later = events base (trial :: rest) := by simp [events, first, later, List.flatMap_cons]
    change Satisfies (events_cons_length base trial rest ▸ _) (vectorOf (events base (trial :: rest)) f)
    apply (cast_rows _ _ _).mpr
    rw [append_vector first later _ contents f (events_cons_length base trial rest)]
    apply (HostDesignProblem.appendRows_iff _ _ _).mpr
    have firstFits : Satisfies (simplexRows first.length) (vectorOf first f) :=
      (satisfies_simplex_iff _ _).mpr (probabilityBlock base old trial)
    exact ⟨leftRows _ _ _ firstFits, (HostDesignProblem.rightRows_iff _ _ _).mpr ih⟩

/-- Use the native readout order to tie each categorical normalizer
to exactly the cells of that trial. -/
def precision (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    HostPrecisionProblem design.readings.length (candidateProblem install).cells.length
      base.problem.cells.length install.problem.cells.length :=
  ⟨design.linear protocol tolerance tests, centerRows base design.trials⟩

theorem exactReading_center (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (old : Distro base.Cell) :
    Satisfies (design.precision protocol tolerance tests).centerRows (design.exactReading old) := by
  change Satisfies (centerRows base design.trials) _
  have reading : design.exactReading old = vectorOf (events base design.trials)
      (fun event => (old.record.probVal event).toSignedRatio) := by
    funext i
    unfold exactReading vectorOf
    rw [← List.getElem_eq_getD (h := i.isLt)]
    rfl
  rw [reading]
  exact centerRows_exact base old design.trials

theorem precision_zero (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) :
    (design.precision protocol tolerance tests).Passes zero ↔ design.Deciding protocol tolerance tests := by
  let task := design.precision protocol tolerance tests
  have domain (answer : design.Answer) (attains : task.host.compiled.attainable.Holds answer) :
      Satisfies task.centerRows answer := by
    let ref := design.realizes protocol tolerance tests answer attains
    have actual := design.exactReading_center protocol tolerance tests ref.val
    intro row listed
    exact (le_congr (dot_congr _ row.coefficients _ _ ref.property.2) (equiv_refl _)).mpr (actual row listed)
  refine (task.passes_zero domain).trans ⟨?_, ?_⟩
  · intro works reading attainable
    obtain ⟨target, qualifies⟩ := works reading attainable
    exact ⟨target, (task.host.qualifies_iff _ _).mp qualifies⟩
  · intro works reading attainable
    obtain ⟨target, serves⟩ := works reading attainable
    exact ⟨target, (task.host.qualifies_iff _ _).mpr serves⟩

/-- In the single-trial case the report coordinates are exactly that
experiment's categorical alphabet. This also covers a paired trial,
whose labels are ordered pairs. -/
def singleCategory (trial : Trial base) (single : design.trials = [trial])
    (i : Fin design.readings.length) : trial.experiment.Outcome :=
  trial.experiment.labels.enumeration[i.val]'(by
    have bound := i.isLt
    simpa [readings, single, readout] using bound)

theorem singleCategory_complete (trial : Trial base) (single : design.trials = [trial])
    (label : trial.experiment.Outcome) : ∃ i, design.singleCategory trial single i = label := by
  obtain ⟨i, bound, reads⟩ := List.getElem_of_mem (trial.experiment.labels.enumeration_complete label)
  let index : Fin design.readings.length := ⟨i, by simpa [readings, single, readout] using bound⟩
  exact ⟨index, reads⟩

theorem singleCategory_readout (trial : Trial base) (single : design.trials = [trial])
    (i : Fin design.readings.length) :
    design.readings.getD i.val (fun _ => false) =
      letI := trial.experiment.labels.decidableEq
      FiniteProbRecord.singletonEvent (design.singleCategory trial single i) ∘ trial.experiment.read base.verdict := by
  have contents : design.readings = readout (base := base) trial := by simp [readings, single]
  rw [← List.getElem_eq_getD (h := i.isLt), List.getElem_of_eq contents]
  unfold readout singleCategory
  rw [List.getElem_map]

theorem singleCenter_fits (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (trial : Trial base) (single : design.trials = [trial])
    (mass : trial.experiment.Outcome → QProb)
    (normalized : QProb.Equiv (QProb.listSum (trial.experiment.labels.enumeration.map mass)) QProb.one) :
    Satisfies (design.precision protocol tolerance tests).centerRows
      (fun i => (mass (design.singleCategory trial single i)).toSignedRatio) := by
  let labels := trial.experiment.labels.enumeration
  let center : Fin design.readings.length → SignedRatio := fun i =>
    (mass (design.singleCategory trial single i)).toSignedRatio
  let values := vectorOf labels (fun a => (mass a).toSignedRatio)
  change Satisfies (centerRows base design.trials) center
  have size : labels.length = design.readings.length := by simp [labels, readings, single, readout]
  have enumerated : (List.finRange labels.length).map values = labels.map (fun a => (mass a).toSignedRatio) := by
    rw [List.finRange, List.map_ofFn]
    change List.ofFn ((fun a => (mass a).toSignedRatio) ∘ fun i : Fin labels.length => labels[i.val]) = _
    rw [← List.map_ofFn]
    simp only [List.ofFn_getElem]
  have simplex : Simplex values := by
    refine ⟨fun _ => Int.natCast_nonneg _, equiv_trans (dot_sum _ _ _) ?_⟩
    refine equiv_trans (listSum_map_congr (List.finRange labels.length) _ values
      (fun i => one_scaleInt (values i))) ?_
    rw [enumerated]
    have embedded := QProb.toSignedRatio_congr normalized
    rw [QProb.toSignedRatio_listSum, QProb.toSignedRatio_one, List.map_map] at embedded
    exact embedded
  have transport (other : List (Trial base)) (equal : other = design.trials) :
      centerRows base design.trials = (congrArg (fun ts => (events base ts).length) equal) ▸ centerRows base other := by
    cases equal
    rfl
  let lengthEq : (events base [trial]).length = design.readings.length :=
    congrArg (fun ts => (events base ts).length) single.symm
  rw [transport [trial] single.symm, cast_rows]
  change Satisfies (centerRows base (trial :: [])) (fun i => center (Fin.cast lengthEq i))
  unfold centerRows
  rw [cast_rows]
  apply (HostDesignProblem.appendRows_iff _ _ _).mpr
  refine ⟨?_, fun _ mem => False.elim (List.not_mem_nil mem)⟩
  intro row listed
  obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
  apply (source.leftBlock_iff _ _).mpr
  refine (satisfies_simplex_iff _ _).mpr ?_ source member
  have sameSize : labels.length = (readout (base := base) trial).length := by simp [labels, readout]
  let block := fun i : Fin (readout (base := base) trial).length =>
    center (Fin.cast lengthEq (Fin.cast (events_cons_length base trial []) (i.castAdd (events base []).length)))
  change Simplex block
  have same : (fun i => block (Fin.cast sameSize i)) = values := by
    funext i
    rfl
  have transportSimplex {n m : Nat} (equal : n = m) (p : Fin m → SignedRatio) :
      Simplex (fun i => p (Fin.cast equal i)) → Simplex p := by
    cases equal
    exact id
  exact transportSimplex sameSize block (same.symm ▸ simplex)

inductive PrecisionCheck (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) where
  | invalid (refutes : ¬ protocol.Valid)
  | incompatiblePorts (refutes : ¬ install.PortsAgree protocol)
  | verified (valid : protocol.Valid) (ports : install.PortsAgree protocol)
      (threshold : (design.precision protocol tolerance tests).Threshold)

private def checkPrecisionUsing (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (search : Unit → (design.precision protocol tolerance tests).Threshold) :
    design.PrecisionCheck protocol tolerance tests :=
  if valid : protocol.Valid then
    if ports : install.PortsAgree protocol then
      .verified valid ports (search ())
    else .incompatiblePorts ports
  else .invalid valid

/-- Check the intervention and port contract before using the eager
reference precision search. -/
def checkPrecision (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) : design.PrecisionCheck protocol tolerance tests :=
  design.checkPrecisionUsing protocol tolerance tests (fun _ =>
    (design.precision protocol tolerance tests).threshold)

/-- The native alternative checks the same intervention and port
contract before using on-demand report coverage. -/
def checkPrecisionLazy (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) : design.PrecisionCheck protocol tolerance tests :=
  design.checkPrecisionUsing protocol tolerance tests (fun _ =>
    (design.precision protocol tolerance tests).lazyThreshold)

/-- Use the lazy solver on a certified smaller design and transport
every outcome back to the full design. The native protocol and port
checks still run before the smaller search. -/
def checkPrecisionReduced (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (smaller : ObservationDesign install)
    (reduction : HostPrecisionProblem.ReportReduction
      (design.precision protocol tolerance tests) (smaller.precision protocol tolerance tests)) :
    design.PrecisionCheck protocol tolerance tests :=
  design.checkPrecisionUsing protocol tolerance tests (fun _ =>
    reduction.threshold (smaller.precision protocol tolerance tests).lazyThreshold)

/-- The native ledger adapter uses the same class as the band check.
The supplied row equivalence can come from checked cohort counts. -/
def chooseBand (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds)
    (valid : protocol.Valid) (ports : install.PortsAgree protocol)
    (radius : SignedRatio) (center : design.Answer) (more : BeforeEvidence install)
    (reading : ∀ old, more.original.Fits old ↔ Satisfies base.problem.rows (base.masses old) ∧
      (design.linear protocol tolerance tests).InBand center (fun _ => radius) (base.masses old))
    (passes : (design.precision protocol tolerance tests).Passes radius)
    (domain : Satisfies (design.precision protocol tolerance tests).centerRows center)
    (evidence : ∃ old, more.original.Fits old) :
    SuccessfulSynthesis protocol tolerance tests more := by
  let host := design.linear protocol tolerance tests
  let observes := host.InBand center (fun _ => radius)
  have fits : ∃ point, Satisfies host.original point ∧ observes point := by
    obtain ⟨old, native⟩ := evidence
    exact ⟨base.masses old, (reading old).mp native⟩
  have congruent (p p' : Fin base.problem.cells.length → SignedRatio)
      (same : ∀ i, Equiv (p i) (p' i)) (band : observes p) : observes p' := by
    intro i
    have eval := dot_congr _ (host.readings i) _ _ same
    exact ⟨(le_congr eval (equiv_refl _)).mp (band i).1,
      (le_congr (neg_congr eval) (equiv_refl _)).mp (band i).2⟩
  have found := (design.exists_nativeOn_iff protocol tolerance tests more observes reading congruent).mp
    (passes center domain fits)
  exact chooseOn protocol tolerance tests more valid ports evidence found

private theorem value_le_sum (values : List SignedRatio) (nonnegative : ∀ x ∈ values, Nonnegative x)
    {value : SignedRatio} (listed : value ∈ values) : LE value (listSum values) := by
  have total : ∀ xs : List SignedRatio, (∀ x ∈ xs, Nonnegative x) → Nonnegative (listSum xs) := by
    intro xs
    induction xs with
    | nil => exact fun _ => by decide
    | cons x rest ih =>
      intro supported
      exact nonnegative_add (supported x (List.mem_cons_self ..))
        (ih (fun y mem => supported y (List.mem_cons_of_mem _ mem)))
  induction values with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons x rest ih =>
    have tail (y : SignedRatio) (mem : y ∈ rest) := nonnegative y (List.mem_cons_of_mem _ mem)
    rcases List.mem_cons.mp listed with rfl | inTail
    · exact le_add_of_nonnegative _ _ (total rest tail)
    · exact le_trans (ih tail inTail)
        ((le_congr (equiv_refl _) (add_comm _ _)).mp
          (le_add_of_nonnegative _ _ (nonnegative x (List.mem_cons_self ..))))

private theorem center_bounds (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (trials : List (Trial base)) (center : Fin (events base trials).length → SignedRatio)
    (domain : Satisfies (centerRows base trials) center) (i : Fin (events base trials).length) :
    LE zero (center i) ∧ LE (center i) one := by
  induction trials with
  | nil => exact Fin.elim0 i
  | cons trial rest ih =>
    let splitCenter := fun j => center (Fin.cast (events_cons_length base trial rest) j)
    let first := fun j => splitCenter (Fin.castAdd (events base rest).length j)
    let later := fun j => splitCenter (Fin.natAdd (readout (base := base) trial).length j)
    have fits := (cast_rows (events_cons_length base trial rest) _ center).mp domain
    obtain ⟨left, right⟩ := (HostDesignProblem.appendRows_iff _ _ _).mp fits
    have simplex : Simplex first := (satisfies_simplex_iff _ _).mp (fun row mem =>
      (row.leftBlock_iff _ splitCenter).mp (left _ (List.mem_map_of_mem mem)))
    have tailFits : Satisfies (centerRows base rest) later := fun row mem =>
      (row.rightBlock_iff _ splitCenter).mp (right _ (List.mem_map_of_mem mem))
    have pair (j : Fin ((readout (base := base) trial).length + (events base rest).length)) :
        LE zero (splitCenter j) ∧ LE (splitCenter j) one := by
      refine Fin.addCases (fun k => ?_) (fun k => ih later tailFits k) j
      refine ⟨(zero_le_iff_nonnegative _).mpr (simplex.1 k), ?_⟩
      exact (le_congr (equiv_refl _) (simplex_sum first simplex)).mp
        (value_le_sum _ (fun value mem => by
          obtain ⟨index, _, rfl⟩ := List.mem_map.mp mem
          exact simplex.1 index) (List.mem_map_of_mem (List.mem_finRange k)))
    exact pair (Fin.cast (events_cons_length base trial rest).symm i)

private def categoryIndex (trial : Trial base) (label : trial.experiment.Outcome) :
    Fin (readout (base := base) trial).length :=
  Fin.cast (by simp [readout, FiniteWitness.enumeration]) (trial.experiment.labels.encode label)

private theorem categoryIndex_reads (trial : Trial base) (label : trial.experiment.Outcome) :
    (readout (base := base) trial)[(categoryIndex trial label).val] =
      letI := trial.experiment.labels.decidableEq
      FiniteProbRecord.singletonEvent label ∘ trial.experiment.read base.verdict := by
  simp [readout, categoryIndex, FiniteWitness.enumeration, trial.experiment.labels.decode_encode]

private theorem categoryIndex_surjective (trial : Trial base) (i : Fin (readout (base := base) trial).length) :
    ∃ label, categoryIndex trial label = i := by
  let j : Fin trial.experiment.labels.card := Fin.cast (by simp [readout, FiniteWitness.enumeration]) i
  exact ⟨trial.experiment.labels.decode j, Fin.ext (by
    simp [categoryIndex, j, trial.experiment.labels.encode_decode])⟩

private def trialBand (trial : Trial base) (radius : SignedRatio) (nonnegative : LE zero radius)
    (center : Fin (readout (base := base) trial).length → SignedRatio)
    (bounds : ∀ i, LE zero (center i) ∧ LE (center i) one) :
    IntervalEntry (BeforeRun I O V J U W E firstWorlds nextWorlds) :=
  ⟨trial.id, trial.experiment, fun label =>
    let i := categoryIndex trial label
    ProbabilityBand.symmetric (center i) radius (bounds i).1 (bounds i).2 nonnegative⟩

private def bandEntries (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (radius : SignedRatio) (nonnegative : LE zero radius) :
    (trials : List (Trial base)) → (center : Fin (events base trials).length → SignedRatio) →
    (∀ i, LE zero (center i) ∧ LE (center i) one) →
    List (IntervalEntry (BeforeRun I O V J U W E firstWorlds nextWorlds))
  | [], _, _ => []
  | trial :: rest, center, bounds =>
    let index := Fin.cast (events_cons_length base trial rest)
    let left := fun i => index (i.castAdd (events base rest).length)
    let right := fun i => index (i.natAdd (readout (base := base) trial).length)
    trialBand trial radius nonnegative (center ∘ left) (fun i => bounds (left i)) ::
      bandEntries base radius nonnegative rest (center ∘ right) (fun i => bounds (right i))

private theorem bandEntries_ids (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (radius : SignedRatio) (nonnegative : LE zero radius) (trials : List (Trial base))
    (center : Fin (events base trials).length → SignedRatio)
    (bounds : ∀ i, LE zero (center i) ∧ LE (center i) one) :
    (bandEntries base radius nonnegative trials center bounds).map IntervalEntry.id = trials.map BeforeTrial.id := by
  induction trials with
  | nil => rfl
  | cons trial rest ih => rw [bandEntries, List.map_cons, ih, List.map_cons]; rfl

private def CategoryBand (radius center value : SignedRatio) : Prop :=
  LE value (add center radius) ∧ LE (neg value) (add (neg center) radius)

private theorem trialBand_iff (trial : Trial base) (radius : SignedRatio) (nonnegative : LE zero radius)
    (center : Fin (readout (base := base) trial).length → SignedRatio)
    (bounds : ∀ i, LE zero (center i) ∧ LE (center i) one) (old : Distro base.Cell) :
    (trialBand trial radius nonnegative center bounds).Fits base.verdict old ↔
      ∀ i, CategoryBand radius (center i)
        (vectorOf (readout (base := base) trial) (fun event => (old.record.probVal event).toSignedRatio) i) := by
  letI := trial.experiment.labels.decidableEq
  have category (label : trial.experiment.Outcome) :=
    ProbabilityBand.symmetric_contains (center (categoryIndex trial label)) radius
      (bounds _).1 (bounds _).2 nonnegative
      (old.record.probVal ((readout (base := base) trial)[(categoryIndex trial label).val]))
      (old.record.probVal_le_one _)
  constructor
  · intro admits i
    obtain ⟨label, rfl⟩ := categoryIndex_surjective trial i
    apply (category label).mp
    rw [categoryIndex_reads]
    exact admits label
  · intro admits label
    have fits := (category label).mpr (admits (categoryIndex trial label))
    rw [categoryIndex_reads] at fits
    exact fits

private theorem categoryBand_append (radius : SignedRatio) (center : Fin (n + m) → SignedRatio)
    (first : Fin n → SignedRatio) (later : Fin m → SignedRatio) :
    (∀ i, CategoryBand radius (center i) (Fin.addCases first later i)) ↔
      (∀ i, CategoryBand radius (center (i.castAdd m)) (first i)) ∧
      (∀ i, CategoryBand radius (center (i.natAdd n)) (later i)) := by
  constructor
  · intro fits
    exact ⟨fun i => by simpa only [Fin.addCases_left] using fits (i.castAdd m),
      fun i => by simpa only [Fin.addCases_right] using fits (i.natAdd n)⟩
  · rintro ⟨left, right⟩ i
    have index : (∃ j : Fin n, j.castAdd m = i) ∨ (∃ j : Fin m, j.natAdd n = i) :=
      Fin.addCases (motive := fun k => (∃ j : Fin n, j.castAdd m = k) ∨ (∃ j : Fin m, j.natAdd n = k))
        (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i
    rcases index with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [Fin.addCases_left]
      exact left j
    · rw [Fin.addCases_right]
      exact right j

private theorem bandEntries_iff (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (radius : SignedRatio) (nonnegative : LE zero radius) (trials : List (Trial base))
    (center : Fin (events base trials).length → SignedRatio)
    (bounds : ∀ i, LE zero (center i) ∧ LE (center i) one) (old : Distro base.Cell) :
    (∀ entry ∈ bandEntries base radius nonnegative trials center bounds, entry.Fits base.verdict old) ↔
      ∀ i, CategoryBand radius (center i)
        (vectorOf (events base trials) (fun event => (old.record.probVal event).toSignedRatio) i) := by
  induction trials with
  | nil => exact ⟨fun _ i => Fin.elim0 i,
      fun _ _ mem => False.elim (List.not_mem_nil mem)⟩
  | cons trial rest ih =>
    let first := readout (base := base) trial
    let later := events base rest
    let width := events_cons_length base trial rest
    let mass := fun event => (old.record.probVal event).toSignedRatio
    have joined : (fun i => vectorOf (events base (trial :: rest)) mass (Fin.cast width i)) =
        Fin.addCases (vectorOf first mass) (vectorOf later mass) :=
      append_vector first later _ (by simp [events, first, later]) mass width
    rw [bandEntries, List.forall_mem_cons, trialBand_iff, ih]
    refine (categoryBand_append radius (fun j => center (Fin.cast width j))
      (vectorOf first mass) (vectorOf later mass)).symm.trans ?_
    constructor
    · intro all i
      have atIndex := all (Fin.cast width.symm i)
      rw [← congrFun joined (Fin.cast width.symm i)] at atIndex
      exact atIndex
    · intro all i
      rw [← congrFun joined i]
      exact all (Fin.cast width i)

/-- Generate one interval ledger entry per trial in native category order.
A paired trial contributes its joint categories to the same entry. -/
def bandEvidence (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (center : design.Answer) (radius : SignedRatio)
    (domain : Satisfies (design.precision protocol tolerance tests).centerRows center) (width : LE zero radius) :
    BeforeEvidence install where
  entries := bandEntries base radius width design.trials center (center_bounds base design.trials center domain)
  unique := by
    rw [List.map_append, bandEntries_ids]
    exact design.unique

theorem bandEvidence_readings (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (center : design.Answer) (radius : SignedRatio)
    (domain : Satisfies (design.precision protocol tolerance tests).centerRows center) (width : LE zero radius)
    (old : Distro base.Cell) :
    (∀ entry ∈ (design.bandEvidence protocol tolerance tests center radius domain width).entries,
      entry.Fits base.verdict old) ↔
      (design.linear protocol tolerance tests).InBand center (fun _ => radius) (base.masses old) := by
  refine (bandEntries_iff base radius width design.trials center _ old).trans ?_
  apply forall_congr'
  intro i
  have reads := design.readingRows_exact old i
  have within : i.val < design.readings.length := i.isLt
  rw [exactReading, ← List.getElem_eq_getD (h := within)] at reads
  exact and_congr (le_congr reads (equiv_refl _)) (le_congr (neg_congr reads) (equiv_refl _))

theorem bandEvidence_original (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (center : design.Answer) (radius : SignedRatio)
    (domain : Satisfies (design.precision protocol tolerance tests).centerRows center) (width : LE zero radius)
    (old : Distro base.Cell) :
    (design.bandEvidence protocol tolerance tests center radius domain width).original.Fits old ↔
      Satisfies base.problem.rows (base.masses old) ∧
        (design.linear protocol tolerance tests).InBand center (fun _ => radius) (base.masses old) := by
  refine (BeforeEvidence.original_iff _ _).trans (and_congr ?_ (design.bandEvidence_readings _ _ _ _ _ _ _ _))
  exact ⟨base.masses_fit old, fun fits =>
    (design.exactEvidence_iff old old).mp
      ((design.sees_exact protocol tolerance tests (design.exactReading old) old old (fun _ => equiv_refl _)).mpr
        ⟨fits, design.readingRows_exact old⟩) |>.1⟩

theorem bandEvidence_installed (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (center : design.Answer) (radius : SignedRatio)
    (domain : Satisfies (design.precision protocol tolerance tests).centerRows center) (width : LE zero radius)
    (target : Distro (SharedResponse.TaggedUnit coarse V)) (joint : Distro install.Cell) :
    (design.bandEvidence protocol tolerance tests center radius domain width).condition.FixedFits target joint ↔
      install.FixedFits target joint ∧ (design.linear protocol tolerance tests).InBand center (fun _ => radius)
        (base.masses (install.project joint)) :=
  (BeforeEvidence.installation_iff _ _ _).trans
    (and_congr Iff.rfl (design.bandEvidence_readings _ _ _ _ _ _ _ _))

inductive BandCheck (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (center : design.Answer) (radius : SignedRatio) where
  | invalidProtocol (refutes : ¬ protocol.Valid)
  | incompatiblePorts (refutes : ¬ install.PortsAgree protocol)
  | invalidRadius (refutes : ¬ HostPrecisionProblem.Radius radius)
  | invalidCenter (refutes : ¬ Satisfies (design.precision protocol tolerance tests).centerRows center)
  | checked (domain : Satisfies (design.precision protocol tolerance tests).centerRows center)
      (width : HostPrecisionProblem.Radius radius)
      (result : MacroCheck (design.bandEvidence protocol tolerance tests center radius domain width.1).condition
        protocol tolerance tests)

/-- Validate a report, generate its native ledger, and solve the whole
conditioned class. The native result distinguishes incompatible evidence,
retained disagreement or impossibility, and a certified macro with its lift. -/
def synthesizeBand (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) (center : design.Answer) (radius : SignedRatio) :
    design.BandCheck protocol tolerance tests center radius :=
  if valid : protocol.Valid then
    if ports : install.PortsAgree protocol then
      if width : LE zero radius ∧ LE radius one then
        if domain : Satisfies (design.precision protocol tolerance tests).centerRows center then
          .checked domain width
            ((design.bandEvidence protocol tolerance tests center radius domain width.1).condition.synthesize
              protocol tolerance tests)
        else .invalidCenter domain
      else .invalidRadius width
    else .incompatiblePorts ports
  else .invalidProtocol valid

end Thesis.Causality.WholeHost.ObservationDesign
