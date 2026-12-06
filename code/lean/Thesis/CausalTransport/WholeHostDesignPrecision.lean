import Thesis.CausalTransport.WholeHostDesignCertificate
import Thesis.Probability.Distros.RationalHostThreshold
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

/-- The native entry point checks the intervention and port contract
before looking for any certified precision guarantee. -/
def checkPrecision (protocol : Protocol fine coarse) (tolerance : QProb)
    (tests : Tests I O V J U W E firstWorlds nextWorlds) : design.PrecisionCheck protocol tolerance tests :=
  if valid : protocol.Valid then
    if ports : install.PortsAgree protocol then
      .verified valid ports (design.precision protocol tolerance tests).threshold
    else .incompatiblePorts ports
  else .invalid valid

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

end Thesis.Causality.WholeHost.ObservationDesign
