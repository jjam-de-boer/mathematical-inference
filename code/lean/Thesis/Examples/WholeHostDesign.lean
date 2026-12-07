import Thesis.CausalTransport.WholeHostDesignSampling
import Thesis.CausalTransport.WholeHostDesignPrecision
import Thesis.Examples.SampledReplacementVerdict
import Thesis.Examples.WholeHostSynthesis

/-!
The output and exposed tag each have a fair marginal. The link retains
both values on each unit. A common macro therefore needs one tagged
joint law of the fair output and tag. Its native agreement test is
unchanged on every installed unit.
-/

namespace Thesis.Examples.WholeHostDesign

open Probability Probability.Distros Causality WholeHost CoupledSerialHost SharedResponse
open CausalAbstractionSynthesis FeedForwardSCM ReplacementExperimentDesign SignedRatio
open Thesis.Examples.WholeHostSynthesis (fine coarse agreement protocol)

def outputBit : Test Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  ⟨fun _ _ _ _ => false, fun _ _ _ _ _ => false, fun _ _ _ first _ => first 0⟩

def tagBit : Test Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  ⟨fun _ _ _ _ => false, fun _ _ _ _ _ => false, fun tag _ _ _ _ => tag⟩

def original : Base fine Bool Bool Bool Bool Bool Bool Unit 1 1 :=
  { Thesis.Examples.WholeHostSynthesis.original none with
    evidence := [⟨2, .single tagBit, fun _ => ProbabilityBand.exact ⟨1, 2, by decide⟩⟩]
    uniqueIds := by decide }

private def oldCell (bit tag : Bool) : TaggedUnit fine Bool :=
  let link : Fin 6 := ⟨(if bit then 2 else 0) + (if tag then 1 else 0), by cases bit <;> cases tag <;> decide⟩
  (Thesis.Examples.WholeHostSynthesis.install none).old link

def installed : Installation original coarse where
  port := (Thesis.Examples.WholeHostSynthesis.install none).port
  Link := Bool × Bool
  links := ⟨Alphabet.bool.labels.product Alphabet.bool.labels, (false, false)⟩
  old link := oldCell link.1 link.2
  new link := ((fun _ _ => link.1), link.2)
  evidence := []
  uniqueIds := by decide

def marginals : ObservationDesign installed :=
  ⟨[⟨3, .single outputBit⟩, ⟨4, .single tagBit⟩], by decide, 2⟩

def pairTrial : BeforeTrial (BeforeRun Bool Bool Bool Bool Bool Bool Unit 1 1) :=
  ⟨5, .paired outputBit tagBit⟩

def paired : ObservationDesign installed :=
  ⟨[pairTrial], by decide, 3⟩

private def pairRead : original.Cell → Bool × Bool := pairTrial.experiment.read original.verdict

private def decodeOld (value : Bool × Bool) : original.Cell := ((), oldCell value.1 value.2, ())

private def root : Fin fine.count := ⟨0, by decide⟩

private theorem oldCode (bit tag : Bool) :
    oldCell bit tag = ((fun child _ => Fin.cases (motive := fine.Value) bit (fun _ => ()) child), tag) := by
  cases bit <;> cases tag <;> rfl

private theorem pair_recovers_old (cell : original.Cell) : decodeOld (pairRead cell) = cell := by
  rcases cell with ⟨⟨⟩, ⟨table, tag⟩, ⟨⟩⟩
  let bit := evalNode fine (HardIntervention.empty fine).value table root
  have pair : pairRead ((), (table, tag), ()) = (bit, tag) := rfl
  rw [pair]
  unfold decodeOld
  rw [oldCode]
  apply congrArg (fun t : Table fine => (((), (t, tag), ()) : original.Cell))
  funext child
  refine Fin.cases ?_ (fun other => ?_) child
  · funext row
    change bit = table root row
    have cardinality : (parentWitness fine root).card = 1 := by decide
    have unique (first second : Fin (parentWitness fine root).card) : first = second := by
      apply Fin.ext
      have a := first.isLt
      have b := second.isLt
      omega
    unfold bit
    rw [evalNode]
    change table root _ = table root row
    exact congrArg (table root) (unique _ row)
  · funext row
    cases table other.succ row
    rfl

/-- In this fixture, the joint categories give the full old response
law, including its zero cells. Separate marginal categories do not have
an inverse readout map. -/
theorem paired_identifies (reference candidate : Distro original.Cell)
    (fits : (paired.exactEvidence reference).original.Fits candidate) : candidate.SameLaw reference := by
  let more := paired.exactEvidence reference
  have member : ObservationDesign.measuredEntry (base := original) reference pairTrial ∈ more.entries := List.mem_cons_self ..
  have built := ((more.original_iff candidate).mp fits).2 _ member
  have same : (candidate.map pairRead).SameLaw (reference.map pairRead) :=
    (ProbabilityBand.exactBands_iff pairTrial.experiment.labels pairRead (reference.map pairRead).record candidate).mp built
  intro event
  have restore : (fun cell => (event ∘ decodeOld) (pairRead cell)) = event :=
    funext (fun cell => congrArg event (pair_recovers_old cell))
  have left := candidate.map_probVal pairRead (event ∘ decodeOld)
  have right := reference.map_probVal pairRead (event ∘ decodeOld)
  rw [restore] at left right
  exact QProb.equiv_trans (QProb.equiv_symm left) (QProb.equiv_trans (same _) right)

def population (same : Bool) : Distro original.Cell := Thesis.Examples.WholeHostSynthesis.reference same

private instance (row : MomentInterval A) (law : Distro A) : Decidable (row.LawHolds law) := by
  unfold MomentInterval.LawHolds
  infer_instance

theorem population_fits (same : Bool) : original.Fits (population same) := by
  apply (original.moments_iff _).mp
  cases same <;> decide +kernel

theorem same_marginals (same : Bool) : (marginals.exactEvidence (population true)).original.Fits (population same) := by
  apply (marginals.exactEvidence_iff _ _).mpr
  refine ⟨population_fits same, ?_⟩
  cases same <;> decide +kernel

private def macroAgreement : Event (TaggedUnit coarse Bool) := fun unit =>
  unit.2 == installed.port.readout (eval coarse (HardIntervention.empty coarse).value unit.1)

private theorem agreement_preserved (law : Distro installed.Cell) :
    QProb.Equiv ((installed.macroPrior law).record.probVal macroAgreement)
      ((installed.project law).record.probVal (original.verdict agreement)) := by
  apply QProb.equiv_trans (law.map_probVal installed.macroUnit macroAgreement)
  apply QProb.equiv_trans _ (QProb.equiv_symm (law.map_probVal installed.forget (original.verdict agreement)))
  apply law.record.probVal_congr
  intro cell
  rcases cell with ⟨⟨⟩, ⟨bit, tag⟩, ⟨⟩⟩
  cases bit <;> cases tag <;> decide +kernel

theorem marginal_native_failure (target : Distro (TaggedUnit coarse Bool)) :
    ¬ marginals.NativeQualifies protocol .zero [agreement] (population true) target := by
  intro qualified
  have transfers (same : Bool) : QProb.Equiv (target.record.probVal macroAgreement)
      ((population same).record.probVal (original.verdict agreement)) := by
    obtain ⟨q, fits, keeps⟩ := qualified.2.1 (population same) (same_marginals same)
    exact QProb.equiv_trans (QProb.equiv_symm (fits.2 macroAgreement))
      (QProb.equiv_trans (agreement_preserved q) (keeps _))
  exact (by decide +kernel : ¬ QProb.Equiv ((population true).record.probVal (original.verdict agreement))
      ((population false).record.probVal (original.verdict agreement)))
    (QProb.equiv_trans (QProb.equiv_symm (transfers true)) (transfers false))

private def ship (cell : original.Cell) : installed.Cell := ((), pairRead cell, ())

private theorem ship_preserves (law : Distro original.Cell) : installed.project (law.map ship) = law := by
  unfold Installation.project
  rw [Distro.map_comp]
  have restores : (fun cell => installed.forget (ship cell)) = id := funext pair_recovers_old
  rw [restores, Distro.map_id]

def taggedMacro (law : Distro original.Cell) : Distro (TaggedUnit coarse Bool) := installed.macroPrior (law.map ship)

private theorem macroMap (old other : Distro original.Cell) (same : old.SameLaw other) :
    (taggedMacro old).SameLaw (taggedMacro other) := by
  intro event
  exact QProb.equiv_trans (old.map_comp_probVal ship installed.macroUnit event)
    (QProb.equiv_trans (same _) (QProb.equiv_symm (other.map_comp_probVal ship installed.macroUnit event)))

private theorem comparison_means_observation (comparison : HardIntervention fine × HardIntervention coarse)
    (listed : comparison ∈ protocol.comparisons) :
    comparison = (.empty fine, .empty coarse) := by
  have maps := (protocol.comparison_iff comparison.1 comparison.2).mp listed
  change (if comparison.1 = .empty fine then some (.empty coarse) else none) = some comparison.2 at maps
  split at maps
  · rename_i fineEmpty
    exact Prod.ext fineEmpty (Option.some.inj maps).symm
  · contradiction

private theorem retained_output (law : Distro original.Cell) :
    ObservationDesign.Matches installed protocol (taggedMacro law) law := by
  intro comparison listed event
  have observed := comparison_means_observation comparison listed
  rcases comparison with ⟨source, target⟩
  have sourceEmpty : source = .empty fine := congrArg Prod.fst observed
  have targetEmpty : target = .empty coarse := congrArg Prod.snd observed
  subst source
  subst target
  let read := fun unit : TaggedUnit coarse Bool => event (eval coarse (HardIntervention.empty coarse).value unit.1)
  have generated := taggedModel_interventionalValue coarse installed.port.tags.labels (taggedMacro law).record
    (HardIntervention.empty coarse).value event
  have retain : ∀ cell : original.Cell,
      eval coarse (HardIntervention.empty coarse).value (installed.macroUnit (ship cell)).1 =
        original.coarseRead protocol (.empty fine) cell := by
    intro cell
    rw [← pair_recovers_old cell]
    rcases pairRead cell with ⟨bit, tag⟩
    funext child
    have only : child = (⟨0, by decide⟩ : Fin coarse.count) := by
      apply Fin.ext
      have small : child.val < 1 := child.isLt
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    rw [only]
    cases bit <;> cases tag <;> decide +kernel
  exact QProb.equiv_trans generated (QProb.equiv_trans (law.map_comp_probVal ship installed.macroUnit read)
    (QProb.equiv_trans (law.record.probVal_congr _ _ (fun cell => congrArg event (retain cell)))
      (QProb.equiv_symm (law.map_probVal (original.coarseRead protocol (.empty fine)) event))))

/-- The old and new hosts agree on each link, independently of the
weights or how that population was reconstructed. -/
private theorem zero_risk (old : Distro original.Cell) (new : Distro (TaggedUnit coarse Bool))
    (q : Distro installed.Cell) : Safe .zero [agreement] (installed.replay old new q) := by
  intro test listed
  cases List.mem_singleton.mp listed
  apply (installed.safety_iff_native old new q .zero agreement).mp
  have unchanged : installed.changeResponse agreement = fun _ => 0 := by
    funext cell
    rcases cell with ⟨⟨⟩, ⟨bit, tag⟩, ⟨⟩⟩
    cases bit <;> cases tag <;> decide +kernel
  have mean : Equiv ((installed.safetyMoment .zero agreement).mean q) zero := by
    change Equiv (q.rationalExpectation (integerResponse (installed.changeResponse agreement))) zero
    rw [unchanged]
    exact q.rationalExpectation_constant _
  exact ⟨(le_congr (equiv_refl _) mean).mpr (by decide), (le_congr mean (equiv_refl _)).mpr (by decide)⟩

theorem paired_native_works (reference : Distro original.Cell) :
    paired.NativeQualifies protocol .zero [agreement] reference (taggedMacro reference) := by
  let measured := paired.exactEvidence reference
  refine ⟨?_, ?_, fun q _ => zero_risk (installed.project q) (taggedMacro reference) q⟩
  · intro old fits comparison listed event
    exact QProb.equiv_trans (retained_output reference comparison listed event)
      (QProb.equiv_trans (reference.map_probVal (original.coarseRead protocol comparison.1) event)
        (QProb.equiv_trans (QProb.equiv_symm (paired_identifies reference old fits _))
          (QProb.equiv_symm (old.map_probVal (original.coarseRead protocol comparison.1) event))))
  · intro old fits
    let q := old.map ship
    have keeps : installed.project q = old := ship_preserves old
    refine ⟨q, ⟨⟨?_, fun _ listed => False.elim (List.not_mem_nil listed)⟩,
      macroMap old reference (paired_identifies reference old fits)⟩, ?_⟩
    · change measured.original.Fits (installed.project q)
      rw [keeps]
      exact fits
    · change (installed.project q).SameLaw old
      rw [keeps]
      exact Distro.SameLaw.refl _

private def marginalFailure : ObservationDesign.Obstruction protocol .zero [agreement] marginals where
  answer := marginals.exactReading (population true)
  attained :=
    let solver := marginals.linear protocol .zero [agreement]
    (solver.attainable_iff _).mpr ⟨original.masses (population true), original.masses_fit _ (population_fits true),
      marginals.readingRows_exact (population true)⟩
  noMacro point works := by
    obtain ⟨target, native⟩ := (marginals.exists_native_iff protocol .zero [agreement] _ (population true)
      (fun _ => equiv_refl _)).mp ⟨point, works⟩
    exact marginal_native_failure target native

theorem paired_decides : paired.Deciding protocol .zero [agreement] := by
  intro answer attained
  let observed := paired.realizes protocol .zero [agreement] answer attained
  exact (paired.exists_native_iff protocol .zero [agreement] answer observed.val observed.property.2).mpr
    ⟨taggedMacro observed.val, paired_native_works observed.val⟩

/-- A precise diagonal reading from the original experiment. The
synthesizer consumes this checked attainable answer and produces a macro
with an executable lift and a native host-safety certificate. -/
def diagonalMacro :=
  let law := population true
  let solver := paired.linear protocol .zero [agreement]
  paired.chooseAt protocol .zero [agreement] paired_decides (by decide) (by decide)
    (paired.exactReading law) ((solver.attainable_iff _).mpr ⟨original.masses law,
      original.masses_fit law (population_fits true), paired.readingRows_exact law⟩)

def selection := ObservationDesign.select protocol .zero [agreement] [marginals, paired]

def marginalOnly := ObservationDesign.select protocol .zero [agreement] [marginals]

def leastCost : Option Nat :=
  match selection with
  | .leastCost chosen .. => some chosen.cost
  | _ => none

def obstruction : Bool :=
  match marginalOnly with
  | .noDesign _ => true
  | _ => false

/-- The native fixture also checks the menu algorithm's result by its
certificates, avoiding a large symbolic expansion during compilation. -/
theorem paired_least : leastCost = some 3 := by
  unfold leastCost
  cases selection with
  | invalid excludes => exact False.elim (excludes (by decide))
  | incompatiblePorts excludes => exact False.elim (excludes (by decide))
  | empty excludes => exact False.elim (excludes ⟨population true, population_fits true⟩)
  | noDesign excludes => exact False.elim ((excludes paired (by simp)).excludes paired_decides)
  | leastCost chosen listed qualifies _ _ _ =>
    rcases List.mem_cons.mp listed with first | latter
    · subst chosen
      exact False.elim (marginalFailure.excludes qualifies)
    · have onlyPaired := List.mem_singleton.mp latter
      subst chosen
      rfl

theorem marginals_insufficient : obstruction = true := by
  unfold obstruction
  cases marginalOnly with
  | invalid excludes => exact False.elim (excludes (by decide))
  | incompatiblePorts excludes => exact False.elim (excludes (by decide))
  | empty excludes => exact False.elim (excludes ⟨population true, population_fits true⟩)
  | noDesign _ => rfl
  | leastCost chosen listed qualifies _ _ _ =>
    cases List.mem_singleton.mp listed
    exact False.elim (marginalFailure.excludes qualifies)

private def missingAction : Protocol fine coarse :=
  { protocol with required := [.empty coarse, (HardIntervention.empty coarse).set ⟨0, by decide⟩ false] }

private def mismatched : Installation original coarse :=
  { installed with port := { installed.port with readout := fun state => !(installed.port.readout state) } }

private def mismatchedDesign : ObservationDesign mismatched := ⟨paired.trials, paired.unique, paired.cost⟩

#guard match paired.check missingAction .zero [agreement] with
  | .invalid _ => true
  | _ => false
#guard match ObservationDesign.select missingAction .zero [agreement] [paired] with
  | .invalid _ => true
  | _ => false
#guard match mismatchedDesign.check protocol .zero [agreement] with
  | .incompatiblePorts _ => true
  | _ => false
#guard match ObservationDesign.select protocol .zero [agreement] [mismatchedDesign] with
  | .incompatiblePorts _ => true
  | _ => false

/-- The successful exact design uses one paired cohort. The four counts
produce four intervals, with no collapse to separate marginal reports. -/
def pooledReport : ObservationDesign.Reports paired.trials :=
  .cons Thesis.Examples.SampledReplacementVerdict.plan.design
    [((false, false), 10000), ((false, true), 10000), ((true, false), 10000), ((true, true), 10000)] .nil

def sampleBased := paired.synthesizeFromReports protocol .zero [agreement] pooledReport

#guard (paired.checkedEvidence pooledReport).isSome

private def pairedStudy := paired.sampleTrial pairTrial (by simp [paired])
  Thesis.Examples.SampledReplacementVerdict.plan.design

private def balancedCounts : pairedStudy.plan.CountReport := ⟨fun _ => 10000, by decide⟩

def balancedEvidence : BeforeEvidence installed := pairedStudy.evidence balancedCounts

/-- Both fair marginals survive the paired confidence bands. The two
laws assign agreement mass 22/40 and 18/40 respectively. -/
def shiftedPopulation (diagonalHigh : Bool) : Distro original.Cell :=
  let diagonal := if diagonalHigh then 11 else 9
  let cross := if diagonalHigh then 9 else 11
  ⟨⟨[(decodeOld (false, false), diagonal), (decodeOld (false, true), cross),
      (decodeOld (true, false), cross), (decodeOld (true, true), diagonal)],
    40, by decide, by cases diagonalHigh <;> decide⟩⟩

theorem shifted_fits (diagonalHigh : Bool) : balancedEvidence.original.Fits (shiftedPopulation diagonalHigh) := by
  apply (balancedEvidence.original.moments_iff _).mp
  cases diagonalHigh <;> decide +kernel

/-- The two compatible populations impose different exact macro
margins. Coverage alone is impossible at these bands. -/
theorem balanced_bands_no_cover (target : Distro (TaggedUnit coarse Bool)) :
    ¬ balancedEvidence.condition.Covers target := by
  intro covers
  have transfers (diagonalHigh : Bool) : QProb.Equiv (target.record.probVal macroAgreement)
      ((shiftedPopulation diagonalHigh).record.probVal (original.verdict agreement)) := by
    obtain ⟨q, fits, keeps⟩ := covers (shiftedPopulation diagonalHigh) (shifted_fits diagonalHigh)
    exact QProb.equiv_trans (QProb.equiv_symm (fits.2 macroAgreement))
      (QProb.equiv_trans (agreement_preserved q) (keeps _))
  exact (by decide +kernel : ¬ QProb.Equiv ((shiftedPopulation true).record.probVal (original.verdict agreement))
      ((shiftedPopulation false).record.probVal (original.verdict agreement)))
      (QProb.equiv_trans (QProb.equiv_symm (transfers true)) (transfers false))

/-- Even with a valid joint report, the band leaves incompatible
demands on the common macro margin. Exact synthesis returns the native
no-common-macro certificate. -/
def balancedBand :=
  paired.synthesizeBand protocol .zero [agreement] (fun _ => ⟨1, 4, by decide⟩) ⟨1, 20, by decide⟩

#guard match balancedBand with
  | .checked _ _ (.impossible ..) => true
  | _ => false

end Thesis.Examples.WholeHostDesign
