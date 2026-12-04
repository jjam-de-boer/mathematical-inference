import Thesis.CausalTransport.WholeHostNative
import Thesis.CausalTransport.LedgerMacroRealization
import Thesis.CausalTransport.CoupledReplacementBounds

/-!
# Installed population laws with free old and macro marginals

One joint response law determines both margins. Before evidence is
pulled back along the map forgetting the macro unit; extra observations
use both native phases on that same unit. The joint rows retain all
constraints on the environment and downstream.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros
open FeedForwardSCM PartialAccessSCM CoupledSerialHost HostMacroInstallation SharedResponse
open ExactExperimentLedger

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}

/-- The declared link can allow many old–new pairs or restrict them to a
specified finite carrier. It only inspects the retained response types. -/
structure Installation (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (coarse : ObservedSignature.{0}) where
  port : Port coarse I O V
  Link : Type
  links : Alphabet Link
  old : Link → TaggedUnit fine V
  new : Link → TaggedUnit coarse V
  evidence : List (IntervalEntry (Run I O V J U W E firstWorlds nextWorlds))
  uniqueIds : (base.evidence.map IntervalEntry.id ++ evidence.map IntervalEntry.id).Nodup

variable (install : Installation base coarse)

abbrev Installation.Cell := E × (install.Link × base.downstream.UnitState)

def Installation.cells : Alphabet install.Cell :=
  ⟨base.face.first.outsideLabels.product (install.links.labels.product base.downstreamUnits.labels),
    (base.outsideDefault, install.links.default, base.downstreamUnits.default)⟩

def Installation.forget (cell : install.Cell) : base.Cell :=
  (cell.1, install.old cell.2.1, cell.2.2)

def Installation.macroUnit (cell : install.Cell) : TaggedUnit coarse V :=
  install.new cell.2.1

def Installation.project (law : Distro install.Cell) : Distro base.Cell := law.map install.forget

def Installation.macroPrior (law : Distro install.Cell) : Distro (TaggedUnit coarse V) :=
  law.map install.macroUnit

/-- This evaluator uses the port's response table and signal tag at a
cell. Its dummy prior is never read by any of the pointwise verdicts. -/
def Port.evaluator (port : Port S I O V) : Component I O V :=
  port.component ⟨⟨[(port.alphabet.default, 1)], 1, by decide, rfl⟩⟩

def Installation.verdict (run : Run I O V J U W E firstWorlds nextWorlds) (cell : install.Cell) : Bool :=
  match run.1 with
  | .before => base.verdict run.2 (install.forget cell)
  | .after => run.2.verdict install.port.evaluator base.downstream cell.1 (install.macroUnit cell) cell.2.2

private def pull (row : MomentInterval A) (f : B → A) : MomentInterval B :=
  ⟨row.response ∘ f, row.lower, row.upper⟩

private theorem pull_iff (row : MomentInterval A) (f : B → A) (law : Distro B) :
    (pull row f).LawHolds law ↔ row.LawHolds (law.map f) := by
  simp only [MomentInterval.LawHolds, MomentInterval.mean, Distro.rationalExpectation_map, pull, Function.comp_def]

/-- Basic admissibility places no fixed marginal on the macro unit.
Fixed-macro checking and synthesis both use this same constraint set. -/
def Installation.Fits (law : Distro install.Cell) : Prop :=
  base.Fits (install.project law) ∧ ∀ entry ∈ install.evidence, entry.Fits install.verdict law

def Installation.moments : List (MomentInterval install.Cell) :=
  base.moments.map (fun row => pull row install.forget) ++ install.evidence.flatMap (fun entry => entry.moments install.verdict)

def Installation.problem : PartialMomentProblem install.Cell := grid install.cells install.moments

theorem Installation.moments_iff (law : Distro install.Cell) :
    (∀ row ∈ install.problem.intervals, row.LawHolds law) ↔ install.Fits law := by
  change (∀ row ∈ install.moments, row.LawHolds law) ↔ install.Fits law
  constructor
  · intro rows
    refine ⟨(base.moments_iff _).mp (fun row listed => (pull_iff row _ law).mp (rows _
      (List.mem_append_left _ (List.mem_map_of_mem listed)))), ?_⟩
    intro entry listed
    exact (entry.moments_iff _ law).mp (fun row generated => rows row
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨entry, listed, generated⟩)))
  · intro ⟨before, after⟩ row listed
    rcases List.mem_append.mp listed with pulled | extra
    · obtain ⟨source, member, rfl⟩ := List.mem_map.mp pulled
      exact (pull_iff source _ law).mpr ((base.moments_iff _).mpr before source member)
    · obtain ⟨entry, member, generated⟩ := List.mem_flatMap.mp extra
      exact (entry.moments_iff _ law).mpr (after entry member) row generated

def Installation.FixedFits (coarseLaw : Distro (TaggedUnit coarse V)) (law : Distro install.Cell) : Prop :=
  install.Fits law ∧ (install.macroPrior law).SameLaw coarseLaw

def Installation.fixedProblem (coarseLaw : Distro (TaggedUnit coarse V)) : PartialMomentProblem install.Cell :=
  let constraints := ProbabilityBand.moments install.port.alphabet.labels install.macroUnit
    (ProbabilityBand.exactBands install.port.alphabet.labels coarseLaw.record)
  { install.problem with intervals := install.problem.intervals ++ constraints }

theorem Installation.fixedMoments_iff (coarseLaw : Distro (TaggedUnit coarse V)) (law : Distro install.Cell) :
    (∀ row ∈ (install.fixedProblem coarseLaw).intervals, row.LawHolds law) ↔ install.FixedFits coarseLaw law := by
  have exactLaw := (ProbabilityBand.moments_iff install.port.alphabet.labels install.macroUnit
    (ProbabilityBand.exactBands install.port.alphabet.labels coarseLaw.record) law).trans
      (ProbabilityBand.exactBands_iff _ _ _ _)
  constructor
  · intro holds
    exact ⟨(install.moments_iff law).mp (fun row listed => holds row (List.mem_append_left _ listed)),
      exactLaw.mp (fun row listed => holds row (List.mem_append_right _ listed))⟩
  · rintro ⟨fits, agrees⟩ row member
    exact (List.mem_append.mp member).elim ((install.moments_iff law).mpr fits row) (exactLaw.mpr agrees row)

def Installation.changeResponse (test : Test I O V J U W E firstWorlds nextWorlds) (cell : install.Cell) : Int :=
  eventResponse (install.verdict (.after, test)) cell - eventResponse (install.verdict (.before, test)) cell

def Installation.safetyMoment (tolerance : QProb) (test : Test I O V J U W E firstWorlds nextWorlds) :
    MomentInterval install.Cell :=
  ⟨install.changeResponse test, SignedRatio.neg tolerance.toSignedRatio, tolerance.toSignedRatio⟩

/-- Coverage preserves the full old response law. The witness may vary
with the law, and the same fixed macro marginal is used in every lift. -/
def Installation.Covers (coarseLaw : Distro (TaggedUnit coarse V)) : Prop :=
  ∀ old : Distro base.Cell, base.Fits old →
    ∃ law : Distro install.Cell, install.FixedFits coarseLaw law ∧ (install.project law).SameLaw old

def Installation.macroModel (coarseLaw : Distro (TaggedUnit coarse V)) : ExactModel coarse :=
  taggedModel coarse install.port.tags.labels coarseLaw.record

def Installation.native (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V)) :
    HostMacroInstallation.Installation
      (base.nativeBaseline (base.model old) (base.replaySignal old)) coarse where
  model := install.macroModel coarseLaw
  signal := fun unit => (unpackTagged coarse install.port.tags.labels unit).2
  setting := install.port.setting
  readout := install.port.readout
  Link := install.Link
  links := install.links
  oldUnit := fun link => packTagged fine base.upstream.tags.labels (install.old link)
  newUnit := fun link => packTagged coarse install.port.tags.labels (install.new link)
  constraints := []
  uniqueIds := List.nodup_nil

/-- The native installation evaluates exactly the same per-cell verdict
as the two tagged response units, including every same-unit paired run. -/
theorem Installation.native_verdict (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (run : Run I O V J U W E firstWorlds nextWorlds) (cell : install.Cell) :
    (install.native old coarseLaw).setup.verdict run cell = install.verdict run cell := by
  rcases run with ⟨phase, test⟩
  cases phase
  · refine (base.verdict_tagCell (source := base.model old) (signal := base.replaySignal old) (.before, test)
      (cell.1, packTagged fine base.upstream.tags.labels (install.old cell.2.1), cell.2.2)).symm.trans ?_
    have tag : tagOf fine (base.model old) (base.replaySignal old)
        (packTagged fine base.upstream.tags.labels (install.old cell.2.1)) = install.old cell.2.1 := by
      unfold tagOf Base.replaySignal Base.model
      rw [taggedModel_responseOf, unpack_packTagged]
    change base.verdict test
      (cell.1, tagOf fine (base.model old) (base.replaySignal old)
        (packTagged fine base.upstream.tags.labels (install.old cell.2.1)), cell.2.2) = _
    rw [tag]
    rfl
  · let target := install.macroModel coarseLaw
    let tags := install.port.tags.labels
    let nativeSignal := fun unit : target.latent.Assignment => (unpackTagged coarse tags unit).2
    have same := install.port.verdict_tagOf install.port.evaluator.law target nativeSignal base.downstream test cell.1
      (packTagged coarse tags (install.macroUnit cell)) cell.2.2
    have tag : tagOf coarse target nativeSignal (packTagged coarse tags (install.macroUnit cell)) =
        install.macroUnit cell := by
      unfold tagOf nativeSignal target Installation.macroModel tags
      rw [taggedModel_responseOf, unpack_packTagged]
    rw [tag] at same
    exact same.symm

def Installation.replay (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) : Host (install.native old coarseLaw).setup := Host.ofLaw law

/-- The native risk change depends on the full declared response law.
The host may have its own exogenous unit space. -/
theorem Installation.native_change (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (host : Host (install.native old coarseLaw).setup) (test : Test I O V J U W E firstWorlds nextWorlds) :
    SignedRatio.Equiv (host.change test)
      (host.responseLaw.rationalExpectation (integerResponse (install.changeResponse test))) := by
  refine SignedRatio.equiv_trans (host.change_eq_expectation test) ?_
  apply host.responseLaw.rationalExpectation_congr
  intro cell
  unfold Setup.changeResponse Installation.changeResponse eventResponse integerResponse
  simp only [install.native_verdict old coarseLaw (.before, test) cell,
    install.native_verdict old coarseLaw (.after, test) cell]
  exact SignedRatio.equiv_refl _

theorem Installation.replay_change (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (test : Test I O V J U W E firstWorlds nextWorlds) :
    SignedRatio.Equiv ((install.replay old coarseLaw law).change test)
      (law.rationalExpectation (integerResponse (install.changeResponse test))) := by
  simpa only [Installation.replay, Host.ofLaw, Host.responseLaw, Distro.map_id] using
    install.native_change old coarseLaw (install.replay old coarseLaw law) test

def Installation.nativeLedger (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V)) :
    IntervalLedger (install.native old coarseLaw).setup firstWorlds nextWorlds :=
  ⟨(install.native old coarseLaw).ledger, base.evidence.map beforeEntry ++ install.evidence, by
    simpa [Installation.native, HostMacroInstallation.Installation.ledger, Base.nativeBaseline,
      List.map_map, Function.comp_def, beforeEntry] using install.uniqueIds⟩

private theorem native_reads (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (entry : IntervalEntry (Run I O V J U W E firstWorlds nextWorlds)) :
    entry.Fits (install.replay old coarseLaw law).unitVerdict law ↔ entry.Fits install.verdict law := by
  apply entry.fits_congr_reading
  intro unit
  refine ((install.replay old coarseLaw law).read_eq_response entry.experiment unit).trans ?_
  cases entry with
  | mk _ experiment _ =>
    cases experiment with
    | single run => exact install.native_verdict old coarseLaw run unit
    | paired first second =>
      exact Prod.ext (install.native_verdict old coarseLaw first unit) (install.native_verdict old coarseLaw second unit)

private theorem before_reads (law : Distro install.Cell)
    (entry : IntervalEntry (Test I O V J U W E firstWorlds nextWorlds)) :
    (beforeEntry entry).Fits install.verdict law ↔ entry.Fits base.verdict (install.project law) := by
  rcases entry with ⟨id, experiment, bands⟩
  cases experiment <;>
    apply forall_congr' <;>
    intro outcome <;>
    exact (bands outcome).contains_congr (QProb.equiv_symm (law.map_probVal install.forget _))

/-- The extension is a native population for the same old and macro
SCMs whose margins and extra evidence were checked. -/
theorem Installation.replay_fits (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (admitted : install.FixedFits coarseLaw law)
    (retained : (install.project law).SameLaw old) :
    (install.nativeLedger old coarseLaw).Fits (install.replay old coarseLaw law) := by
  refine ⟨((install.nativeLedger old coarseLaw).exactPart.fits_iff_reads _).mpr ?_, ?_⟩
  · have oldFit := admitted.1.1
    refine ⟨?_, ?_, ?_, ?_, fun _ listed => False.elim (List.not_mem_nil listed)⟩
    · intro event
      exact QProb.equiv_trans
        (QProb.equiv_symm (law.map_probVal install.forget (event ∘ Prod.fst)))
        (QProb.equiv_trans
          (QProb.equiv_symm ((install.project law).map_probVal Prod.fst event)) (oldFit.1 event))
    · intro event
      let encode := packTagged fine base.upstream.tags.labels
      refine QProb.equiv_trans (QProb.equiv_symm (law.map_probVal install.forget
        (event ∘ encode ∘ fun cell => cell.2.1))) ?_
      refine QProb.equiv_trans (retained (event ∘ encode ∘ fun cell => cell.2.1)) ?_
      exact QProb.equiv_symm (QProb.equiv_trans ((base.oldPrior old).map_probVal encode event)
        (old.map_probVal (fun cell => cell.2.1) (event ∘ encode)))
    · intro event
      let encode := packTagged coarse install.port.tags.labels
      refine QProb.equiv_trans (QProb.equiv_symm (law.map_probVal install.macroUnit (event ∘ encode))) ?_
      exact QProb.equiv_trans (admitted.2 (event ∘ encode))
        (QProb.equiv_symm (coarseLaw.map_probVal encode event))
    · intro event
      exact QProb.equiv_trans (QProb.equiv_symm (law.map_probVal install.forget (event ∘ fun cell => cell.2.2)))
        (QProb.equiv_trans
          (QProb.equiv_symm ((install.project law).map_probVal (fun cell => cell.2.2) event))
          (oldFit.2.1 event))
  · intro entry listed
    apply (native_reads install old coarseLaw law entry).mpr
    rcases List.mem_append.mp listed with before | extra
    · obtain ⟨original, member, rfl⟩ := List.mem_map.mp before
      exact (before_reads install law original).mpr (admitted.1.1.2.2.2.2 original member)
    · exact admitted.1.2 entry extra

/-- Forgetting the new unit commutes with the conversion from any native
host on the declared link to its joint response law. -/
theorem Installation.native_project (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (host : Host (install.native old coarseLaw).setup) :
    (base.push ((install.native old coarseLaw).project host)).SameLaw
      (install.project host.responseLaw) := by
  intro event
  refine QProb.equiv_trans (host.law.map_probVal _ event) ?_
  refine QProb.equiv_trans (host.law.record.probVal_congr _ _ ?_)
    (QProb.equiv_symm (QProb.equiv_trans (host.responseLaw.map_probVal install.forget event)
      (host.law.map_probVal host.response (event ∘ install.forget))))
  intro unit
  apply congrArg event
  let cell := host.response unit
  change (cell.1, tagOf fine (base.model old) (base.replaySignal old)
    (packTagged fine base.upstream.tags.labels (install.old cell.2.1)), cell.2.2) = install.forget cell
  unfold tagOf Base.replaySignal Base.model
  rw [taggedModel_responseOf, unpack_packTagged]
  rfl

theorem Installation.replay_project (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) :
    (base.push ((install.native old coarseLaw).project (install.replay old coarseLaw law))).SameLaw
      (install.project law) := by
  simpa only [Installation.replay, Host.ofLaw, Host.responseLaw, Distro.map_id] using
    install.native_project old coarseLaw (install.replay old coarseLaw law)

/-- A caller's native installation enters the solver class when its
original projection fits the original ledger and its native installation
ledger fits. The carrier contains the actual link label, retaining
structural zeros and tags on both ends. Only distinctions within an
exogenous unit that induce the same declared cell are forgotten. -/
theorem Installation.native_fits (old : Distro base.Cell) (coarseLaw : Distro (TaggedUnit coarse V))
    (host : Host (install.native old coarseLaw).setup)
    (original : base.Fits (install.project host.responseLaw))
    (admitted : (install.nativeLedger old coarseLaw).Fits host) :
    install.FixedFits coarseLaw host.responseLaw := by
  refine ⟨⟨original, ?_⟩, ?_⟩
  · intro entry listed
    have reads := admitted.2 entry (List.mem_append_right _ listed)
    apply (entry.fits_congr_reading (install.native old coarseLaw).setup.verdict install.verdict
      host.responseLaw ?_).mp ((entry.fits_host_iff host).mp reads)
    intro cell
    rcases entry with ⟨id, experiment, bands⟩
    cases experiment with
    | single run => exact install.native_verdict old coarseLaw run cell
    | paired first second =>
      simp only [Experiment.read, install.native_verdict old coarseLaw first cell,
        install.native_verdict old coarseLaw second cell]
  · intro event
    let encode := packTagged coarse install.port.tags.labels
    let decode := unpackTagged coarse install.port.tags.labels
    have native := (((install.nativeLedger old coarseLaw).exactPart.fits_iff_reads host).mp admitted.1).2.2.1
    refine QProb.equiv_trans (host.responseLaw.map_probVal install.macroUnit event) ?_
    refine QProb.equiv_trans (host.law.map_probVal host.response (event ∘ install.macroUnit)) ?_
    refine QProb.equiv_trans (host.law.record.probVal_congr _
      (fun unit => event (decode (encode (install.macroUnit (host.response unit))))) ?_) ?_
    · intro unit
      exact congrArg event (unpack_packTagged coarse install.port.tags.labels _).symm
    · exact QProb.equiv_trans (native (event ∘ decode)) (QProb.equiv_trans
        (coarseLaw.map_probVal encode (event ∘ decode)) (coarseLaw.record.probVal_congr _ _
          (fun unit => congrArg event (unpack_packTagged coarse install.port.tags.labels unit))))

end Thesis.Causality.WholeHost
