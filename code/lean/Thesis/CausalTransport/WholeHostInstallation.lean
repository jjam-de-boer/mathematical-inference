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

def Installation.FixedFits (macro : Distro (TaggedUnit coarse V)) (law : Distro install.Cell) : Prop :=
  install.Fits law ∧ (install.macroPrior law).SameLaw macro

def Installation.fixedProblem (macro : Distro (TaggedUnit coarse V)) : PartialMomentProblem install.Cell :=
  { install.problem with intervals := install.problem.intervals ++
      ProbabilityBand.moments install.port.alphabet.labels install.macroUnit
        (ProbabilityBand.exactBands install.port.alphabet.labels macro.record) }

theorem Installation.fixedMoments_iff (macro : Distro (TaggedUnit coarse V)) (law : Distro install.Cell) :
    (∀ row ∈ (install.fixedProblem macro).intervals, row.LawHolds law) ↔ install.FixedFits macro law := by
  have exactLaw := (ProbabilityBand.moments_iff install.port.alphabet.labels install.macroUnit
    (ProbabilityBand.exactBands install.port.alphabet.labels macro.record) law).trans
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
def Installation.Covers (macro : Distro (TaggedUnit coarse V)) : Prop :=
  ∀ old : Distro base.Cell, base.Fits old →
    ∃ law : Distro install.Cell, install.FixedFits macro law ∧ (install.project law).SameLaw old

def Installation.macroModel (macro : Distro (TaggedUnit coarse V)) : ExactModel coarse :=
  taggedModel coarse install.port.tags.labels macro.record

def Installation.native (old : Distro base.Cell) (macro : Distro (TaggedUnit coarse V)) :
    HostMacroInstallation.Installation
      (base.nativeBaseline (base.model old) (base.replaySignal old)) coarse where
  model := install.macroModel macro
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
theorem Installation.native_verdict (old : Distro base.Cell) (macro : Distro (TaggedUnit coarse V))
    (run : Run I O V J U W E firstWorlds nextWorlds) (cell : install.Cell) :
    (install.native old macro).setup.verdict run cell = install.verdict run cell := by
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
  · let target := install.macroModel macro
    let tags := install.port.tags.labels
    let nativeSignal := fun unit : target.latent.Assignment => (unpackTagged coarse tags unit).2
    have same := install.port.verdict_tagOf _ target nativeSignal base.downstream test cell.1
      (packTagged coarse tags (install.macroUnit cell)) cell.2.2
    have tag : tagOf coarse target nativeSignal (packTagged coarse tags (install.macroUnit cell)) =
        install.macroUnit cell := by
      unfold tagOf nativeSignal target Installation.macroModel tags
      rw [taggedModel_responseOf, unpack_packTagged]
    rw [tag] at same
    exact same.symm

def Installation.replay (old : Distro base.Cell) (macro : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) : Host (install.native old macro).setup := Host.ofLaw law

theorem Installation.replay_change (old : Distro base.Cell) (macro : Distro (TaggedUnit coarse V))
    (law : Distro install.Cell) (test : Test I O V J U W E firstWorlds nextWorlds) :
    SignedRatio.Equiv ((install.replay old macro law).change test)
      (law.rationalExpectation (integerResponse (install.changeResponse test))) := by
  refine SignedRatio.equiv_trans ((install.replay old macro law).change_eq_expectation test) ?_
  simp only [Installation.replay, Host.ofLaw, Host.responseLaw, Distro.map_id]
  apply law.rationalExpectation_congr
  intro cell
  unfold Setup.changeResponse Installation.changeResponse eventResponse integerResponse
  rw [install.native_verdict old macro (.before, test) cell, install.native_verdict old macro (.after, test) cell]
  exact SignedRatio.equiv_refl _

end Thesis.Causality.WholeHost
