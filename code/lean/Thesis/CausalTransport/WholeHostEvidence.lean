import Thesis.Causality.TaggedResponseModel
import Thesis.CausalTransport.HostMacroInstallation
import Thesis.CausalTransport.ExactExperimentLedger
import Thesis.CausalTransport.CoupledIntervalLedger
import Thesis.Probability.FiniteRecordDefaults

/-!
# Host evidence without a fixed fine prior

The old latent law is a marginal of the unknown host population. All fine
experiments constrain that same marginal, so compatible vectors range
over the ledger's entire class of rational tagged response laws.
The environment and downstream stay as joint coordinates throughout.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros
open FeedForwardSCM PartialAccessSCM CoupledSerialHost HostMacroInstallation
open SharedResponse

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine : ObservedSignature.{0}}

/-- Complete response cells are kept even when their masses are zero. -/
def grid (alphabet : Alphabet A) (moments : List (MomentInterval A)) : PartialMomentProblem A :=
  letI := alphabet.labels.decidableEq
  ⟨deduplicate alphabet.labels.enumeration, alphabet.default,
    List.length_pos_of_mem ((mem_deduplicate _ _).mpr (alphabet.labels.enumeration_complete alphabet.default)),
    deduplicate_nodup _, moments⟩

theorem grid_support (alphabet : Alphabet A) (moments : List (MomentInterval A)) (law : Distro A) :
    law.AlmostSurely (fun cell => cell ∈ (grid alphabet moments).cells) := by
  letI := alphabet.labels.decidableEq
  intro atom _ _
  exact (mem_deduplicate _ _).mpr (alphabet.labels.enumeration_complete atom.1)

/-- The host can inspect the finite tag and the output of a declared
setting. Its component is independent of the choice of response-law masses. -/
structure Port (S : ObservedSignature.{0}) (I O V : Type) where
  setting : I → HardIntervention S
  readout : S.Assignment → O
  tags : Alphabet V

def Port.alphabet (port : Port S I O V) : Alphabet (TaggedUnit S V) :=
  ⟨taggedWitness S port.tags.labels, (defaultTable S, port.tags.default)⟩

def Port.component (port : Port S I O V) (prior : Distro (TaggedUnit S V)) : Component I O V :=
  ⟨TaggedUnit S V, prior, Prod.snd, fun unit input => port.readout (eval S (port.setting input).value unit.1)⟩

def Port.native (port : Port S I O V) (source : ExactModel S)
    (signal : source.latent.Assignment → V) : Component I O V :=
  Component.ofModel source signal port.setting port.readout

theorem Port.evaluate_tagOf (port : Port S I O V) (prior : Distro (TaggedUnit S V))
    (source : ExactModel S) (signal : source.latent.Assignment → V) (unit : source.latent.Assignment) (input : I) :
    (port.component prior).evaluate (tagOf S source signal unit) input =
      (port.native source signal).evaluate unit input :=
  congrArg port.readout (eval_responseOf S source unit (port.setting input).value)

/-- The same pointwise equality applies even when downstream routing
reads the entire upstream transcript of this unit. -/
theorem Port.verdict_tagOf (port : Port S I O V) (prior : Distro (TaggedUnit S V)) (source : ExactModel S)
    (signal : source.latent.Assignment → V) (downstream : Component J U W)
    (test : Test I O V J U W E firstWorlds nextWorlds) (outside : E)
    (unit : source.latent.Assignment) (nextUnit : downstream.UnitState) :
    test.verdict (port.component prior) downstream outside (tagOf S source signal unit) nextUnit =
      test.verdict (port.native source signal) downstream outside unit nextUnit := by
  let visible := signal unit
  let nextVisible := downstream.signal nextUnit
  let plan := test.firstRoute visible nextVisible outside
  have sameTranscript :
      (port.component prior).transcript (tagOf S source signal unit) plan =
        (port.native source signal).transcript unit plan :=
    funext (fun i => port.evaluate_tagOf prior source signal unit (plan i))
  exact congrArg (fun first =>
    test.test visible nextVisible outside first
      (downstream.transcript nextUnit (test.nextRoute visible nextVisible outside first))) sameTranscript

private def phaseBefore : Experiment A → Experiment (Phase × A)
  | .single run => .single (.before, run)
  | .paired first second => .paired (.before, first) (.before, second)

def beforeEntry (entry : IntervalEntry A) : IntervalEntry (Phase × A) where
  id := entry.id
  experiment := phaseBefore entry.experiment
  bands := by cases entry with | mk _ experiment bands => cases experiment <;> exact bands

/-- An interval on a fine interventional outcome can coexist with exact
fine observations. It uses the same marginal in the whole-class set. -/
structure FineBand (S : ObservedSignature.{0}) where
  action : HardIntervention S
  outcomes : S.Assignment → ProbabilityBand

def assignmentLabels (S : ObservedSignature.{0}) : FiniteWitness S.Assignment :=
  FiniteProduct.finiteWitness S.count S.Value S.valueEnumeration S.value_complete S.valueDecidableEq

structure Base (fine : ObservedSignature.{0}) (I O V J U W E : Type) (firstWorlds nextWorlds : Nat) where
  ledger : ExactExperimentLedger.Ledger fine
  fineBands : List (FineBand fine) := []
  face : SerialInterface I O V J U W E
  upstream : Port fine I O V
  downstream : Component J U W
  downstreamUnits : Alphabet downstream.UnitState
  outsideDefault : E
  evidence : List (IntervalEntry (Test I O V J U W E firstWorlds nextWorlds))
  uniqueIds : (evidence.map IntervalEntry.id).Nodup

variable (base : Base fine I O V J U W E firstWorlds nextWorlds)

abbrev Base.Cell := E × (TaggedUnit fine V × base.downstream.UnitState)

def Base.cells : Alphabet base.Cell :=
  ⟨base.face.first.outsideLabels.product (base.upstream.alphabet.labels.product base.downstreamUnits.labels),
    (base.outsideDefault, base.upstream.alphabet.default, base.downstreamUnits.default)⟩

def Base.oldPrior (law : Distro base.Cell) : Distro (TaggedUnit fine V) := law.map (fun x => x.2.1)

/-- Use the very prior induced by this host population to reconstruct
the fine model. No latent distribution is selected from an external list. -/
def Base.model (law : Distro base.Cell) : ExactModel fine :=
  taggedModel fine base.upstream.tags.labels (base.oldPrior law).record

def Base.nativeBaseline (source : ExactModel fine) (signal : source.latent.Assignment → V) :
    Baseline I O V J U W E firstWorlds nextWorlds where
  face := base.face
  original := base.upstream.native source signal
  downstream := base.downstream
  originalUnits := ⟨FiniteProduct.finiteWitness source.latent.count source.latent.Value source.latent.valueEnumeration
    source.latent.value_complete source.latent.valueDecidableEq, fun i => (source.factor i).firstLabel⟩
  downstreamUnits := base.downstreamUnits
  outsideDefault := base.outsideDefault
  evidence := []
  uniqueIds := List.nodup_nil

def Base.nativeLedger (source : ExactModel fine) (signal : source.latent.Assignment → V) :
    IntervalLedger (base.nativeBaseline source signal).setup firstWorlds nextWorlds :=
  ⟨(base.nativeBaseline source signal).ledger, base.evidence.map beforeEntry,
    by simpa [Baseline.ledger, Base.nativeBaseline, List.map_map, Function.comp_def, beforeEntry] using
      base.uniqueIds⟩

/-- No calculation asks for a distribution before the joint masses
are known. The fixed component here supplies pointwise host execution. -/
private def Base.evaluator : Component I O V :=
  base.upstream.component ⟨⟨[(base.upstream.alphabet.default, 1)], 1, by decide, rfl⟩⟩

def Base.verdict (test : Test I O V J U W E firstWorlds nextWorlds) (cell : base.Cell) : Bool :=
  test.verdict base.evaluator base.downstream cell.1 cell.2.1 cell.2.2

def Base.readFine (action : HardIntervention fine) (cell : base.Cell) : fine.Assignment :=
  eval fine action.value cell.2.1.1

def Base.FineFits (source : ExactModel fine) : Prop :=
  base.ledger.Fits source ∧ ∀ entry ∈ base.fineBands,
    ProbabilityBand.Fits (assignmentLabels fine) id entry.outcomes ⟨source.interventionalDist entry.action.value⟩

def Base.Fits (law : Distro base.Cell) : Prop :=
  (law.map Prod.fst).SameLaw base.face.first.outside ∧
  (law.map (fun cell => cell.2.2)).SameLaw base.downstream.law ∧
  (∀ entry ∈ base.ledger.experiments, (law.map (base.readFine entry.action)).SameLaw ⟨entry.law⟩) ∧
  (∀ entry ∈ base.fineBands, ProbabilityBand.Fits (assignmentLabels fine) (base.readFine entry.action)
    entry.outcomes law) ∧
  ∀ entry ∈ base.evidence, entry.Fits base.verdict law

private def exactMoments (labels : FiniteWitness B) (read : A → B) (law : FiniteProbRecord B) :
    List (MomentInterval A) :=
  ProbabilityBand.moments labels read (ProbabilityBand.exactBands labels law)

private theorem exactMoments_iff (labels : FiniteWitness B) (read : A → B) (record : FiniteProbRecord B)
    (law : Distro A) :
    (∀ row ∈ exactMoments labels read record, row.LawHolds law) ↔ (law.map read).SameLaw ⟨record⟩ :=
  (ProbabilityBand.moments_iff _ _ _ _).trans (ProbabilityBand.exactBands_iff _ _ _ _)

private theorem allAppend (left right : List (MomentInterval A)) (law : Distro A) :
    (∀ row ∈ left ++ right, row.LawHolds law) ↔
      (∀ row ∈ left, row.LawHolds law) ∧ (∀ row ∈ right, row.LawHolds law) :=
  ⟨fun holds => ⟨fun row mem => holds row (List.mem_append_left _ mem), fun row mem => holds row (List.mem_append_right _ mem)⟩,
    fun ⟨leftFit, rightFit⟩ row mem => (List.mem_append.mp mem).elim (leftFit row) (rightFit row)⟩

private theorem allFlatMap (entries : List B) (rows : B → List (MomentInterval A)) (law : Distro A) :
    (∀ row ∈ entries.flatMap rows, row.LawHolds law) ↔
      ∀ entry ∈ entries, ∀ row ∈ rows entry, row.LawHolds law := by
  constructor
  · intro holds entry listed row generated
    exact holds row (List.mem_flatMap.mpr ⟨entry, listed, generated⟩)
  · intro holds row member
    obtain ⟨entry, listed, generated⟩ := List.mem_flatMap.mp member
    exact holds entry listed row generated

def Base.moments : List (MomentInterval base.Cell) :=
  exactMoments base.face.first.outsideLabels Prod.fst base.face.first.outside.record ++
    (exactMoments base.downstreamUnits.labels (fun cell => cell.2.2) base.downstream.law.record ++
    (base.ledger.experiments.flatMap (fun entry => exactMoments (assignmentLabels fine)
      (base.readFine entry.action) entry.law) ++
    (base.fineBands.flatMap (fun entry => ProbabilityBand.moments (assignmentLabels fine)
      (base.readFine entry.action) entry.outcomes) ++ base.evidence.flatMap (fun entry => entry.moments base.verdict))))

def Base.problem : PartialMomentProblem base.Cell :=
  grid base.cells base.moments

theorem Base.moments_iff (law : Distro base.Cell) :
    (∀ row ∈ base.problem.intervals, row.LawHolds law) ↔ base.Fits law := by
  change (∀ row ∈ base.moments, row.LawHolds law) ↔ base.Fits law
  unfold Base.moments Base.Fits
  simp only [allAppend, allFlatMap, exactMoments_iff, ProbabilityBand.moments_iff, IntervalEntry.moments_iff]

end Thesis.Causality.WholeHost
