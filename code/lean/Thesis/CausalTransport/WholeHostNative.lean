import Thesis.CausalTransport.WholeHostEvidence

/-!
# Round trips between native populations and whole-class laws

A native host is mapped as a whole joint population. Each old latent unit
is replaced by its deterministic response table together with its signal.
All runs on that unit use the same tagged table. Conversely, a law on the
response cells supplies its own old prior and is replayed with one actual
shared-root SCM, preserving the whole canonical joint law.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros
open FeedForwardSCM PartialAccessSCM CoupledSerialHost HostMacroInstallation SharedResponse

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine : ObservedSignature.{0}}
variable (base : Base fine I O V J U W E firstWorlds nextWorlds)

private theorem equivalent_reading {p q target : QProb} (same : QProb.Equiv p q) :
    QProb.Equiv p target ↔ QProb.Equiv q target :=
  ⟨fun holds => QProb.equiv_trans (QProb.equiv_symm same) holds, QProb.equiv_trans same⟩

def Base.tagCell (source : ExactModel fine) (signal : source.latent.Assignment → V)
    (cell : (base.nativeBaseline source signal).setup.Cell) : base.Cell :=
  (cell.1, tagOf fine source signal cell.2.1, cell.2.2)

def Base.push {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup) : Distro base.Cell :=
  host.law.map (base.tagCell source signal ∘ host.response)

/-- All original per-unit verdicts, including signal-dependent downstream
routing, are preserved by the same map of original response cells. -/
theorem Base.verdict_tagCell {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (run : Run I O V J U W E firstWorlds nextWorlds) (cell : (base.nativeBaseline source signal).setup.Cell) :
    base.verdict run.2 (base.tagCell source signal cell) = (base.nativeBaseline source signal).setup.verdict run cell := by
  rcases run with ⟨phase, test⟩
  cases phase <;> exact base.upstream.verdict_tagOf _ source signal base.downstream test cell.1 cell.2.1 cell.2.2

private theorem Base.unit_verdict {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup)
    (test : Test I O V J U W E firstWorlds nextWorlds) (unit : host.UnitState) :
    host.unitVerdict (.before, test) unit = base.verdict test (base.tagCell source signal (host.response unit)) :=
  (host.read_eq_response (.single (.before, test)) unit).trans
    (base.verdict_tagCell (source := source) (signal := signal) (.before, test) (host.response unit)).symm

theorem Base.beforeFits_iff {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup)
    (entry : IntervalEntry (Test I O V J U W E firstWorlds nextWorlds)) :
    (beforeEntry entry).Fits host.unitVerdict host.law ↔ entry.Fits base.verdict (base.push host) := by
  rcases entry with ⟨id, experiment, bands⟩
  cases experiment with
  | single test =>
    letI := (Alphabet.bool.labels).decidableEq
    apply forall_congr'
    intro outcome
    apply (bands outcome).contains_congr
    refine QProb.equiv_trans (host.law.record.probVal_congr _ _ ?_)
      (QProb.equiv_symm (host.law.map_probVal (base.tagCell source signal ∘ host.response) _))
    intro unit
    exact congrArg (FiniteProbRecord.singletonEvent (show Bool from outcome)) (base.unit_verdict host test unit)
  | paired first second =>
    letI := (Alphabet.bool.labels.product Alphabet.bool.labels).decidableEq
    apply forall_congr'
    intro outcome
    apply (bands outcome).contains_congr
    refine QProb.equiv_trans (host.law.record.probVal_congr _ _ ?_)
      (QProb.equiv_symm (host.law.map_probVal (base.tagCell source signal ∘ host.response) _))
    intro unit
    exact congrArg (FiniteProbRecord.singletonEvent (show Bool × Bool from outcome))
      (Prod.ext (base.unit_verdict host first unit) (base.unit_verdict host second unit))

/-- Read a fine intervention through the host's old marginal. The
latent prior and the tagged response grid assign it the same law. -/
theorem Base.fineEvent {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup)
    (old : host.ReadsLaw (fun unit => (host.response unit).2.1) source.prior)
    (action : HardIntervention fine) (event : Event fine.Assignment) :
    QProb.Equiv ((base.push host).record.probVal (event ∘ base.readFine action))
      (source.interventionalValue action.value event) := by
  refine QProb.equiv_trans (host.law.map_probVal (base.tagCell source signal ∘ host.response) _) ?_
  refine QProb.equiv_trans (host.law.record.probVal_congr _
    (fun unit => event (source.evalUnder action.value (host.response unit).2.1)) ?_) ?_
  · intro unit
    exact congrArg event (eval_responseOf fine source (host.response unit).2.1 action.value)
  · exact QProb.equiv_trans (old (event ∘ source.evalUnder action.value))
      (QProb.equiv_symm (source.interventionalValue_eq action.value event))

/-- The only required marginal premise for this equivalence is the
original model prior. The other native margins and the exact and
bounded evidence are transported in both directions. -/
theorem Base.push_iff {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup)
    (old : host.ReadsLaw (fun unit => (host.response unit).2.1) source.prior) :
    base.Fits (base.push host) ↔ base.FineFits source ∧ (base.nativeLedger source signal).Fits host := by
  have outside : ((base.push host).map Prod.fst).SameLaw base.face.first.outside ↔
      host.ReadsLaw (fun unit => (host.response unit).1) base.face.first.outside.record := by
    apply forall_congr'
    intro event
    exact equivalent_reading (QProb.equiv_trans ((base.push host).map_probVal Prod.fst event)
      (host.law.map_probVal (base.tagCell source signal ∘ host.response) (event ∘ Prod.fst)))
  have downstream : ((base.push host).map (fun cell => cell.2.2)).SameLaw base.downstream.law ↔
      host.ReadsLaw (fun unit => (host.response unit).2.2) base.downstream.law.record := by
    apply forall_congr'
    intro event
    exact equivalent_reading (QProb.equiv_trans ((base.push host).map_probVal (fun cell => cell.2.2) event)
      (host.law.map_probVal (base.tagCell source signal ∘ host.response) (event ∘ fun cell => cell.2.2)))
  have exactFine : (∀ entry ∈ base.ledger.experiments,
      ((base.push host).map (base.readFine entry.action)).SameLaw ⟨entry.law⟩) ↔ base.ledger.Fits source := by
    refine forall_congr' (fun entry => imp_congr_right (fun _ => ?_))
    apply forall_congr'
    intro event
    exact equivalent_reading (QProb.equiv_trans ((base.push host).map_probVal (base.readFine entry.action) event)
      (base.fineEvent host old entry.action event))
  have fineIntervals : (∀ entry ∈ base.fineBands,
      ProbabilityBand.Fits (assignmentLabels fine) (base.readFine entry.action) entry.outcomes (base.push host)) ↔
      ∀ entry ∈ base.fineBands, ProbabilityBand.Fits (assignmentLabels fine) id entry.outcomes
        ⟨source.interventionalDist entry.action.value⟩ := by
    letI := (assignmentLabels fine).decidableEq
    refine forall_congr' (fun entry => imp_congr_right (fun _ => ?_))
    apply forall_congr'
    intro outcome
    exact (entry.outcomes outcome).contains_congr
      (base.fineEvent host old entry.action (FiniteProbRecord.singletonEvent outcome))
  have hostIntervals : (∀ entry ∈ base.evidence, entry.Fits base.verdict (base.push host)) ↔
      ∀ entry ∈ (base.nativeLedger source signal).bands, entry.Fits host.unitVerdict host.law := by
    constructor
    · intro fits entry listed
      obtain ⟨original, member, rfl⟩ := List.mem_map.mp listed
      exact (base.beforeFits_iff host original).mpr (fits original member)
    · intro fits entry listed
      exact (base.beforeFits_iff host entry).mp (fits _ (List.mem_map_of_mem listed))
  constructor
  · intro ⟨outsideFit, downstreamFit, exactFit, fineFit, hostFit⟩
    refine ⟨⟨exactFine.mp exactFit, fineIntervals.mp fineFit⟩, ?_, hostIntervals.mp hostFit⟩
    exact (((base.nativeLedger source signal).exactPart).fits_iff_reads host).mpr
      ⟨outside.mp outsideFit, old, old, downstream.mp downstreamFit,
        fun _ member => False.elim (List.not_mem_nil member)⟩
  · rintro ⟨⟨exactFit, fineFit⟩, marginals, hostFit⟩
    obtain ⟨outsideFit, _, _, downstreamFit, _⟩ :=
      ((base.nativeLedger source signal).exactPart.fits_iff_reads host).mp marginals
    exact ⟨outside.mpr outsideFit, downstream.mpr downstreamFit, exactFine.mpr exactFit,
      fineIntervals.mpr fineFit, hostIntervals.mpr hostFit⟩

theorem Base.push_fits {source : ExactModel fine} {signal : source.latent.Assignment → V}
    (host : Host (base.nativeBaseline source signal).setup) (fineFits : base.FineFits source)
    (nativeFits : (base.nativeLedger source signal).Fits host) : base.Fits (base.push host) := by
  have old := (((base.nativeLedger source signal).exactPart.fits_iff_reads host).mp nativeFits.1).2.1
  exact (base.push_iff host old).mpr ⟨fineFits, nativeFits⟩

def Base.replaySignal (law : Distro base.Cell) : (base.model law).latent.Assignment → V :=
  fun unit => (unpackTagged fine base.upstream.tags.labels unit).2

def Base.replay (law : Distro base.Cell) :
    Host (base.nativeBaseline (base.model law) (base.replaySignal law)).setup :=
  ⟨base.Cell, law, fun cell => (cell.1, packTagged fine base.upstream.tags.labels cell.2.1, cell.2.2)⟩

theorem Base.push_replay (law : Distro base.Cell) : base.push (base.replay law) = law := by
  unfold Base.push
  rw [show base.tagCell (base.model law) (base.replaySignal law) ∘ (base.replay law).response = id from funext (fun cell => by
    rcases cell with ⟨outside, unit, downstream⟩
    change (outside, (responseOf fine (base.model law) (packTagged fine base.upstream.tags.labels unit),
      (unpackTagged fine base.upstream.tags.labels (packTagged fine base.upstream.tags.labels unit)).2), downstream) =
      (outside, unit, downstream)
    unfold Base.model
    rw [taggedModel_responseOf, unpack_packTagged])]
  exact law.map_id

theorem Base.replay_fits (law : Distro base.Cell) (fits : base.Fits law) :
    base.FineFits (base.model law) ∧ (base.nativeLedger (base.model law) (base.replaySignal law)).Fits
      (base.replay law) := by
  have old : (base.replay law).ReadsLaw (fun unit => ((base.replay law).response unit).2.1) (base.model law).prior := by
    intro event
    exact QProb.equiv_symm (QProb.equiv_trans
      ((base.oldPrior law).map_probVal (packTagged fine base.upstream.tags.labels) event)
      (law.map_probVal (fun cell => cell.2.1) (event ∘ packTagged fine base.upstream.tags.labels)))
  exact (base.push_iff (base.replay law) old).mp ((base.push_replay law).symm ▸ fits)

end Thesis.Causality.WholeHost
