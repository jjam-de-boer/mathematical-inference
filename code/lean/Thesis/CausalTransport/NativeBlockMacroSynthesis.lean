import Thesis.CausalTransport.NativeBlockCatalogue
import Thesis.CausalTransport.NativeMacroRealization

/-!
One target SCM must reproduce every observable block law of every
evidence-compatible fine population. A declared fine readout translates
one fine response table to the shared menu alphabet. The macro side uses
the native settings and readouts on the requested signature and permits
one arbitrary finite shared root. The fine-side uncertainty is the
rational polytope specified by the supplied moment intervals.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

variable {A : Type u} {S : ObservedSignature.{0}} {actions outcomes : Nat}

structure BlockLedger (A : Type u) (S : ObservedSignature.{0}) (actions outcomes : Nat) where
  evidence : PartialMomentProblem A
  fineRead : A → Responses actions outcomes
  macroMenu : Menu S actions outcomes
  depth : Nat

namespace BlockLedger

variable (ledger : BlockLedger A S actions outcomes)

def admits (μ : Distro A) : Prop :=
  μ.AlmostSurely (fun a => a ∈ ledger.evidence.cells) ∧
    ∀ row ∈ ledger.evidence.intervals, row.LawHolds μ

/-- A native ledger may supply fine response tables and a different
setting and readout on each side, with the same observable action labels. -/
def ofNative {fine : ObservedSignature.{0}}
    (evidence : PartialMomentProblem (SharedResponse.Table fine))
    (fineSetting : Fin actions → HardIntervention fine)
    (fineReadout : Fin actions → fine.Assignment → Fin outcomes)
    (macroMenu : Menu S actions outcomes) (depth : Nat) :
    BlockLedger (SharedResponse.Table fine) S actions outcomes :=
  ⟨evidence, fun unit a => fineReadout a (SharedResponse.eval fine (fineSetting a).value unit),
    macroMenu, depth⟩

def macroRead (unit : SharedResponse.Table S) : Responses actions outcomes :=
  fun a => ledger.macroMenu.readout a (SharedResponse.eval S (ledger.macroMenu.setting a).value unit)

def cylinders : List (Readings actions outcomes) :=
  observableReadings ledger.macroMenu.reuse outcomes ledger.depth

def fineEvent (reading : Readings actions outcomes) : Event A :=
  fun a => readsAs reading (ledger.fineRead a)

def macroEvent (reading : Readings actions outcomes) : Event (SharedResponse.Table S) :=
  fun a => readsAs reading (ledger.macroRead a)

def fineMass (μ : Distro A) (reading : Readings actions outcomes) : QProb :=
  μ.record.probVal (ledger.fineEvent reading)

theorem fineMass_eq (μ : Distro A) (reading : Readings actions outcomes) :
    QProb.Equiv (blockMass (μ.map ledger.fineRead) reading) (ledger.fineMass μ reading) :=
  μ.map_probVal _ _

private def view (retained : Distro (Responses actions outcomes)) : JointView S :=
  ⟨actions, outcomes, ledger.macroMenu, retained⟩

theorem native_lawOf (model : ExactModel S) :
    ((⟨SharedResponse.lawOf S model⟩ : Distro (SharedResponse.Table S)).map ledger.macroRead).SameLaw
      (ledger.macroMenu.responseLaw model) := by
  intro event
  exact (ledger.view (ledger.macroMenu.responseLaw model)).lawOf_reads model event

theorem native_model (μ : Distro (SharedResponse.Table S)) :
    (ledger.macroMenu.responseLaw (SharedResponse.model S μ.record)).SameLaw (μ.map ledger.macroRead) := by
  intro event
  exact (ledger.view (μ.map ledger.macroRead)).model_reads μ.record event

def ExactForAll (model : ExactModel S) : Prop :=
  ∀ μ, ledger.admits μ →
    BlockAgreement ledger.macroMenu.reuse ledger.depth (μ.map ledger.fineRead) (ledger.macroMenu.responseLaw model)

theorem exactForAll_iff_policies (model : ExactModel S) :
    ledger.ExactForAll model ↔ ∀ μ, ledger.admits μ →
      ∀ policy : Policy ledger.macroMenu.reuse outcomes ledger.depth,
        (policy.transcriptLaw (μ.map ledger.fineRead)).SameLaw
          (policy.transcriptLaw (ledger.macroMenu.responseLaw model)) :=
  ⟨fun exacts μ admitted => blockAgreement_iff_transcript.mp (exacts μ admitted),
    fun exacts μ admitted => blockAgreement_iff_transcript.mpr (exacts μ admitted)⟩

def macroProblem (intervals : List (MomentInterval (SharedResponse.Table S))) :
    PartialMomentProblem (SharedResponse.Table S) where
  cells := SharedResponse.enumeration S
  default := SharedResponse.defaultTable S
  nonempty := SharedResponse.enumeration_nonempty S
  distinct := SharedResponse.enumeration_nodup S
  intervals := intervals

def exactProblem (reference : Distro A) : PartialMomentProblem (SharedResponse.Table S) :=
  macroProblem (ledger.cylinders.map (fun r =>
    MomentInterval.exact (eventResponse (ledger.macroEvent r)) (ledger.fineMass reference r).toSignedRatio))

theorem exact_constraints (reference : Distro A) (law : Distro (SharedResponse.Table S)) :
    (∀ row ∈ (ledger.exactProblem reference).intervals, row.LawHolds law) ↔
      BlockAgreement ledger.macroMenu.reuse ledger.depth (reference.map ledger.fineRead) (law.map ledger.macroRead) := by
  have fact (r : Readings actions outcomes) :=
    MomentInterval.exactEvent_iff law (ledger.macroEvent r) (ledger.fineMass reference r)
  constructor
  · intro rows reading fits legal
    have readout := (fact reading).mp (rows _ (List.mem_map_of_mem ((mem_observableReadings reading).mpr ⟨fits, legal⟩)))
    exact QProb.equiv_trans (ledger.fineMass_eq reference reading)
      (QProb.equiv_symm (QProb.equiv_trans (law.map_probVal ledger.macroRead (readsAs reading)) readout))
  · intro agreement row listed
    obtain ⟨reading, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨fits, legal⟩ := (mem_observableReadings reading).mp member
    exact (fact reading).mpr (QProb.equiv_trans (QProb.equiv_symm (law.map_probVal ledger.macroRead (readsAs reading)))
      (QProb.equiv_trans (QProb.equiv_symm (agreement reading fits legal)) (ledger.fineMass_eq reference reading)))

/-- Once the fine ledger is consistent, uniform exact synthesis is
equivalent to a constant observable law and feasibility of the compiled
macro constraints for one representative of that law. -/
theorem existence_iff (reference : ledger.evidence.CompatibleLaw) :
    (∃ model, ledger.ExactForAll model) ↔
      (∀ μ, ledger.admits μ → BlockAgreement ledger.macroMenu.reuse ledger.depth
        (μ.map ledger.fineRead) (reference.distro.map ledger.fineRead)) ∧
      (∃ law : Distro (SharedResponse.Table S),
        ∀ row ∈ (ledger.exactProblem reference.distro).intervals, row.LawHolds law) := by
  constructor
  · rintro ⟨model, all⟩
    have representative := all reference.distro ⟨reference.support, reference.moments⟩
    refine ⟨fun μ admits reading length legal => QProb.equiv_trans
      (all μ admits reading length legal) (QProb.equiv_symm (representative reading length legal)), ?_⟩
    refine ⟨⟨SharedResponse.lawOf S model⟩, (ledger.exact_constraints _ _).mpr ?_⟩
    intro reading length legal
    exact QProb.equiv_trans (representative reading length legal)
      (QProb.equiv_symm (ledger.native_lawOf model (readsAs reading)))
  · rintro ⟨common, law, fits⟩
    refine ⟨SharedResponse.model S law.record, fun μ admits reading length legal => ?_⟩
    exact QProb.equiv_trans (common μ admits reading length legal)
      (QProb.equiv_trans ((ledger.exact_constraints _ law).mp fits reading length legal)
        (QProb.equiv_symm (ledger.native_model law (readsAs reading))))

/-- The box API is reused with an already-certified consistent fine
ledger, so extrema always include two attainable evidence-compatible laws. -/
def sharpEvent [DecidableEq A] (reference : ledger.evidence.CompatibleLaw) (event : Event A) :
    ledger.evidence.SharpBounds (eventResponse event) :=
  ledger.evidence.boundsOfVector _ _ (ledger.evidence.vectorOfLaw reference.distro reference.support reference.moments)

theorem fineMass_constant [DecidableEq A] {reading : Readings actions outcomes}
    (sharp : ledger.evidence.SharpBounds (eventResponse (ledger.fineEvent reading)))
    (constant : SignedRatio.Equiv sharp.lower sharp.upper) (p q : Distro A)
    (fitsP : ledger.admits p) (fitsQ : ledger.admits q) :
    QProb.Equiv (ledger.fineMass p reading) (ledger.fineMass q reading) := by
  have against (μ : Distro A) (admitted : ledger.admits μ) :
      SignedRatio.Equiv (ledger.fineMass μ reading).toSignedRatio sharp.lower :=
    SignedRatio.equiv_of_le_of_le
      ((SignedRatio.le_congr (SignedRatio.equiv_refl _) (SignedRatio.equiv_symm constant)).mp
        (sharp.event_bounds μ admitted.1 admitted.2).2)
      (sharp.event_bounds μ admitted.1 admitted.2).1
  exact (QProb.toSignedRatio_equiv_iff _ _).mp
    (SignedRatio.equiv_trans (against p fitsP) (SignedRatio.equiv_symm (against q fitsQ)))

inductive ExactResult where
  | inconsistent (refutes : ∀ μ, ¬ ledger.admits μ)
  | disagreement (left right : ledger.evidence.CompatibleLaw)
      (difference : BlockDisagreement ledger.macroMenu.reuse ledger.depth
        (left.distro.map ledger.fineRead) (right.distro.map ledger.fineRead))
  | unrealizable (consistent : ledger.evidence.CompatibleLaw)
      (common : ∀ μ, ledger.admits μ → BlockAgreement ledger.macroMenu.reuse ledger.depth
        (μ.map ledger.fineRead) (consistent.distro.map ledger.fineRead))
      (refutes : ∀ model, ¬ ledger.ExactForAll model)
  | realized (consistent : ledger.evidence.CompatibleLaw) (model : ExactModel S)
      (certified : ledger.ExactForAll model)

/-- Two admitted fine populations that disagree on one permitted
readout exclude every exact macro, regardless of latent alphabet. -/
theorem disagreement_refutes_exact (left right : ledger.evidence.CompatibleLaw)
    (difference : BlockDisagreement ledger.macroMenu.reuse ledger.depth
      (left.distro.map ledger.fineRead) (right.distro.map ledger.fineRead)) (model : ExactModel S) :
    ¬ ledger.ExactForAll model := by
  intro fits
  let reading := difference.reading
  have first := fits left.distro ⟨left.support, left.moments⟩ reading difference.length difference.legal
  have second := fits right.distro ⟨right.support, right.moments⟩ reading difference.length difference.legal
  exact difference.different (QProb.equiv_trans first (QProb.equiv_symm second))

/-- Visit the observable cylinders, then solve the common macro
constraints on the entire deterministic response-table carrier. -/
def synthesizeExact [DecidableEq A] : ledger.ExactResult :=
  match ledger.evidence.solvePruned with
  | .infeasible no =>
      .inconsistent (fun μ fits => ledger.evidence.refutation_not_realizable no ⟨μ, fits⟩)
  | .feasible reference => by
      let sharp := fun reading => ledger.sharpEvent reference (ledger.fineEvent reading)
      let changes := fun reading => decide (¬ SignedRatio.Equiv (sharp reading).lower (sharp reading).upper)
      cases changed : ledger.cylinders.find? changes with
      | some reading =>
          have different : changes reading = true := List.find?_some changed
          have legal := (mem_observableReadings reading).mp (List.mem_of_find?_eq_some changed)
          let bounds := sharp reading
          refine .disagreement bounds.lowerLaw bounds.upperLaw ⟨reading, legal.1, legal.2, ?_⟩
          intro equal
          have masses := QProb.equiv_trans (QProb.equiv_symm (ledger.fineMass_eq _ reading))
            (QProb.equiv_trans equal (ledger.fineMass_eq _ reading))
          have compare := SignedRatio.equiv_trans (SignedRatio.equiv_symm bounds.event_lower_attained)
            (SignedRatio.equiv_trans (QProb.toSignedRatio_congr masses) bounds.event_upper_attained)
          exact (of_decide_eq_true different) compare
      | none =>
          have common (μ : Distro A) (admitted : ledger.admits μ) :
              BlockAgreement ledger.macroMenu.reuse ledger.depth (μ.map ledger.fineRead) (reference.distro.map ledger.fineRead) := by
            intro reading fits legal
            have checked := List.find?_eq_none.mp changed reading ((mem_observableReadings reading).mpr ⟨fits, legal⟩)
            have constant : SignedRatio.Equiv (sharp reading).lower (sharp reading).upper :=
              Decidable.byContradiction (fun neq => checked (decide_eq_true neq))
            exact QProb.equiv_trans (ledger.fineMass_eq μ reading)
              (QProb.equiv_trans (ledger.fineMass_constant (sharp reading) constant μ reference.distro admitted
                ⟨reference.support, reference.moments⟩) (QProb.equiv_symm (ledger.fineMass_eq _ reading)))
          match (ledger.exactProblem reference.distro).solvePruned with
          | .infeasible no =>
              refine .unrealizable reference common (fun model fits => ?_)
              let law : Distro (SharedResponse.Table S) := ⟨SharedResponse.lawOf S model⟩
              apply (ledger.exactProblem reference.distro).refutation_not_realizable no
              refine ⟨law, fun atom _ _ => SharedResponse.enumeration_complete S atom.1,
                (ledger.exact_constraints reference.distro law).mpr ?_⟩
              intro reading within legal
              exact QProb.equiv_trans (fits reference.distro ⟨reference.support, reference.moments⟩ reading within legal)
                (QProb.equiv_symm (ledger.native_lawOf model (readsAs reading)))
          | .feasible law =>
              refine .realized reference (SharedResponse.model S law.distro.record) (fun μ fits reading within legal => ?_)
              have compiled := (ledger.exact_constraints reference.distro law.distro).mp law.moments
              exact QProb.equiv_trans (common μ fits reading within legal)
                (QProb.equiv_trans (compiled reading within legal)
                  (QProb.equiv_symm (ledger.native_model law.distro (readsAs reading))))

end BlockLedger
end Thesis.Causality.NativeProtocols
