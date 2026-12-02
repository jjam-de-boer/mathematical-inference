import Thesis.CausalTransport.HostMacroInstallation
import Thesis.CausalTransport.CoupledReplacementBounds
import Thesis.Probability.Distros.RationalLinearImage

/-!
# Exact coverage of the original host law

The original response coordinates retain the environment, old upstream
unit and downstream unit. Each coordinate of the projection sums all
installed cells mapping to that original cell. Every extra installation
constraint remains in the source system throughout projection and lifting.
-/

namespace Thesis.Causality.HostMacroInstallation

open Probability Probability.Distros CoupledSerialHost RationalLinear
open SignedRatio (Equiv equiv_refl equiv_symm equiv_trans)

variable {I O V J P W E : Type} {firstWorlds nextWorlds : Nat}
variable {base : Baseline I O V J P W E firstWorlds nextWorlds}
variable {coarse : ObservedSignature.{0}}

private def masses {setup : Setup I O V J P W E} (ledger : Ledger setup firstWorlds nextWorlds)
    (host : Host setup) : Fin ledger.problem.cells.length → SignedRatio :=
  letI := setup.cellAlphabet.labels.decidableEq
  gridMasses host.responseLaw ledger.problem.cells ledger.problem.default

private theorem masses_valid {setup : Setup I O V J P W E} (ledger : Ledger setup firstWorlds nextWorlds)
    (host : Host setup) (fits : ledger.Fits host) : Satisfies ledger.problem.rows (masses ledger host) := by
  letI := setup.cellAlphabet.labels.decidableEq
  exact (ledger.problem.rows_iff _).mpr (ledger.problem.vectorOfLaw host.responseLaw (ledger.full_support _)
    ((ledger.moments_iff _).mpr ((ledger.fits_iff_responseFits _).mp fits)))

private def decode {setup : Setup I O V J P W E} (ledger : Ledger setup firstWorlds nextWorlds)
    (values : Fin ledger.problem.cells.length → SignedRatio) (fits : Satisfies ledger.problem.rows values) :
    ledger.problem.CompatibleLaw :=
  ledger.problem.lawOfVector values ((ledger.problem.rows_iff _).mp fits)

private theorem decodedEvent {setup : Setup I O V J P W E} (ledger : Ledger setup firstWorlds nextWorlds)
    (values : Fin ledger.problem.cells.length → SignedRatio) (fits : Satisfies ledger.problem.rows values)
    (event : Event setup.Cell) :
    Equiv ((ledger.realize (decode ledger values fits)).responseLaw.record.probVal event).toSignedRatio
      (dot ledger.problem.cells.length (ledger.problem.objectiveCoefficients (eventResponse event)) values) := by
  let law := (decode ledger values fits).distro
  exact equiv_trans (QProb.toSignedRatio_congr (law.map_probVal id event))
    (equiv_trans (equiv_symm (eventResponse_expectation law event))
      (simplexGrid_integer_expectation _ _ _ ((ledger.problem.rows_iff _).mp fits).1 ledger.problem.nonempty _))

private theorem decodedMasses {setup : Setup I O V J P W E} (ledger : Ledger setup firstWorlds nextWorlds)
    (values : Fin ledger.problem.cells.length → SignedRatio) (fits : Satisfies ledger.problem.rows values)
    (i : Fin ledger.problem.cells.length) : Equiv (masses ledger (ledger.realize (decode ledger values fits)) i) (values i) := by
  letI := setup.cellAlphabet.labels.decidableEq
  let cells := ledger.problem.cells
  let default := ledger.problem.default
  let event := FiniteProbRecord.singletonEvent (cells.getD i.val default)
  have coeff : ledger.problem.objectiveCoefficients (eventResponse event) = fun j => if j = i then 1 else 0 := by
    funext j
    have same : cells.getD j.val default = cells.getD i.val default ↔ j = i :=
      (List.getD_inj j.isLt i.isLt ledger.problem.distinct).trans ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    change (if decide (cells.getD j.val default = cells.getD i.val default) then (1 : Int) else 0) = _
    by_cases equal : j = i
    · simp [equal]
    · have different : cells.getD j.val default ≠ cells.getD i.val default := fun h => equal (same.mp h)
      simp only [if_neg equal, decide_eq_false different, Bool.false_eq_true, if_false]
  exact equiv_trans (decodedEvent ledger values fits event)
    (by rw [coeff]; exact dot_unit _ i values)

private theorem baselineLaw_iff (left right : Host base.setup) :
    left.responseLaw.SameLaw right.responseLaw ↔ ∀ i, Equiv (masses base.ledger left i) (masses base.ledger right i) := by
  letI := base.setup.cellAlphabet.labels.decidableEq
  let cells := base.ledger.problem.cells
  let default := base.ledger.problem.default
  constructor
  · intro same i
    exact QProb.toSignedRatio_congr (same (FiniteProbRecord.singletonEvent (cells.getD i.val default)))
  · intro same
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ cells base.ledger.problem.distinct
    · intro cell
      change cell ∈ _
      exact (mem_deduplicate _ _).mpr (base.setup.cellAlphabet.labels.enumeration_complete cell)
    · intro cell
      have member : cell ∈ cells := (mem_deduplicate _ _).mpr (base.setup.cellAlphabet.labels.enumeration_complete cell)
      obtain ⟨i, within, found⟩ := List.getElem_of_mem member
      have agrees := (QProb.toSignedRatio_equiv_iff _ _).mp (same ⟨i, within⟩)
      change QProb.Equiv (left.responseLaw.record.probVal
        (FiniteProbRecord.singletonEvent (cells.getD i default))) (right.responseLaw.record.probVal
        (FiniteProbRecord.singletonEvent (cells.getD i default))) at agrees
      rwa [← List.getElem_eq_getD (h := within) default, found] at agrees

namespace Installation

private def forgetNew (install : Installation base coarse) (cell : install.setup.Cell) : base.setup.Cell :=
  (cell.1, install.oldUnit cell.2.1, cell.2.2)

private def projectionEvent (install : Installation base coarse) (i : Fin base.ledger.problem.cells.length) :
    Event install.setup.Cell :=
  letI := base.setup.cellAlphabet.labels.decidableEq
  FiniteProbRecord.singletonEvent (base.ledger.problem.cells.getD i.val base.ledger.problem.default)
    ∘ install.forgetNew

def projectionMatrix (install : Installation base coarse) :
    Fin base.ledger.problem.cells.length → Fin install.ledger.problem.cells.length → Int :=
  fun i => install.ledger.problem.objectiveCoefficients (eventResponse (install.projectionEvent i))

def projectedRows (install : Installation base coarse) : List (Inequality base.ledger.problem.cells.length) :=
  imageRows install.ledger.problem.rows install.projectionMatrix

private theorem projectionMass (install : Installation base coarse) (host : Host install.setup)
    (i : Fin base.ledger.problem.cells.length) :
    Equiv (masses base.ledger (install.project host) i)
      (host.responseLaw.record.probVal (install.projectionEvent i)).toSignedRatio := by
  letI := base.setup.cellAlphabet.labels.decidableEq
  let event := FiniteProbRecord.singletonEvent (base.ledger.problem.cells.getD i.val base.ledger.problem.default)
  exact QProb.toSignedRatio_congr (QProb.equiv_trans
    ((install.project host).law.map_probVal (install.project host).response event)
    (QProb.equiv_symm (host.law.map_probVal host.response (install.projectionEvent i))))

private theorem projectionDot (install : Installation base coarse) (host : Host install.setup)
    (i : Fin base.ledger.problem.cells.length) :
    Equiv (masses base.ledger (install.project host) i)
      (dot install.ledger.problem.cells.length (install.projectionMatrix i) (masses install.ledger host)) := by
  letI := install.setup.cellAlphabet.labels.decidableEq
  exact equiv_trans (install.projectionMass host i)
    (equiv_trans (equiv_symm (eventResponse_expectation host.responseLaw (install.projectionEvent i)))
      (gridMasses_integer_expectation host.responseLaw _ _ install.ledger.problem.distinct
        (install.ledger.full_support _) _))

private theorem decodeProjection (install : Installation base coarse)
    (values : Fin install.ledger.problem.cells.length → SignedRatio)
    (fits : Satisfies install.ledger.problem.rows values) (i : Fin base.ledger.problem.cells.length) :
    Equiv (masses base.ledger (install.project (install.ledger.realize (decode install.ledger values fits))) i)
      (dot install.ledger.problem.cells.length (install.projectionMatrix i) values) :=
  equiv_trans (install.projectionMass _ i) (decodedEvent install.ledger values fits (install.projectionEvent i))

/-- Every retained native law in the exact image lifts to an installed host
that fits the full installation ledger. The lift keeps all zero masses
and replays the complete original law, rather than a list of marginals. -/
def liftProjected (install : Installation base coarse) (original : Host base.setup)
    (inImage : Satisfies install.projectedRows (masses base.ledger original)) :
    {joint : Host install.setup // install.ledger.Fits joint ∧
      (install.project joint).responseLaw.SameLaw original.responseLaw} := by
  let source := liftImage install.ledger.problem.rows install.projectionMatrix (masses base.ledger original) inImage
  let law := decode install.ledger source.val source.property.1
  refine ⟨install.ledger.realize law, install.ledger.realize_fits law, (baselineLaw_iff _ _).mpr ?_⟩
  exact fun i => equiv_trans (install.decodeProjection source.val source.property.1 i)
    (equiv_symm (source.property.2 i))

theorem covers_iff_containment (install : Installation base coarse) :
    install.Covers ↔ ∀ values, Satisfies base.ledger.problem.rows values → Satisfies install.projectedRows values := by
  constructor
  · intro covers values valid
    let law := decode base.ledger values valid
    let original := base.ledger.realize law
    obtain ⟨joint, jointFits, projection⟩ := covers original (base.ledger.realize_fits law)
    apply imageRows_sound _ _ values (masses install.ledger joint) (masses_valid install.ledger joint jointFits)
    intro i
    exact equiv_trans (equiv_symm (decodedMasses base.ledger values valid i))
      (equiv_trans (equiv_symm ((baselineLaw_iff _ _).mp projection i)) (install.projectionDot joint i))
  · intro included original fits
    let lifted := install.liftProjected original (included _ (masses_valid base.ledger original fits))
    exact ⟨lifted.val, lifted.property⟩

/-- Reconstruct an extension at a supplied original law from an existing
coverage proof, using the constructive projection lift. -/
def liftOfCovers (install : Installation base coarse) (covers : install.Covers)
    (original : Host base.setup) (fits : base.ledger.Fits original) :
    {joint : Host install.setup // install.ledger.Fits joint ∧
      (install.project joint).responseLaw.SameLaw original.responseLaw} :=
  install.liftProjected original
    (install.covers_iff_containment.mp covers _ (masses_valid base.ledger original fits))

end Installation

structure CoverageCertificate (install : Installation base coarse) : Type where
  covers : install.Covers

/-- The returned obstruction is an original native population whose full
law cannot be lifted through this particular installation contract. -/
structure CoverageFailure (install : Installation base coarse) where
  original : Host base.setup
  fits : base.ledger.Fits original
  excluded : ¬ ∃ joint : Host install.setup, install.ledger.Fits joint ∧
    (install.project joint).responseLaw.SameLaw original.responseLaw

theorem CoverageFailure.refutes {install : Installation base coarse} (witness : CoverageFailure install) :
    ¬ install.Covers := fun covers => witness.excluded (covers witness.original witness.fits)

inductive CoverageCheck (install : Installation base coarse) where
  | incompatibleBaseline (excluded : ¬ ∃ original, base.ledger.Fits original)
  | covered (certificate : CoverageCertificate install)
      (lift : ∀ original, base.ledger.Fits original → {joint : Host install.setup //
        install.ledger.Fits joint ∧ (install.project joint).responseLaw.SameLaw original.responseLaw})
  | fails (witness : CoverageFailure install)

def Installation.checkCoverage (install : Installation base coarse) : CoverageCheck install :=
  match base.ledger.checkReplacement .zero [] with
  | .infeasible excluded => .incompatibleBaseline excluded
  | .counterexample _ listed .. => False.elim (List.not_mem_nil listed)
  | .safe _ _ _ _ =>
    match checkContainment base.ledger.problem.rows install.projectedRows with
    | .included proof => .covered ⟨install.covers_iff_containment.mpr proof⟩
        (fun original fits => install.liftProjected original (proof _ (masses_valid base.ledger original fits)))
    | .excluded values valid row listed violates =>
      let law := decode base.ledger values valid
      let original := base.ledger.realize law
      .fails ⟨original, base.ledger.realize_fits law, by
        rintro ⟨joint, fits, exactProjection⟩
        apply violates
        apply imageRows_sound _ _ values (masses install.ledger joint) (masses_valid install.ledger joint fits) _ row listed
        intro i
        have same := (baselineLaw_iff (install.project joint) original).mp exactProjection i
        exact equiv_trans (equiv_symm (decodedMasses base.ledger values valid i))
          (equiv_trans (equiv_symm same) (install.projectionDot joint i))⟩

end Thesis.Causality.HostMacroInstallation
