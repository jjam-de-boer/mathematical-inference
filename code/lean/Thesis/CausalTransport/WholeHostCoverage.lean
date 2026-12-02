import Thesis.CausalTransport.WholeHostInstallation
import Thesis.Probability.Distros.MomentGridImages
import Thesis.Probability.Distros.RationalLinearImage

/-!
# Coverage of every compatible original host law

The baseline is one complete grid for all fine model priors fitting the
ledger. Projection of the fixed-macro installation forgets only the new
unit. Containment either constructs an extension at every original law
or supplies an excluded original law and a proof of nonextendability.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable {base : Base fine I O V J U W E firstWorlds nextWorlds}

def Base.masses (base : Base fine I O V J U W E firstWorlds nextWorlds) (law : Distro base.Cell) :
    Fin base.problem.cells.length → SignedRatio :=
  letI := base.cells.labels.decidableEq
  gridMasses law base.problem.cells base.problem.default

theorem Base.masses_fit (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (law : Distro base.Cell) (fits : base.Fits law) : Satisfies base.problem.rows (base.masses law) := by
  letI := base.cells.labels.decidableEq
  exact (base.problem.rows_iff _).mpr (base.problem.vectorOfLaw law
    (grid_support base.cells base.moments law) ((base.moments_iff _).mpr fits))

theorem Base.decoded_fits (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (point : Fin base.problem.cells.length → SignedRatio) (fits : Satisfies base.problem.rows point) :
    base.Fits (base.problem.decode point fits).distro :=
  (base.moments_iff _).mp (base.problem.decode point fits).moments

theorem Base.sameLaw_iff (base : Base fine I O V J U W E firstWorlds nextWorlds)
    (left right : Distro base.Cell) :
    left.SameLaw right ↔ ∀ i, Equiv (base.masses left i) (base.masses right i) := by
  letI := base.cells.labels.decidableEq
  exact base.problem.sameLaw_iff_masses
    (fun cell => (mem_deduplicate _ _).mpr (base.cells.labels.enumeration_complete cell)) left right

variable (install : Installation base coarse)

def Installation.fixedMasses (coarseLaw : Distro (TaggedUnit coarse V)) (law : Distro install.Cell) :
    Fin (install.fixedProblem coarseLaw).cells.length → SignedRatio :=
  letI := install.cells.labels.decidableEq
  gridMasses law (install.fixedProblem coarseLaw).cells (install.fixedProblem coarseLaw).default

theorem Installation.fixedMasses_fit (coarseLaw : Distro (TaggedUnit coarse V)) (law : Distro install.Cell)
    (fits : install.FixedFits coarseLaw law) :
    Satisfies (install.fixedProblem coarseLaw).rows (install.fixedMasses coarseLaw law) := by
  letI := install.cells.labels.decidableEq
  let problem := install.fixedProblem coarseLaw
  exact (problem.rows_iff _).mpr (problem.vectorOfLaw law
    (grid_support install.cells install.moments law) ((install.fixedMoments_iff _ _).mpr fits))

def Installation.fixedMap (coarseLaw : Distro (TaggedUnit coarse V)) :
    Fin base.problem.cells.length → Fin (install.fixedProblem coarseLaw).cells.length → Int :=
  letI := base.cells.labels.decidableEq
  (install.fixedProblem coarseLaw).massMap base.problem install.forget

def Installation.fixedProjection (coarseLaw : Distro (TaggedUnit coarse V)) :
    List (Inequality base.problem.cells.length) :=
  imageRows (install.fixedProblem coarseLaw).rows (install.fixedMap coarseLaw)

private theorem installedImage (coarseLaw : Distro (TaggedUnit coarse V)) (law : Distro install.Cell)
    (i : Fin base.problem.cells.length) :
    Equiv (base.masses (install.project law) i)
      (dot _ (install.fixedMap coarseLaw i) (install.fixedMasses coarseLaw law)) := by
  letI := base.cells.labels.decidableEq
  letI := install.cells.labels.decidableEq
  exact (install.fixedProblem coarseLaw).imageMasses base.problem install.forget law
    (grid_support install.cells install.moments law) i

private theorem decodedImage (coarseLaw : Distro (TaggedUnit coarse V))
    (point : Fin (install.fixedProblem coarseLaw).cells.length → SignedRatio)
    (fits : Satisfies (install.fixedProblem coarseLaw).rows point) (i : Fin base.problem.cells.length) :
    Equiv (base.masses (install.project ((install.fixedProblem coarseLaw).decode point fits).distro) i)
      (dot _ (install.fixedMap coarseLaw i) point) := by
  letI := base.cells.labels.decidableEq
  exact (install.fixedProblem coarseLaw).decodedImage base.problem install.forget point fits i

/-- Construct the witness for one supplied original law. The full response
law of the original is preserved, including all zero-mass cells. -/
def Installation.liftFixed (coarseLaw : Distro (TaggedUnit coarse V)) (old : Distro base.Cell)
    (fits : Satisfies (install.fixedProjection coarseLaw) (base.masses old)) :
    {law : Distro install.Cell // install.FixedFits coarseLaw law ∧ (install.project law).SameLaw old} := by
  let lifted := liftImage (install.fixedProblem coarseLaw).rows (install.fixedMap coarseLaw) (base.masses old) fits
  let law := (install.fixedProblem coarseLaw).decode lifted.val lifted.property.1
  refine ⟨law.distro, (install.fixedMoments_iff _ _).mp law.moments, (base.sameLaw_iff _ _).mpr ?_⟩
  exact fun i => equiv_trans (decodedImage install coarseLaw lifted.val lifted.property.1 i)
    (equiv_symm (lifted.property.2 i))

theorem Installation.covers_iff_containment (coarseLaw : Distro (TaggedUnit coarse V)) :
    install.Covers coarseLaw ↔ ∀ point, Satisfies base.problem.rows point →
      Satisfies (install.fixedProjection coarseLaw) point := by
  constructor
  · intro covers point fits
    letI := base.cells.labels.decidableEq
    let old := (base.problem.decode point fits).distro
    obtain ⟨law, admitted, retained⟩ := covers old (base.decoded_fits point fits)
    apply imageRows_sound _ _ point (install.fixedMasses coarseLaw law)
      (install.fixedMasses_fit coarseLaw law admitted)
    intro i
    exact equiv_trans (equiv_symm (base.problem.decodedMasses point fits i))
      (equiv_trans (equiv_symm ((base.sameLaw_iff _ _).mp retained i)) (installedImage install coarseLaw law i))
  · intro contains old fits
    let lifted := install.liftFixed coarseLaw old (contains _ (base.masses_fit old fits))
    exact ⟨lifted.val, lifted.property⟩

structure ExcludedOriginal (install : Installation base coarse) (coarseLaw : Distro (TaggedUnit coarse V)) where
  old : Distro base.Cell
  fits : base.Fits old
  excluded : ¬ ∃ law : Distro install.Cell, install.FixedFits coarseLaw law ∧ (install.project law).SameLaw old

inductive CoverageCheck (install : Installation base coarse) (coarseLaw : Distro (TaggedUnit coarse V)) where
  | inconsistent (excluded : ¬ ∃ old : Distro base.Cell, base.Fits old)
  | uncovered (witness : ExcludedOriginal install coarseLaw)
  | covered (original : Distro base.Cell) (fits : base.Fits original)
      (lift : ∀ old : Distro base.Cell, base.Fits old →
        {law : Distro install.Cell // install.FixedFits coarseLaw law ∧ (install.project law).SameLaw old})

def Installation.checkCoverage (coarseLaw : Distro (TaggedUnit coarse V)) : CoverageCheck install coarseLaw :=
  match solvePruned _ base.problem.rows with
  | .infeasible excluded => .inconsistent (fun ⟨old, fits⟩ => excluded.not_exists ⟨_, base.masses_fit old fits⟩)
  | .feasible point fits =>
    match checkContainment base.problem.rows (install.fixedProjection coarseLaw) with
    | .included proof => .covered (base.problem.decode point fits).distro (base.decoded_fits point fits)
        (fun old valid => install.liftFixed coarseLaw old (proof _ (base.masses_fit old valid)))
    | .excluded bad compatible row listed violated =>
      letI := base.cells.labels.decidableEq
      let old := (base.problem.decode bad compatible).distro
      .uncovered ⟨old, base.decoded_fits bad compatible, by
        rintro ⟨law, admitted, retained⟩
        apply violated
        apply imageRows_sound _ _ bad (install.fixedMasses coarseLaw law)
          (install.fixedMasses_fit coarseLaw law admitted) _ row listed
        intro i
        exact equiv_trans (equiv_symm (base.problem.decodedMasses bad compatible i))
          (equiv_trans (equiv_symm ((base.sameLaw_iff _ _).mp retained i)) (installedImage install coarseLaw law i))⟩

end Thesis.Causality.WholeHost
