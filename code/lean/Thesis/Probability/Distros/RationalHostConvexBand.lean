import Thesis.Probability.Distros.RationalHostBands
import Thesis.Probability.Distros.RationalMarginalRisk
import Thesis.Probability.Distros.RationalLinearMixture

/-!
# A closed projection for margin-determined host safety

At fixed full old and new margins the checked risk forms are constant
over admitted couplings. Consequently all of retention, existence of a
lift, and universal safety are described by one closed rational
polyhedron in the two margins. This is the convex fragment used for
small obstructions.
-/

namespace Thesis.Probability.Distros.RationalLinear.HostDesignProblem

open SignedRatio

variable {read targetCount old joint : Nat} (host : HostDesignProblem read targetCount old joint)

def ForPopulation (population : Fin old → SignedRatio) (target : Fin targetCount → SignedRatio) : Prop :=
  host.Retains target population ∧
    (∃ coupling, Satisfies host.installed coupling ∧ host.OldMargin population coupling ∧
      host.NewMargin target coupling) ∧
    ∀ coupling, Satisfies host.installed coupling → host.OldMargin population coupling →
      host.NewMargin target coupling → Satisfies host.safety coupling

private def pairRetention : List (Inequality (old + targetCount)) :=
  host.retainedRows.flatMap (fun row => blockEqualityRows row.2 row.1)

private theorem pairRetention_iff (population : Fin old → SignedRatio) (target : Fin targetCount → SignedRatio) :
    Satisfies host.pairRetention (Fin.addCases population target) ↔ host.Retains target population := by
  have pair (row : (Fin targetCount → Int) × (Fin old → Int)) :=
    blockEqualityRows_iff row.2 row.1 (Fin.addCases population target)
  simp only [Fin.addCases_left, Fin.addCases_right] at pair
  constructor
  · intro rows row listed
    exact equiv_symm ((pair row).mp (fun _ mem => rows _ (List.mem_flatMap.mpr ⟨row, listed, mem⟩)))
  · intro fits row listed
    obtain ⟨source, member, fromSource⟩ := List.mem_flatMap.mp listed
    exact (pair source).mpr (equiv_symm (fits source member)) row fromSource

abbrev CheckedSafety := host.toParametricInstallation.CheckedRisks host.safety

def pairRows (checked : host.CheckedSafety) : List (Inequality (old + targetCount)) :=
  host.pairRetention ++ (host.toParametricInstallation.jointImage ++ checked.rows)

theorem pairRows_iff (checked : host.CheckedSafety) (population : Fin old → SignedRatio)
    (target : Fin targetCount → SignedRatio) :
    Satisfies (host.pairRows checked) (Fin.addCases population target) ↔ host.ForPopulation population target := by
  rw [pairRows, appendRows_iff, appendRows_iff, pairRetention_iff, ParametricInstallation.jointImage_iff]
  have equivalent := ParametricInstallation.CheckedRisks.rows_iff host.toParametricInstallation checked population target
  constructor
  · rintro ⟨retains, lift, safety⟩
    exact ⟨retains, lift, fun law fits oldMatch newMatch =>
      (equivalent law fits oldMatch newMatch).mp safety⟩
  · rintro ⟨retains, lift, safety⟩
    refine ⟨retains, lift, ?_⟩
    obtain ⟨law, fits, oldMatch, newMatch⟩ := lift
    exact (equivalent law fits oldMatch newMatch).mpr (safety law fits oldMatch newMatch)

def populationRows (center radii : Fin read → SignedRatio) : List (Inequality old) :=
  host.original ++ host.bandRows center radii

theorem populationRows_iff (center radii : Fin read → SignedRatio) (population : Fin old → SignedRatio) :
    Satisfies (host.populationRows center radii) population ↔
      Satisfies host.original population ∧ host.InBand center radii population :=
  (appendRows_iff _ _ _).trans (and_congr Iff.rfl (host.bandRows_iff _ _ _))

theorem servesBand_iff (checked : host.CheckedSafety) (center radii : Fin read → SignedRatio)
    (target : Fin targetCount → SignedRatio) :
    host.ServesOn (host.InBand center radii) target ↔ Satisfies host.candidates target ∧
      ∀ p, Satisfies (host.populationRows center radii) p →
        Satisfies (host.pairRows checked) (Fin.addCases p target) := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro serves p fits
    obtain ⟨original, reads⟩ := (host.populationRows_iff center radii p).mp fits
    exact (host.pairRows_iff checked p target).mpr (serves p original reads)
  · intro pairs p original reads
    exact (host.pairRows_iff checked p target).mp
      (pairs p ((host.populationRows_iff center radii p).mpr ⟨original, reads⟩))

end Thesis.Probability.Distros.RationalLinear.HostDesignProblem
