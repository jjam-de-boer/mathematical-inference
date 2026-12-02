import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Rational bands on categorical probabilities

All outcome bands refer to one categorical law. Exact evidence is
represented by taking equal endpoints at each singleton, retaining
structural zeros and the requirement that the masses sum to one.
-/

namespace Thesis.Probability.Distros

structure ProbabilityBand where
  lower : QProb
  upper : QProb
  ordered : QProb.LE lower upper

namespace ProbabilityBand

def Contains (band : ProbabilityBand) (p : QProb) : Prop :=
  QProb.LE band.lower p ∧ QProb.LE p band.upper

theorem contains_congr (band : ProbabilityBand) {p q : QProb} (same : QProb.Equiv p q) :
    band.Contains p ↔ band.Contains q := by
  have forward {x y : QProb} (eq : QProb.Equiv x y) (fits : band.Contains x) : band.Contains y :=
    ⟨QProb.le_congr (QProb.equiv_refl _) eq fits.1, QProb.le_congr eq (QProb.equiv_refl _) fits.2⟩
  exact ⟨forward same, forward (QProb.equiv_symm same)⟩

def exact (p : QProb) : ProbabilityBand := ⟨p, p, QProb.le_refl p⟩

theorem exact_contains (p q : QProb) : (exact q).Contains p ↔ QProb.Equiv p q := by
  constructor
  · intro bounds
    exact (QProb.toSignedRatio_equiv_iff _ _).mp (SignedRatio.equiv_of_le_of_le
      ((SignedRatio.toSignedRatio_le_iff _ _).mpr bounds.2)
      ((SignedRatio.toSignedRatio_le_iff _ _).mpr bounds.1))
  · intro same
    exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm same) (QProb.le_refl _),
      QProb.le_congr (QProb.equiv_symm same) (QProb.equiv_refl _) (QProb.le_refl _)⟩

def moment (band : ProbabilityBand) (event : Event A) : MomentInterval A :=
  ⟨eventResponse event, band.lower.toSignedRatio, band.upper.toSignedRatio⟩

theorem moment_iff (band : ProbabilityBand) (event : Event A) (law : Distro A) :
    (band.moment event).LawHolds law ↔ band.Contains (law.record.probVal event) := by
  have mean := eventResponse_expectation law event
  exact and_congr
    ((SignedRatio.le_congr (SignedRatio.equiv_refl _) mean).trans (SignedRatio.toSignedRatio_le_iff _ _))
    ((SignedRatio.le_congr mean (SignedRatio.equiv_refl _)).trans (SignedRatio.toSignedRatio_le_iff _ _))

/-- The probability constraints on a finite pushforward, with one band
per outcome, are ordinary linear indicator moments. -/
def moments (labels : FiniteWitness B) (read : A → B) (bands : B → ProbabilityBand) :
    List (MomentInterval A) :=
  letI := labels.decidableEq
  labels.enumeration.map (fun b => (bands b).moment (FiniteProbRecord.singletonEvent b ∘ read))

def Fits (labels : FiniteWitness B) (read : A → B) (bands : B → ProbabilityBand) (law : Distro A) : Prop :=
  letI := labels.decidableEq
  ∀ b, (bands b).Contains (law.record.probVal (FiniteProbRecord.singletonEvent b ∘ read))

theorem moments_iff (labels : FiniteWitness B) (read : A → B) (bands : B → ProbabilityBand) (law : Distro A) :
    (∀ row ∈ moments labels read bands, row.LawHolds law) ↔ Fits labels read bands law := by
  letI := labels.decidableEq
  constructor
  · intro holds b
    exact ((bands b).moment_iff _ law).mp (holds _ (List.mem_map_of_mem (labels.enumeration_complete b)))
  · intro fits row member
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp member
    exact ((bands b).moment_iff _ law).mpr (fits b)

/-- Degenerate bands identify the whole recorded law. -/
def exactBands (labels : FiniteWitness B) (law : FiniteProbRecord B) : B → ProbabilityBand :=
  letI := labels.decidableEq
  fun b => exact (law.probVal (FiniteProbRecord.singletonEvent b))

theorem exactBands_iff (labels : FiniteWitness B) (read : A → B)
    (measured : FiniteProbRecord B) (law : Distro A) :
    Fits labels read (exactBands labels measured) law ↔ (law.map read).SameLaw ⟨measured⟩ := by
  letI := labels.decidableEq
  constructor
  · intro fits
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ (deduplicate labels.enumeration)
      (deduplicate_nodup _) (fun b => (mem_deduplicate _ _).mpr (labels.enumeration_complete b))
    intro b
    exact QProb.equiv_trans (law.map_probVal read _)
      ((exact_contains _ _).mp (fits b))
  · intro same b
    exact (exact_contains _ _).mpr
      (QProb.equiv_trans (QProb.equiv_symm (law.map_probVal read _))
        (same (FiniteProbRecord.singletonEvent b)))

end ProbabilityBand

end Thesis.Probability.Distros
