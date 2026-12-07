import Thesis.Probability.Distros.PartialMomentBounds
import Thesis.Probability.RationalApproximation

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

section Symmetric

open SignedRatio

private theorem zero_bound (value : SignedRatio) : LE zero value ↔ Nonnegative value := by
  rw [le_iff_cross]
  simp [zero, Nonnegative]

private def clippedLower (center radius : SignedRatio) : SignedRatio :=
  if LE zero (sub center radius) then sub center radius else zero

private def clippedUpper (center radius : SignedRatio) : SignedRatio :=
  if LE (add center radius) one then add center radius else one

private theorem lower_nonnegative (center radius : SignedRatio) :
    Nonnegative (clippedLower center radius) := by
  unfold clippedLower
  split
  · exact (zero_bound _).mp ‹_›
  · decide

private theorem upper_nonnegative (center radius : SignedRatio) (centerLo : LE zero center)
    (width : LE zero radius) : Nonnegative (clippedUpper center radius) := by
  unfold clippedUpper
  split
  · exact nonnegative_add ((zero_bound _).mp centerLo) ((zero_bound _).mp width)
  · decide

/-- Clip a common-radius report interval to the exact probability range.
Its endpoints bracket the supplied categorical center. -/
def symmetric (center radius : SignedRatio) (centerLo : LE zero center)
    (centerHi : LE center one) (width : LE zero radius) : ProbabilityBand :=
  let lower := clippedLower center radius
  let upper := clippedUpper center radius
  ⟨massProbability lower, massProbability upper, by
    have widened : LE center (add center radius) :=
      le_add_of_nonnegative _ _ ((zero_bound _).mp width)
    have lo : LE lower center := by
      unfold lower clippedLower
      split
      · exact (sub_le_iff_le_add _ _ _).mpr widened
      · exact centerLo
    have hi : LE center upper := by
      unfold upper clippedUpper
      split
      · exact widened
      · exact centerHi
    apply (toSignedRatio_le_iff _ _).mp
    exact (le_congr (massProbability_spec lower (lower_nonnegative _ _))
      (massProbability_spec upper (upper_nonnegative _ _ centerLo width))).mpr (le_trans lo hi)⟩

theorem symmetric_contains (center radius : SignedRatio) (centerLo : LE zero center)
    (centerHi : LE center one) (width : LE zero radius) (p : QProb) (bounded : QProb.LE p QProb.one) :
    (symmetric center radius centerLo centerHi width).Contains p ↔
      LE p.toSignedRatio (add center radius) ∧ LE (neg p.toSignedRatio) (add (neg center) radius) := by
  have pLo : LE zero p.toSignedRatio := (zero_bound _).mpr (Int.natCast_nonneg _)
  have pHi : LE p.toSignedRatio one := (toSignedRatio_le_iff p QProb.one).mpr bounded
  have lo : LE (clippedLower center radius) p.toSignedRatio ↔ LE (sub center radius) p.toSignedRatio := by
    unfold clippedLower
    split
    · rfl
    · rename_i h
      exact ⟨fun _ => le_trans ((le_total zero (sub center radius)).resolve_left h) pLo, fun _ => pLo⟩
  have hi : LE p.toSignedRatio (clippedUpper center radius) ↔ LE p.toSignedRatio (add center radius) := by
    unfold clippedUpper
    split
    · rfl
    · rename_i h
      exact ⟨fun _ => le_trans pHi ((le_total (add center radius) one).resolve_left h), fun _ => pHi⟩
  have lowerNeg : Equiv (neg (sub center radius)) (add (neg center) radius) :=
    equiv_trans (neg_add _ _) (add_congr (equiv_refl _) (neg_neg _))
  unfold Contains symmetric
  rw [← toSignedRatio_le_iff, ← toSignedRatio_le_iff,
    le_congr (massProbability_spec _ (lower_nonnegative _ _)) (equiv_refl _),
    le_congr (equiv_refl _) (massProbability_spec _ (upper_nonnegative _ _ centerLo width)),
    lo, hi, ← neg_le_neg_iff, le_congr (equiv_refl _) lowerNeg]
  exact and_comm

end Symmetric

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
