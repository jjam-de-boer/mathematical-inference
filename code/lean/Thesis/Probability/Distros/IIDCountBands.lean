import Thesis.Probability.Distros.IIDCountMoments
import Thesis.Probability.Distros.ProbabilityBands
import Thesis.Probability.FiniteRecordConsistencyBounds
import Thesis.Probability.QProbOrder

/-!
# Simultaneous rational confidence bands from an IID cohort

The radius is a fixed positive integer measured in counts. A declared
cohort of `n` independent units is read once per unit, into either one
outcome or a joint outcome. A union bound on the resulting categorical
counts gives a failure probability of at most `cells * n / radius²`.
The statement concerns repetitions of that sampling design. Downstream
solver certificates concern the population laws satisfying the bands.
-/

namespace Thesis.Probability.Distros.IIDCount

structure Design where
  trials : Nat
  nonempty : 0 < trials
  radius : Nat
  positive : 0 < radius

namespace Design

def band (design : Design) (count : Nat) : ProbabilityBand :=
  ⟨⟨min design.trials (count - design.radius), design.trials, design.nonempty⟩,
    ⟨min design.trials (count + design.radius), design.trials, design.nonempty⟩,
    QProb.le_of_same_den rfl (by
      change min design.trials (count - design.radius) ≤ min design.trials (count + design.radius)
      exact Nat.le_min_of_le_of_le (Nat.min_le_left _ _)
        (Nat.le_trans (Nat.min_le_right _ _) (by omega)))⟩

def failureBound (design : Design) (cells : Nat) : QProb :=
  ⟨cells * design.trials, design.radius * design.radius, Nat.mul_pos design.positive design.positive⟩

variable {A : Type} [DecidableEq A]

private instance (band : ProbabilityBand) (value : QProb) : Decidable (band.Contains value) :=
  inferInstanceAs (Decidable (QProb.LE band.lower value ∧ QProb.LE value band.upper))

def misses (design : Design) (law : Distro A) (category : A) : Event (List A) :=
  fun word => !(decide ((design.band (word.count category)).Contains
    (law.record.probVal (FiniteProbRecord.singletonEvent category))))

private theorem missed_mean (design : Design) (law : Distro A) (category : A) (word : List A)
    (miss : design.misses law category word = true) :
    let μ := count law category design.trials
    design.radius * design.radius * (μ.distro.record.den * μ.distro.record.den) ≤
      sqDev μ.embed (mean μ).num μ.distro.record.den word := by
  dsimp only
  let μ := count law category design.trials
  let k := word.count category
  let d := μ.distro.record.den
  let m := (mean μ).num
  let p := law.record.probVal (FiniteProbRecord.singletonEvent category)
  have equivalent : m * p.den = design.trials * p.num * d := mean_count law category design.trials
  have caps : p.num ≤ p.den := by
    simpa [QProb.LE, QProb.one, p] using law.record.probVal_le_one (FiniteProbRecord.singletonEvent category)
  have failed : ¬ (design.band k).Contains p := by
    intro holds
    change (!decide ((design.band k).Contains p)) = true at miss
    simp [holds] at miss
  have sides : k * p.den + design.radius * p.den ≤ design.trials * p.num ∨
      design.trials * p.num + design.radius * p.den ≤ k * p.den := by
    by_cases lower : min design.trials (k - design.radius) * p.den ≤ design.trials * p.num
    · have upper : ¬ design.trials * p.num ≤ min design.trials (k + design.radius) * p.den := by
        intro upper
        exact failed ⟨by simpa [QProb.LE, band, Nat.mul_comm] using lower,
          by simpa [QProb.LE, band, Nat.mul_comm] using upper⟩
      left
      have cap := Nat.mul_le_mul_left design.trials caps
      by_cases over : design.trials ≤ k + design.radius
      · exact False.elim (upper (by rw [Nat.min_eq_left over]; exact cap))
      · rw [Nat.min_eq_right (by omega)] at upper
        rw [← Nat.add_mul]
        omega
    · right
      have lowerRaw := Nat.mul_le_mul_right p.den (Nat.min_le_right design.trials (k - design.radius))
      have enough : design.radius ≤ k := by
        by_cases enough : design.radius ≤ k
        · exact enough
        · have zero : k - design.radius = 0 := by omega
          simp [zero] at lower
      have split := Nat.sub_add_cancel enough
      have expanded : (k - design.radius) * p.den + design.radius * p.den = k * p.den := by
        rw [← Nat.add_mul, split]
      omega
  have first : k * p.den + design.radius * p.den ≤ design.trials * p.num → k * d + design.radius * d ≤ m := by
    intro side
    have scaled := Nat.mul_le_mul_right d side
    apply Nat.le_of_mul_le_mul_right (c := p.den) _ p.den_pos
    rw [equivalent]
    simpa only [Nat.add_mul, Nat.mul_right_comm k d p.den, Nat.mul_right_comm design.radius d p.den] using scaled
  have second : design.trials * p.num + design.radius * p.den ≤ k * p.den → m + design.radius * d ≤ k * d := by
    intro side
    have scaled := Nat.mul_le_mul_right d side
    apply Nat.le_of_mul_le_mul_right (c := p.den) _ p.den_pos
    rw [Nat.add_mul, equivalent]
    simpa only [Nat.add_mul, Nat.mul_right_comm k d p.den, Nat.mul_right_comm design.radius d p.den] using scaled
  have absBound : design.radius * d ≤ if m ≤ k * d then k * d - m else m - k * d := by
    rcases sides with above | below
    · have bound := first above
      by_cases comparison : m ≤ k * d <;> simp only [comparison, if_true, if_false] <;> omega
    · have bound := second below
      have comparison : m ≤ k * d := by omega
      simp only [comparison, if_true]
      omega
  change design.radius * design.radius * (d * d) ≤
    (if m ≤ k * d then k * d - m else m - k * d) * (if m ≤ k * d then k * d - m else m - k * d)
  calc
    _ = (design.radius * d) * (design.radius * d) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul absBound absBound

theorem missBound (design : Design) (law : Distro A) (category : A) :
    QProb.LE ((iidWordDistro law design.trials).record.probVal (design.misses law category))
      (design.failureBound 1) := by
  let μ := count law category design.trials
  let radius := QProb.ofNat design.radius
  have estimate := chebyshev_rational μ radius design.positive
  refine QProb.le_trans (μ.distro.record.probVal_mono _ _ ?_) (QProb.le_trans estimate ?_)
  · intro word missed
    apply decide_eq_true
    simpa [radius, QProb.ofNat] using design.missed_mean law category word missed
  · have varianceBound := variance_bound law category design.trials
    change (variance μ).num * 1 ≤ design.trials * (variance μ).den at varianceBound
    simp only [failureBound, radius, QProb.LE, QProb.div, QProb.mul, QProb.ofNat, Nat.one_mul, Nat.mul_one] at varianceBound ⊢
    rw [← Nat.mul_assoc design.trials]
    exact Nat.mul_le_mul_right _ varianceBound

private theorem probUnion (record : FiniteProbRecord X) (left right : Event X) :
    QProb.LE (record.probVal (union left right)) (QProb.add (record.probVal left) (record.probVal right)) := by
  let remainder : Event X := fun point => !left point && right point
  have split : union left right = union left remainder := by
    funext point
    cases shown : left point <;> simp [union, remainder, shown]
  rw [split]
  have apart : disjoint left remainder := by
    intro point shown both
    simp [remainder, shown] at both
  apply QProb.le_congr (QProb.equiv_symm (record.probVal_union_disjoint left remainder apart)) (QProb.equiv_refl _)
  exact QProb.add_le_add (QProb.le_refl _) (record.probVal_mono remainder right
    (fun _ shown => (Bool.and_eq_true_iff.mp shown).2))

def anyMiss (design : Design) (law : Distro A) (categories : List A) : Event (List A) :=
  unionList (categories.map (design.misses law))

theorem anyMiss_false_iff (design : Design) (law : Distro A) (categories : List A) (word : List A) :
    design.anyMiss law categories word = false ↔
      ∀ category ∈ categories, (design.band (word.count category)).Contains
        (law.record.probVal (FiniteProbRecord.singletonEvent category)) := by
  induction categories with
  | nil => simp [anyMiss, unionList, bottomEvent]
  | cons category rest ih =>
    change (design.misses law category word || design.anyMiss law rest word) = false ↔ _
    rw [Bool.or_eq_false_iff, ih]
    simp [misses]

/-- Completeness of the declared category list makes this a bound for
all cells of the experimental distribution at once. -/
theorem simultaneous (design : Design) (law : Distro A) (categories : List A) :
    QProb.LE ((iidWordDistro law design.trials).record.probVal (design.anyMiss law categories))
      (design.failureBound categories.length) := by
  induction categories with
  | nil =>
    exact QProb.le_congr (QProb.equiv_symm ((iidWordDistro law design.trials).record.probVal_false))
      (QProb.equiv_refl _) (QProb.zero_le _)
  | cons category rest ih =>
    refine QProb.le_trans (probUnion _ _ _) ?_
    refine QProb.le_congr (QProb.equiv_refl _) ?_ (QProb.add_le_add (design.missBound law category) ih)
    exact QProb.equiv_trans (QProb.add_mk_same_den _ _ _ _)
      (by simp [failureBound, QProb.Equiv, Nat.succ_mul, Nat.add_comm])

end Design

end Thesis.Probability.Distros.IIDCount
