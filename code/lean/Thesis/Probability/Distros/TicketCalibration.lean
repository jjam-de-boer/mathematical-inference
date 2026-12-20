import Thesis.Probability.Distros.QualitativePrior

/-!
A calibration question compares an event against a fair draw from a
declared urn. The label `hits` specifies the number of successful
tickets, and `misses` is the number of other tickets. Asking whether
the event is at most as plausible as that draw, and the reverse
question, determines the rational law once all such tests are allowed.

This is an additional elicitation operation. The fair ticket reference
is supplied, and the ordinary order of the represented probabilities
gives its semantics. The theorem does not assign a reference to a bare
language of events.
-/

namespace Thesis.Probability.Distros.QualitativePrior

variable {A : Type u}

/-- The binary law of a fair draw where tickets have success labels. -/
def calibration (hits misses : Nat) (live : 0 < hits + misses) : Distro Bool :=
  ofWeightedAtoms [(true, hits), (false, misses)] live

theorem calibration_rate (hits misses : Nat) (live : 0 < hits + misses) :
    QProb.Equiv ((calibration hits misses live).record.probVal id) ⟨hits, hits + misses, live⟩ := by
  simp only [calibration, ofWeightedAtoms, FiniteProbRecord.probVal, FiniteProbRecord.totalMass,
    FiniteProbRecord.eventMass, id_eq, if_true, Bool.false_eq_true, if_false, Nat.add_zero, QProb.Equiv]

/-- Every event on a finite ticket record has a calibration of its own.
The empty and full events correspond to all losses and all wins. -/
theorem has_calibration (law : Distro A) (event : Event A) :
    ∃ (hits misses : Nat) (live : 0 < hits + misses),
      QProb.Equiv (law.record.probVal event) ((calibration hits misses live).record.probVal id) := by
  let value := law.record.probVal event
  have bounded : value.num ≤ value.den := by
    simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using (law.record.probVal_bounds event).2
  have total : value.num + (value.den - value.num) = value.den := Nat.add_sub_of_le bounded
  let live := total.symm ▸ value.den_pos
  refine ⟨value.num, value.den - value.num, live, QProb.equiv_trans ?_ (QProb.equiv_symm (calibration_rate _ _ live))⟩
  change value.num * (value.num + (value.den - value.num)) = value.num * value.den
  rw [total]

/-- The extra observable operation concerns both comparisons to each
external fair-ticket bet. Agreement within the old language alone
does not entail it. -/
def SameCalibrations (p q : Distro A) : Prop :=
  ∀ event hits misses (live : 0 < hits + misses),
    let bet := (calibration hits misses live).record.probVal id
    (QProb.LE (p.record.probVal event) bet ↔ QProb.LE (q.record.probVal event) bet) ∧
    (QProb.LE bet (p.record.probVal event) ↔ QProb.LE bet (q.record.probVal event))

/-- The extended qualitative comparison table is faithful to the law. -/
theorem sameCalibrations_iff (p q : Distro A) :
    SameCalibrations p q ↔ p.SameLaw q := by
  constructor
  · intro checks event
    obtain ⟨hits, misses, live, equal⟩ := has_calibration p event
    let bet := (calibration hits misses live).record.probVal id
    have comparison := checks event hits misses live
    have qEqual : QProb.Equiv (q.record.probVal event) bet := by
      exact Nat.le_antisymm (comparison.1.mp (QProb.le_congr (QProb.equiv_symm equal) (QProb.equiv_refl _) (QProb.le_refl _)))
        (comparison.2.mp (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm equal) (QProb.le_refl _)))
    exact QProb.equiv_trans equal (QProb.equiv_symm qEqual)
  · intro same event hits misses live
    let bet := (calibration hits misses live).record.probVal id
    exact ⟨⟨QProb.le_congr (same event) (QProb.equiv_refl _),
        QProb.le_congr (QProb.equiv_symm (same event)) (QProb.equiv_refl _)⟩,
      ⟨QProb.le_congr (QProb.equiv_refl _) (same event),
        QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (same event))⟩⟩

end Thesis.Probability.Distros.QualitativePrior
