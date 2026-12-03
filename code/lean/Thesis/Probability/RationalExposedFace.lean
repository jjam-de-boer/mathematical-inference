import Thesis.Probability.FiniteRecordConsistencyBounds
import Thesis.Probability.RationalNorm
import Thesis.Probability.Distros.EntropyContinuity

/-!
# An exact rational rate for approaching a leading face

A nonnegative integer cost assigns zero to the selected face and at
least one to every other retained tuple. Starting from a finite base
record, the rational path tilts a cell of cost c by (1/k)^c. The
implementation clears all powers to the common cost cap. No logarithm,
limit object or real-number comparison enters the returned record.

If the starting weights are evidence masses times products of positive
district weights, costs obtained by adding local costs across districts
give this path after conditioning. The common per-district normalizers
cancel. The theorem below bounds the total probability outside the
selected face, even when the evidence in the original product becomes
arbitrarily small.
-/

namespace Thesis.Probability.FiniteProbRecord

/-- The leading cells of a nonnegative cost. -/
def exposedFace (cost : A → Nat) : Event A := fun x => decide (cost x = 0)
/-- The complement of the leading cells. -/
private def outside (cost : A → Nat) : Event A := fun x => !exposedFace cost x

private def tiltedAtoms (atoms : List (A × Nat)) (cost : A → Nat) (cap k : Nat) : List (A × Nat) :=
  atoms.map (fun cell => (cell.1, cell.2 * k ^ (cap - cost cell.1)))

private theorem face_mass (atoms : List (A × Nat)) (cost : A → Nat) (cap k : Nat) :
    eventMass (tiltedAtoms atoms cost cap k) (exposedFace cost) = k ^ cap * eventMass atoms (exposedFace cost) := by
  induction atoms with
  | nil => simp [tiltedAtoms, eventMass]
  | cons cell atoms ih =>
      have same : tiltedAtoms (cell :: atoms) cost cap k =
          (cell.1, cell.2 * k ^ (cap - cost cell.1)) :: tiltedAtoms atoms cost cap k := rfl
      rw [same]
      by_cases leading : cost cell.1 = 0
      · simp only [eventMass, exposedFace, leading, decide_true, if_true, Nat.sub_zero]
        rw [ih, Nat.mul_add]
        ac_rfl
      · simpa only [eventMass, exposedFace, leading, decide_false, Bool.false_eq_true, if_false] using ih

private theorem k_mul_outside_mass (atoms : List (A × Nat)) (cost : A → Nat) (cap k : Nat)
    (positive : 0 < k) (bounded : ∀ cell ∈ atoms, cost cell.1 ≤ cap) :
    k * eventMass (tiltedAtoms atoms cost cap k) (outside cost) ≤
      k ^ cap * eventMass atoms (outside cost) := by
  induction atoms with
  | nil => simp [tiltedAtoms, eventMass]
  | cons cell atoms ih =>
      have same : tiltedAtoms (cell :: atoms) cost cap k =
          (cell.1, cell.2 * k ^ (cap - cost cell.1)) :: tiltedAtoms atoms cost cap k := rfl
      rw [same]
      have tail := ih (fun atom listed => bounded atom (List.mem_cons_of_mem _ listed))
      by_cases leading : cost cell.1 = 0
      · simpa only [eventMass, outside, exposedFace, leading, decide_true, Bool.not_true, Bool.false_eq_true, if_false] using tail
      · have costPositive : 0 < cost cell.1 := Nat.pos_of_ne_zero leading
        have costBound := bounded cell (List.mem_cons_self ..)
        have powerBound : k * k ^ (cap - cost cell.1) ≤ k ^ cap := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
          exact Nat.pow_le_pow_right positive (by omega)
        have head : k * (cell.2 * k ^ (cap - cost cell.1)) ≤ k ^ cap * cell.2 := by
          have bound := Nat.mul_le_mul_right cell.2 powerBound
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bound
        simp only [eventMass, outside, exposedFace, leading, decide_false, Bool.not_false, if_true, Nat.mul_add]
        exact Nat.add_le_add head tail

/-- Rational reweighting by (1/k)^cost on the original labels. The
positive face mass ensures a positive normalizer for every k ≥ 1. -/
def exposedFacePath (base : FiniteProbRecord A) (cost : A → Nat) (cap k : Nat) (positive : 0 < k)
    (facePositive : base.EventPositive (exposedFace cost)) : FiniteProbRecord A where
  atoms := tiltedAtoms base.atoms cost cap k
  den := totalMass (tiltedAtoms base.atoms cost cap k)
  den_pos := by
    have leading : 0 < eventMass (tiltedAtoms base.atoms cost cap k) (exposedFace cost) := by
      rw [face_mass]
      exact Nat.mul_pos (Nat.pow_pos positive) facePositive
    exact Nat.lt_of_lt_of_le leading (eventMass_le_totalMass _ _)
  total_mass := rfl

theorem exposedFacePath_atoms (base : FiniteProbRecord A) (cost : A → Nat) (cap k : Nat) (positive : 0 < k)
    (facePositive : base.EventPositive (exposedFace cost)) :
    (base.exposedFacePath cost cap k positive facePositive).atoms =
      base.atoms.map (fun cell => (cell.1, cell.2 * k ^ (cap - cost cell.1))) := rfl

/-- The probability outside the face is at most B/(kA), where A and B
are the original face and off-face atom totals. It is an exact rational
bound uniform over every event supported outside the face. -/
theorem exposedFacePath_offFace_bound (base : FiniteProbRecord A) (cost : A → Nat) (cap k : Nat) (positive : 0 < k)
    (facePositive : base.EventPositive (exposedFace cost)) (bounded : ∀ cell ∈ base.atoms, cost cell.1 ≤ cap) :
    QProb.LE ((base.exposedFacePath cost cap k positive facePositive).probVal (outside cost))
      ⟨eventMass base.atoms (outside cost), k * eventMass base.atoms (exposedFace cost), Nat.mul_pos positive facePositive⟩ := by
  let atoms := tiltedAtoms base.atoms cost cap k
  let A := eventMass base.atoms (exposedFace cost)
  let B := eventMass base.atoms (outside cost)
  change eventMass atoms (outside cost) * (k * A) ≤ B * totalMass atoms
  calc
    _ = (k * eventMass atoms (outside cost)) * A := by ac_rfl
    _ ≤ (k ^ cap * B) * A := Nat.mul_le_mul_right _ (k_mul_outside_mass base.atoms cost cap k positive bounded)
    _ = B * (k ^ cap * A) := by ac_rfl
    _ = B * eventMass atoms (exposedFace cost) := by rw [face_mass]
    _ ≤ B * totalMass atoms := Nat.mul_le_mul_left _ (eventMass_le_totalMass _ _)

theorem exposedFacePath_facePositive (base : FiniteProbRecord A) (cost : A → Nat) (cap k : Nat) (positive : 0 < k)
    (facePositive : base.EventPositive (exposedFace cost)) :
    (base.exposedFacePath cost cap k positive facePositive).EventPositive (exposedFace cost) := by
  change 0 < eventMass (tiltedAtoms base.atoms cost cap k) (exposedFace cost)
  rw [face_mass]
  exact Nat.mul_pos (Nat.pow_pos positive) facePositive

private theorem tilted_inside (atoms : List (A × Nat)) (cost : A → Nat) (cap k : Nat) (event : Event A) :
    eventMass (tiltedAtoms atoms cost cap k) (fun x => exposedFace cost x && event x) =
      k ^ cap * eventMass atoms (fun x => exposedFace cost x && event x) := by
  induction atoms with
  | nil => simp [tiltedAtoms, eventMass]
  | cons cell atoms ih =>
      have same : tiltedAtoms (cell :: atoms) cost cap k =
          (cell.1, cell.2 * k ^ (cap - cost cell.1)) :: tiltedAtoms atoms cost cap k := rfl
      rw [same]
      by_cases inFace : cost cell.1 = 0
      · cases ev : event cell.1
        · simpa only [eventMass, exposedFace, inFace, decide_true, Bool.true_and, ev, Bool.false_eq_true, if_false] using ih
        · simp only [eventMass, exposedFace, inFace, decide_true, Bool.true_and, ev, if_true, Nat.sub_zero]
          simp only [exposedFace] at ih
          rw [ih, Nat.mul_add]
          ac_rfl
      · simpa only [eventMass, exposedFace, inFace, decide_false, Bool.false_and, Bool.false_eq_true, if_false] using ih

/-- Within the selected face all relative weights are unchanged. This
holds for every event, so it remains true after any deterministic
readout. The entire off-face error is controlled by the bound above. -/
theorem exposedFacePath_onFace (base : FiniteProbRecord A) (cost : A → Nat) (cap k : Nat) (positive : 0 < k)
    (facePositive : base.EventPositive (exposedFace cost)) (event : Event A) :
    let approximate := base.exposedFacePath cost cap k positive facePositive
    let supported := base.exposedFacePath_facePositive cost cap k positive facePositive
    QProb.Equiv ((approximate.conditionOn (exposedFace cost) supported).probVal event)
      ((base.conditionOn (exposedFace cost) facePositive).probVal event) := by
  simp only [QProb.Equiv, probVal, conditionOn, eventMass_filter_event, exposedFacePath]
  rw [tilted_inside, face_mass]
  ac_rfl

/-- The probability of any event changes by at most the mass removed
when conditioning on a supported event. It can be applied to the
pullback of any outcome event through an arbitrary readout. -/
theorem conditionOn_event_within_outside (record : FiniteProbRecord A) (kept query : Event A)
    (supported : record.EventPositive kept) :
    let full := record.probVal query
    let conditional := (record.conditionOn kept supported).probVal query
    let removed := record.probVal (fun x => !kept x)
    QProb.LE full (QProb.add conditional removed) ∧ QProb.LE conditional (QProb.add full removed) := by
  let z := record.probVal kept
  let off := record.probVal (fun x => !kept x)
  let joint := record.probVal (fun x => kept x && query x)
  let given := (record.conditionOn kept supported).probVal query
  have split : QProb.Equiv (QProb.add z off) QProb.one := by
    simp only [z, off, QProb.Equiv, QProb.add, probVal, QProb.one, Nat.mul_one, Nat.one_mul]
    rw [← Nat.add_mul, eventMass_add_complement, record.total_mass]
  have reconstructed : QProb.Equiv (QProb.mul z given) joint :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (record.conditionOn_probVal kept query supported))
      (QProb.mul_div_cancel joint z supported)
  have weighted : QProb.Equiv (QProb.add joint (QProb.mul off given)) given :=
    QProb.equiv_trans (QProb.add_congr (QProb.equiv_symm reconstructed) (QProb.equiv_refl _))
      (QProb.equiv_trans (QProb.equiv_symm (QProb.add_mul_distrib z off given))
        (QProb.equiv_trans (QProb.mul_congr split (QProb.equiv_refl _)) (QProb.one_mul _)))
  have compare := record.probVal_consistency_bounds kept query query (fun _ _ => rfl)
  have joint_le_given : QProb.LE joint given :=
    QProb.le_congr reconstructed (QProb.one_mul _) (QProb.mul_le_mul (record.probVal_le_one kept) (QProb.le_refl given))
  have outsideBound : QProb.LE (QProb.mul off given) off :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
      (QProb.mul_le_mul (QProb.le_refl off) ((record.conditionOn kept supported).probVal_le_one query))
  exact ⟨QProb.le_trans compare.2 (QProb.add_le_add joint_le_given (QProb.le_refl off)),
    QProb.le_congr weighted (QProb.equiv_refl _) (QProb.add_le_add compare.1 outsideBound)⟩

/-- Uniform two-sided rational error for the face limit. The inequality
is for every outcome event, including events with zero limiting mass.
The entropy-continuity modulus then converts the singleton special
cases into an entropy tolerance on any declared finite readout grid. -/
theorem exposedFacePath_event_close (base : FiniteProbRecord A) (cost : A → Nat) (cap k : Nat) (positive : 0 < k)
    (facePositive : base.EventPositive (exposedFace cost)) (bounded : ∀ cell ∈ base.atoms, cost cell.1 ≤ cap)
    (event : Event A) :
    let approximate := (base.exposedFacePath cost cap k positive facePositive).probVal event
    let limit := (base.conditionOn (exposedFace cost) facePositive).probVal event
    let error : QProb := ⟨eventMass base.atoms (fun x => !exposedFace cost x), k * eventMass base.atoms (exposedFace cost),
      Nat.mul_pos positive facePositive⟩
    QProb.LE approximate (QProb.add limit error) ∧ QProb.LE limit (QProb.add approximate error) := by
  let approximation := base.exposedFacePath cost cap k positive facePositive
  let compared := approximation.conditionOn_event_within_outside (exposedFace cost) event
    (base.exposedFacePath_facePositive cost cap k positive facePositive)
  have close := base.exposedFacePath_offFace_bound cost cap k positive facePositive bounded
  have same := base.exposedFacePath_onFace cost cap k positive facePositive event
  exact ⟨QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr same (QProb.equiv_refl _)) compared.1)
    (QProb.add_le_add (QProb.le_refl _) close),
    QProb.le_trans (QProb.le_congr same (QProb.equiv_refl _) compared.2) (QProb.add_le_add (QProb.le_refl _) close)⟩

end Thesis.Probability.FiniteProbRecord

namespace Thesis.Probability.Distros

open FiniteProbRecord

/-- A computable rational step reaches any prescribed entropy tolerance
after a declared outcome readout. The precision uses the finite output
alphabet and the ratio of original off-face to face weight. -/
def exposedFaceEntropyStep (base : FiniteProbRecord A) (cost : A → Nat)
    (grid : EntropyGrid B) (tolerance : PositiveRatio) : Nat :=
  eventMass base.atoms (fun x => !exposedFace cost x) * (grid.continuityThreshold tolerance.toQProb).den + 1

theorem exposedFacePath_readout_entropy_close [DecidableEq B]
    (base : FiniteProbRecord A) (cost : A → Nat) (cap : Nat)
    (facePositive : base.EventPositive (exposedFace cost)) (bounded : ∀ cell ∈ base.atoms, cost cell.1 ≤ cap)
    (readout : A → B) (grid : EntropyGrid B) (complete : ∀ y, y ∈ grid.cells)
    (tolerance : PositiveRatio) (k : Nat) (later : exposedFaceEntropyStep base cost grid tolerance ≤ k)
    (positive : 0 < k) :
    let approximate : Distro B := ⟨(base.exposedFacePath cost cap k positive facePositive).map readout⟩
    let limit : Distro B := ⟨(base.conditionOn (exposedFace cost) facePositive).map readout⟩
    let h₁ := approximate.entropy grid (fun atom _ _ => complete atom.1)
    let h₂ := limit.entropy grid (fun atom _ _ => complete atom.1)
    let error := ExactLog.ofSignedRatio tolerance.toQProb.toSignedRatio
    ExactLog.LE h₁ (ExactLog.add h₂ error) ∧ ExactLog.LE h₂ (ExactLog.add h₁ error) := by
  let approximate := base.exposedFacePath cost cap k positive facePositive
  let limit := base.conditionOn (exposedFace cost) facePositive
  let raw := eventMass base.atoms (fun x => !exposedFace cost x)
  let error : QProb := ⟨raw, k * eventMass base.atoms (exposedFace cost), Nat.mul_pos positive facePositive⟩
  let threshold := grid.continuityThreshold tolerance.toQProb
  have enough : QProb.LE error threshold := by
    change raw * threshold.den ≤ 1 * (k * eventMass base.atoms (exposedFace cost))
    have step : raw * threshold.den + 1 ≤ k := later
    rw [Nat.one_mul]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ facePositive)
  have comparisons (y : B) :
      QProb.LE ((approximate.map readout).probVal (singletonEvent y))
        (QProb.add ((limit.map readout).probVal (singletonEvent y)) threshold) ∧
      QProb.LE ((limit.map readout).probVal (singletonEvent y))
        (QProb.add ((approximate.map readout).probVal (singletonEvent y)) threshold) := by
    have close := base.exposedFacePath_event_close cost cap k positive facePositive bounded
      (fun x => singletonEvent y (readout x))
    have first := QProb.equiv_symm (approximate.map_probVal readout (singletonEvent y))
    have second := QProb.equiv_symm (limit.map_probVal readout (singletonEvent y))
    exact ⟨QProb.le_congr first (QProb.add_congr second (QProb.equiv_refl _))
      (QProb.le_trans close.1 (QProb.add_le_add (QProb.le_refl _) enough)),
      QProb.le_congr second (QProb.add_congr first (QProb.equiv_refl _))
        (QProb.le_trans close.2 (QProb.add_le_add (QProb.le_refl _) enough))⟩
  exact (⟨approximate.map readout⟩ : Distro B).entropy_uniform_continuity ⟨limit.map readout⟩ grid
    (fun atom _ _ => complete atom.1) (fun atom _ _ => complete atom.1)
    tolerance.toQProb tolerance.num_pos (fun y _ => (comparisons y).1) (fun y _ => (comparisons y).2)

end Thesis.Probability.Distros
