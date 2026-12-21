import Thesis.Probability.Distros.StochasticLearnability
import Thesis.Probability.Distros.IIDCountBands

/-!
A finite experiment repeats independently at a fixed hypothesis.
Distinct transcript laws on the declared grid yield a checkable
decoder. One repeat block uses all the categorical counts. A radius
proportional to the sample size keeps distinct rows separated, while
the existing fixed-cohort bound makes the chance of decoding error
decrease as the block count grows.
-/

namespace Thesis.Probability.Distros.StochasticStudy

open FiniteProbRecord

variable {models : Nat} {Y : Type} [DecidableEq Y] (study : StochasticStudy (Fin models) Y)

def RowsSeparated : Prop :=
  ∀ i j, i ≠ j → ∃ cell ∈ study.grid.cells, ¬ QProb.Equiv ((study.row i).pmf cell) ((study.row j).pmf cell)

private def denominatorBound : Nat :=
  ((List.finRange models).map (fun i => (study.row i).record.den)).sum

private theorem atMostSum {value : Nat} {xs : List Nat} (listed : value ∈ xs) : value ≤ xs.sum := by
  induction xs with
  | nil => cases listed
  | cons head rest ih =>
    rcases List.mem_cons.mp listed with rfl | inRest
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih inRest) (Nat.le_add_left _ _)

omit [DecidableEq Y] in
private theorem denominator_le (i : Fin models) : (study.row i).record.den ≤ study.denominatorBound := by
  apply atMostSum
  exact List.mem_map_of_mem (List.mem_finRange i)

/-- The number of independent draws per block of the learner. -/
def blockSize : Nat := 2 * study.denominatorBound ^ 2 + 1

/-- Use a common count radius per repetition block. The radius is
linear in the number of blocks, so every pair remains separated. -/
def repeatDesign (blocks : Nat) (positive : 0 < blocks) : IIDCount.Design :=
  ⟨study.blockSize * blocks, Nat.mul_pos (Nat.succ_pos _) positive, blocks, positive⟩

private def bandWidth (design : IIDCount.Design) : QProb :=
  ⟨design.radius + design.radius, design.trials, design.nonempty⟩

private theorem band_diameter (design : IIDCount.Design) (count : Nat) {p q : QProb}
    (left : (design.band count).Contains p) (right : (design.band count).Contains q) :
    QProb.LE p (QProb.add q (bandWidth design)) := by
  have clips : min design.trials (count + design.radius) ≤
      min design.trials (count - design.radius) + (design.radius + design.radius) := by
    by_cases small : design.trials ≤ count - design.radius
    · rw [Nat.min_eq_left small]
      exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_add_right _ _)
    · rw [Nat.min_eq_right (Nat.le_of_not_ge small)]
      exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  have lowerBound : QProb.LE (design.band count).upper (QProb.add (design.band count).lower (bandWidth design)) := by
    apply QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm
      (QProb.add_mk_same_den design.trials design.nonempty _ _))
    exact Nat.mul_le_mul_right design.trials clips
  exact QProb.le_trans left.2 (QProb.le_trans lowerBound (QProb.add_le_add right.1 (QProb.le_refl _)))

private theorem rational_gap {p q : QProb} (size : Nat) (small : 2 * p.den * q.den < size)
    (strict : p.num * q.den < q.num * p.den) :
    ¬ QProb.LE q (QProb.add p ⟨2, size, Nat.lt_of_le_of_lt (Nat.zero_le _) small⟩) := by
  have order : p.num * q.den + 1 ≤ q.num * p.den := Nat.succ_le_of_lt strict
  have scaled := Nat.mul_le_mul_right size order
  intro incompatible
  change q.num * (p.den * size) ≤ (p.num * size + 2 * p.den) * q.den at incompatible
  have reverse : q.num * p.den * size ≤ p.num * q.den * size + 2 * p.den * q.den := by
    calc
      _ = q.num * (p.den * size) := by ac_rfl
      _ ≤ (p.num * size + 2 * p.den) * q.den := incompatible
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  rw [Nat.add_mul, Nat.one_mul] at scaled
  exact Nat.not_lt_of_ge (Nat.le_trans scaled reverse) (Nat.add_lt_add_left small _)

private theorem repeated_separation (different : study.RowsSeparated) (blocks : Nat) (positive : 0 < blocks)
    (i j : Fin models) (separated : i ≠ j) (word : List Y) :
    ¬ ((study.repeatDesign blocks positive).anyMiss (study.row i) study.grid.cells word = false ∧
       (study.repeatDesign blocks positive).anyMiss (study.row j) study.grid.cells word = false) := by
  let design := study.repeatDesign blocks positive
  obtain ⟨cell, member, mismatch⟩ := different i j separated
  let p := (study.row i).pmf cell
  let q := (study.row j).pmf cell
  intro both
  have first := (design.anyMiss_false_iff (study.row i) study.grid.cells word).mp both.1 cell member
  have second := (design.anyMiss_false_iff (study.row j) study.grid.cells word).mp both.2 cell member
  have reduced : QProb.Equiv (bandWidth design) ⟨2, study.blockSize, Nat.succ_pos _⟩ := by
    change (blocks + blocks) * study.blockSize = 2 * (study.blockSize * blocks)
    rw [Nat.two_mul, Nat.add_mul, Nat.mul_comm blocks]
  have ample {s t : Fin models} : 2 * (study.row s).record.den * (study.row t).record.den < study.blockSize := by
    have order := Nat.mul_le_mul (study.denominator_le s) (study.denominator_le t)
    apply Nat.lt_of_le_of_lt _ (Nat.lt_succ_self (2 * study.denominatorBound ^ 2))
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] using Nat.mul_le_mul_left 2 order
  have ordered := Nat.lt_or_gt_of_ne mismatch
  rcases ordered with forward | backward
  · have tooClose := band_diameter design (word.count cell) second first
    exact rational_gap study.blockSize (ample (s := i) (t := j)) forward
      (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _) reduced) tooClose)
  · have tooClose := band_diameter design (word.count cell) first second
    exact rational_gap study.blockSize (ample (s := j) (t := i)) backward
      (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _) reduced) tooClose)

/-- Pick the class whose declared singleton masses fit all bands. The
default is only used when the finite data did not admit any tested row. -/
def decodeRepeats (fallback : Fin models) (blocks : Nat) (positive : 0 < blocks) (word : List Y) : Fin models :=
  ((List.finRange models).find? (fun i => !((study.repeatDesign blocks positive).anyMiss (study.row i) study.grid.cells word))).getD fallback

theorem decoded_of_coverage (different : study.RowsSeparated) (fallback i : Fin models)
    (blocks : Nat) (positive : 0 < blocks) (word : List Y)
    (covered : (study.repeatDesign blocks positive).anyMiss (study.row i) study.grid.cells word = false) :
    study.decodeRepeats fallback blocks positive word = i := by
  let hits := fun j => !((study.repeatDesign blocks positive).anyMiss (study.row j) study.grid.cells word)
  change ((List.finRange models).find? hits).getD fallback = i
  cases result : (List.finRange models).find? hits with
  | none =>
      exact False.elim ((List.find?_eq_none.mp result) i (List.mem_finRange i) (by simp only [hits, covered, Bool.not_false]))
  | some j =>
      have success : hits j = true := List.find?_some result
      have jCovered : (study.repeatDesign blocks positive).anyMiss (study.row j) study.grid.cells word = false :=
        by
          cases report : (study.repeatDesign blocks positive).anyMiss (study.row j) study.grid.cells word
          · rfl
          · simp only [hits, report, Bool.not_true, Bool.false_eq_true] at success
      apply Decidable.byContradiction
      intro distinct
      exact study.repeated_separation different blocks positive j i distinct word ⟨jCovered, covered⟩

/-- Uniform finite error guarantee over the entire separated class
catalogue. It follows directly from the actual IID word law, rather
than an assumption of correct classification. -/
theorem decodeRepeats_error (different : study.RowsSeparated) (fallback i : Fin models)
    (blocks : Nat) (positive : 0 < blocks) :
    let design := study.repeatDesign blocks positive
    QProb.LE ((iidWordDistro (study.row i) design.trials).record.probVal
      (fun word => decide (study.decodeRepeats fallback blocks positive word ≠ i)))
      ⟨study.grid.cells.length * study.blockSize, blocks, positive⟩ := by
  let design := study.repeatDesign blocks positive
  have mustMiss (word : List Y) (wrong : decide (study.decodeRepeats fallback blocks positive word ≠ i) = true) :
      design.anyMiss (study.row i) study.grid.cells word = true := by
    cases checked : design.anyMiss (study.row i) study.grid.cells word
    · exact False.elim ((of_decide_eq_true wrong) (study.decoded_of_coverage different fallback i blocks positive word checked))
    · rfl
  refine QProb.le_trans ((iidWordDistro (study.row i) design.trials).record.probVal_mono _ _ mustMiss) ?_
  refine QProb.le_congr (QProb.equiv_refl _) ?_ (design.simultaneous (study.row i) study.grid.cells)
  simp only [IIDCount.Design.failureBound, design, repeatDesign, QProb.Equiv]
  ac_rfl

end Thesis.Probability.Distros.StochasticStudy
