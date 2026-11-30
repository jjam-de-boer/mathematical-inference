import Thesis.Probability.Distros.EntropySupport

/-!
# Relative entropy on the actual support of a reference law

The declared grid is the observable domain. Its distinct cells can have
zero mass in either law, independently of which atoms the records store.
On a cell of zero observed mass the KL contribution is zero. A positive
observed mass over zero reference mass makes the divergence infinite and
is reported explicitly by the executable interface.

For finite KL we restrict the grid to the positive cells of the reference.
The laws themselves are preserved. In particular, a positive reference
cell outside the observed support still contributes to normalization.
This permits reusing Gibbs nonnegativity and its exact equality case
without conditioning or renormalizing the reference.
-/

namespace Thesis.Probability.Distros

variable {A : Type u} [DecidableEq A]

/-- Finite absolute continuity on a declared grid, decided using aggregated
singleton probabilities. Both laws supply their grid support separately. -/
def Distro.GridAbsolutelyContinuous (observed reference : Distro A) (grid : EntropyGrid A) : Prop :=
  ∀ cell ∈ grid.cells, 0 < (observed.pmf cell).num → 0 < (reference.pmf cell).num

instance (observed reference : Distro A) (grid : EntropyGrid A) :
    Decidable (observed.GridAbsolutelyContinuous reference grid) :=
  inferInstanceAs (Decidable (∀ cell ∈ grid.cells, 0 < (observed.pmf cell).num → 0 < (reference.pmf cell).num))

/-- The reference's positive cells, in the order inherited from the grid.
This restriction is on labels only. -/
def Distro.positiveGrid (reference : Distro A) (grid : EntropyGrid A) : EntropyGrid A :=
  grid.restrict fun value => decide (0 < (reference.pmf value).num)

theorem Distro.mem_positiveGrid (reference : Distro A) (grid : EntropyGrid A) (value : A) :
    value ∈ (reference.positiveGrid grid).cells ↔ value ∈ grid.cells ∧ 0 < (reference.pmf value).num := by
  simp [positiveGrid, EntropyGrid.restrict]

theorem Distro.positiveGrid_positive (reference : Distro A) (grid : EntropyGrid A) :
    reference.GridPositive (reference.positiveGrid grid) :=
  fun value member => ((reference.mem_positiveGrid grid value).mp member).2

theorem Distro.GridAbsolutelyContinuous.support {observed reference : Distro A} {grid : EntropyGrid A}
    (dominated : observed.GridAbsolutelyContinuous reference grid)
    (supported : observed.AlmostSurely (fun value => value ∈ grid.cells)) :
    observed.AlmostSurely (fun value => value ∈ (reference.positiveGrid grid).cells) := by
  intro atom member positive
  have listed := supported atom member positive
  exact (reference.mem_positiveGrid grid atom.1).mpr
    ⟨listed, dominated atom.1 listed (observed.pmf_pos_of_atom atom member positive)⟩

theorem Distro.GridAbsolutelyContinuous.refl (observed : Distro A) (grid : EntropyGrid A) :
    observed.GridAbsolutelyContinuous observed grid :=
  fun _ _ positive => positive

theorem Distro.positiveGrid_support (reference : Distro A) (grid : EntropyGrid A)
    (supported : reference.AlmostSurely (fun value => value ∈ grid.cells)) :
    reference.AlmostSurely (fun value => value ∈ (reference.positiveGrid grid).cells) :=
  (Distro.GridAbsolutelyContinuous.refl reference grid).support supported

/-- Removing a reference-zero cell under absolute continuity removes only
a zero observed contribution to Shannon entropy. -/
theorem Distro.entropy_positiveGrid (observed reference : Distro A) (grid : EntropyGrid A)
    (supported : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) :
    ExactLog.Equiv
      (observed.entropy (reference.positiveGrid grid) (dominated.support supported))
      (observed.entropy grid supported) := by
  apply observed.entropy_restrict grid _ supported (dominated.support supported)
  intro value member absent
  apply Nat.eq_zero_of_not_pos
  intro positive
  have referencePositive := dominated value member positive
  simp [referencePositive] at absent

/-- Finite KL in bits under absolute continuity. It is the original KL
formula on the positive reference grid with the original PMF values. -/
def Distro.relativeEntropyOnSupport (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) : ExactLog :=
  observed.relativeEntropy reference (reference.positiveGrid grid)
    (dominated.support observedSupport) (reference.positiveGrid_support grid referenceSupport)
    (reference.positiveGrid_positive grid)

/-- A support mismatch is the infinite-KL case. It has no finite exact
logarithmic value or rational enclosure. -/
inductive RelativeEntropyResult where
  | finite (value : ExactLog)
  | supportMismatch

/-- Check absolute continuity before evaluating the finite logarithmic sum. -/
def Distro.checkRelativeEntropy (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells)) : RelativeEntropyResult :=
  if dominated : observed.GridAbsolutelyContinuous reference grid then
    .finite (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated)
  else
    .supportMismatch

theorem Distro.checkRelativeEntropy_finite (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) :
    observed.checkRelativeEntropy reference grid observedSupport referenceSupport =
      .finite (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated) := by
  simp [checkRelativeEntropy, dominated]

theorem Distro.checkRelativeEntropy_supportMismatch_iff (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells)) :
    observed.checkRelativeEntropy reference grid observedSupport referenceSupport = .supportMismatch ↔
      ¬ observed.GridAbsolutelyContinuous reference grid := by
  by_cases dominated : observed.GridAbsolutelyContinuous reference grid <;>
    simp [checkRelativeEntropy, dominated]

theorem Distro.relativeEntropyOnSupport_nonnegative (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) :
    ExactLog.LE ExactLog.zero
      (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated) :=
  observed.relativeEntropy_nonnegative reference (reference.positiveGrid grid)
    (dominated.support observedSupport) (reference.positiveGrid_support grid referenceSupport)
    (reference.positiveGrid_positive grid)

theorem Distro.relativeEntropyOnSupport_zero_iff (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) :
    ExactLog.Equiv (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated)
      ExactLog.zero ↔ observed.SameLaw reference :=
  observed.relativeEntropy_equiv_zero_iff reference (reference.positiveGrid grid)
    (dominated.support observedSupport) (reference.positiveGrid_support grid referenceSupport)
    (reference.positiveGrid_positive grid)

/-- The finite cross-entropy representation uses the full observed entropy.
Only reference-zero cells were dropped, and absolute continuity ensures
that these are also zero in the observed law. -/
theorem Distro.relativeEntropyOnSupport_cross_sub (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) :
    ExactLog.Equiv (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated)
      (ExactLog.sub (observed.crossEntropy reference (reference.positiveGrid grid) (dominated.support observedSupport)
        (reference.positiveGrid_support grid referenceSupport) (reference.positiveGrid_positive grid))
        (observed.entropy grid observedSupport)) :=
  ExactLog.equiv_trans (observed.relativeEntropy_cross_sub reference (reference.positiveGrid grid)
    (dominated.support observedSupport) (reference.positiveGrid_support grid referenceSupport)
    (reference.positiveGrid_positive grid))
    (ExactLog.add_congr (ExactLog.equiv_refl _)
      (ExactLog.neg_congr (observed.entropy_positiveGrid reference grid observedSupport dominated)))

/-- An exact-log score integrated with the aggregated singleton masses on
the supplied grid. On a supporting grid this is the score's expectation. -/
def Distro.gridLogExpectation (law : Distro A) (grid : EntropyGrid A) (score : A → ExactLog) : ExactLog :=
  ExactLog.listSum (grid.cells.map fun value => ExactLog.scaleRatio (law.pmf value) (score value))

/-- Negative log reference mass on positive cells. The zero extension is
used for finite cross-entropy comparisons under absolute continuity. The
checked KL interface still reports missing support separately. -/
def referenceLogScore (mass : QProb) : ExactLog :=
  if positive : 0 < mass.num then crossEntropyTerm QProb.one mass positive else ExactLog.zero

theorem referenceLogScore_congr {p q : QProb} (same : QProb.Equiv p q) :
    ExactLog.Equiv (referenceLogScore p) (referenceLogScore q) := by
  by_cases positive : 0 < p.num
  · have qPositive := (QProb.equiv_num_pos_iff same).mp positive
    simp only [referenceLogScore, dif_pos positive, dif_pos qPositive]
    exact crossEntropyTerm_congr (QProb.equiv_refl _) same positive qPositive
  · have qNotPositive := fun h => positive ((QProb.equiv_num_pos_iff same).mpr h)
    simp only [referenceLogScore, dif_neg positive, dif_neg qNotPositive]
    exact ExactLog.equiv_refl _

private theorem score_reference_filter (observed reference : Distro A) (cells : List A) :
    ExactLog.Equiv
      (ExactLog.listSum ((cells.filter (fun value => decide (0 < (reference.pmf value).num))).map
        fun value => ExactLog.scaleRatio (observed.pmf value) (referenceLogScore (reference.pmf value))))
      (ExactLog.listSum (cells.map
        fun value => ExactLog.scaleRatio (observed.pmf value) (referenceLogScore (reference.pmf value)))) := by
  induction cells with
  | nil => exact ExactLog.equiv_refl _
  | cons head rest ih =>
      by_cases positive : 0 < (reference.pmf head).num
      · simp only [List.filter_cons, positive, decide_true, List.map_cons, ExactLog.listSum]
        exact ExactLog.add_congr (ExactLog.equiv_refl _) ih
      · simp only [List.filter_cons, positive, decide_false, referenceLogScore,
          List.map_cons, ExactLog.listSum] at ih ⊢
        refine ExactLog.equiv_trans ih (ExactLog.equiv_symm ?_)
        exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.scaleRatio_zero_value _) (ExactLog.equiv_refl _))
          (by rw [ExactLog.zero_add]; exact ExactLog.equiv_refl _)

/-- Finite KL is the invariant-score-friendly difference of reference
cross entropy and the observed Shannon entropy. Zero reference cells
vanish from the score sum while all original probabilities remain intact. -/
theorem Distro.relativeEntropyOnSupport_score_sub (observed reference : Distro A) (grid : EntropyGrid A)
    (observedSupport : observed.AlmostSurely (fun value => value ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells))
    (dominated : observed.GridAbsolutelyContinuous reference grid) :
    ExactLog.Equiv (observed.relativeEntropyOnSupport reference grid observedSupport referenceSupport dominated)
      (ExactLog.sub (observed.gridLogExpectation grid (referenceLogScore ∘ reference.pmf))
        (observed.entropy grid observedSupport)) := by
  refine ExactLog.equiv_trans (observed.relativeEntropyOnSupport_cross_sub reference grid
    observedSupport referenceSupport dominated) (ExactLog.add_congr ?_ (ExactLog.equiv_refl _))
  refine ExactLog.equiv_trans ?_ (score_reference_filter observed reference grid.cells)
  unfold Distro.crossEntropy
  let cells := (reference.positiveGrid grid).cells
  let score := fun value => ExactLog.scaleRatio (observed.pmf value) (referenceLogScore (reference.pmf value))
  have terms := ExactLog.listSum_map_congr cells.attach
    (fun cell => crossEntropyTerm (observed.pmf cell.val) (reference.pmf cell.val)
      (reference.positiveGrid_positive grid cell.val cell.property))
    (fun cell => score cell.val) (fun cell _ => by
      have positive := reference.positiveGrid_positive grid cell.val cell.property
      simp only [score, referenceLogScore, dif_pos positive]
      unfold crossEntropyTerm
      rw [ExactLog.scaleRatio_one]
      exact ExactLog.equiv_refl _)
  rw [List.attach_map_val (f := score)] at terms
  exact terms

end Thesis.Probability.Distros
