import Thesis.Probability.Distros.SharedSeedTransferTaylor

/-!
The bilinear term can gain from outgoing transfers and loses from
incoming transfers. Only the rejecting peak can contribute at cubic
order. Rejection elsewhere is quadratic, and total accepted transfer
is quadratic, so its contribution is fourth order. The pure squared
transfer term is also fourth order.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProduct FiniteProbRecord

local instance transferEstimatesWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem sum_only_one {A : Type u} [DecidableEq A] (cells : List A) (distinct : cells.Nodup)
    (label : A) (included : label ∈ cells) (value : ConstructiveReal) :
    Equiv (listSum (cells.map fun x => if x = label then value else zero)) value := by
  induction cells with
  | nil => exact False.elim (List.not_mem_nil included)
  | cons head rest ih =>
    have data := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp included with here | later
    · subst head
      have empty := listSum_map_congr rest (fun x => if x = label then value else zero) (fun _ => zero)
        (fun x listed => by
          have apart : x ≠ label := fun same => data.1 (same ▸ listed)
          change Equiv (if x = label then value else zero) zero
          rw [if_neg apart]
          exact equiv_refl _)
      have allZero := EntropyTaylor.listSum_const rest zero
      change Equiv (add (if label = label then value else zero) _) value
      rw [if_pos rfl]
      exact equiv_trans (add_congr (equiv_refl _) (equiv_trans empty (equiv_trans allZero (mul_zero _)))) (add_zero _)
    · have apart : head ≠ label := fun same => data.1 (same.symm ▸ later)
      change Equiv (add (if head = label then value else zero) _) value
      rw [if_neg apart]
      exact equiv_trans (zero_add _) (ih data.2 later)

/-- Bound the signed rejection–transfer bilinear term. Only the
chosen peak uses the full rejection budget. All other cells have
the stated smaller bound `outside`. -/
theorem rejection_cross_le_peak (peak : Word n) (listed : peak ∈ code.grid.cells)
    (outside : QProb)
    (each : ∀ word ∈ code.grid.cells, word ≠ peak → QProb.LE (code.rejectionAt model word) outside) :
    let R := fun cell => qreal (code.rejectionAt model cell)
    LE (listSum (code.grid.cells.map (fun x => mul (R x) (code.netTransfer model x))))
      (add (mul (qreal (code.rejection model)) (qreal (code.transferFrom model peak)))
        (mul (qreal outside) (qreal (code.transfer model)))) := by
  let cells := code.grid.cells
  let R := fun x => qreal (code.rejectionAt model x)
  let o := fun x => qreal (code.transferFrom model x)
  let i := fun x => qreal (code.transferTo model x)
  let D := qreal (code.rejection model)
  let U := code.netTransfer model
  let peakTerm := mul D (o peak)
  let tail := fun cell => mul (qreal outside) (o cell)
  let leading := fun cell => if cell = peak then peakTerm else zero
  have point (cell : Word n) (member : cell ∈ cells) : LE (mul (R cell) (U cell))
      (add (leading cell) (tail cell)) := by
    have nonnegR : LE zero (R cell) := qreal_le (QProb.zero_le _)
    have nonnegO : LE zero (o cell) := qreal_le (QProb.zero_le _)
    have nonnegI : LE zero (i cell) := qreal_le (QProb.zero_le _)
    have cut : LE (U cell) (o cell) := by
      have zeroNeg : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (add_zero zero))
      exact (le_congr (equiv_refl _) (equiv_trans (add_congr (equiv_refl _) zeroNeg) (add_zero _))).mp
        (add_le_add (le_refl (o cell)) ((neg_le_neg_iff zero _).mpr nonnegI))
    have reduced := mul_le_mul_nonnegative nonnegR cut
    by_cases same : cell = peak
    · subst cell
      have budget : QProb.LE (code.rejectionAt model peak) (code.rejection model) :=
        QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
          (QProb.le_listSum_of_mem _ (List.mem_map_of_mem listed))
      have first := le_trans reduced (mul_le_mul_nonnegative_right nonnegO (qreal_le budget))
      change LE _ (add (if peak = peak then peakTerm else zero) (tail peak))
      rw [if_pos rfl]
      exact le_trans first ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl peakTerm)
        (mul_nonnegative (qreal_le (QProb.zero_le outside)) nonnegO)))
    · change LE _ (add (if cell = peak then peakTerm else zero) (tail cell))
      rw [if_neg same]
      exact (le_congr (equiv_refl _) (equiv_symm (zero_add _))).mp
        (le_trans reduced (mul_le_mul_nonnegative_right nonnegO (qreal_le (each cell member same))))
  have compared := listSum_map_mono cells _ _ point
  have transferTotal : Equiv (listSum (cells.map o)) (qreal (code.transfer model)) := by
    have sums := EntropyTaylor.listSum_of_qprob (cells.map (code.transferFrom model))
    rw [List.map_map] at sums
    exact equiv_trans sums (qreal_equiv (code.transferFrom_sum model))
  have factored := mul_listSum (qreal outside) (cells.map o)
  rw [List.map_map] at factored
  exact (le_congr (equiv_refl _) (equiv_trans (listSum_map_add cells leading tail)
    (add_congr (sum_only_one cells code.grid.distinct peak listed peakTerm)
      (equiv_trans (equiv_symm factored) (mul_congr (equiv_refl _) transferTotal))))).mp compared

/-- The sum of squares of the signed transfers is at most `N T²`,
where `T` is the total probability of an accepted moved word. -/
theorem netTransfer_square_sum_le :
    let N := qreal (QProb.ofNat code.grid.cells.length)
    let T := qreal (code.transfer model)
    LE (listSum (code.grid.cells.map (fun cell => mul (code.netTransfer model cell) (code.netTransfer model cell))))
      (mul N (mul T T)) := by
  let τ := qreal (code.transfer model)
  have terms := listSum_map_mono code.grid.cells _ (fun _ => mul τ τ) (fun cell _ =>
    square_le_of_two_sided (code.netTransfer_bounded model cell).1 (code.netTransfer_bounded model cell).2)
  exact (le_congr (equiv_refl _) (EntropyTaylor.listSum_const code.grid.cells (mul τ τ))).mp terms

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
