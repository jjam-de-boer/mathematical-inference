import Thesis.Probability.CalibratedInformation
import Thesis.Probability.Distros.RelativeEntropyRefinement

/-!
An update objective that averages calibrated local scores with the proposed
law's ticket proportions is ordinary supported KL. This averaging and the
reference law belong to the update question. The shared calibration lives in
`CalibratedInformation`.
-/

namespace Thesis.Probability.CalibratedTicketScore

open ExactLog

variable (S : CalibratedTicketScore)

/-- Cost on a cell with two live ticket rates. On null cells, the
bounded objective will be used only after checking absolute continuity. -/
private def cellCost (observed reference : QProb) : ExactLog :=
  if hasObserved : 0 < observed.num then
    if hasReference : 0 < reference.num then
      scaleRatio observed (S.score (PositiveRatio.mul
        ⟨observed.num, observed.den, hasObserved, observed.den_pos⟩
        (PositiveRatio.inv ⟨reference.num, reference.den, hasReference, reference.den_pos⟩)))
    else zero
  else zero

private theorem cellCost_kl (observed reference : QProb) :
    Equiv (S.cellCost observed reference) (Distros.finiteKLTerm observed reference) := by
  by_cases live : 0 < reference.num
  · by_cases used : 0 < observed.num
    · simp only [cellCost, used, live, dif_pos, Distros.finiteKLTerm, relativeEntropyTerm]
      exact scaleRatio_value_congr observed (S.logarithm_forced _)
    · simp only [cellCost, used, live, dif_neg, Distros.finiteKLTerm, relativeEntropyTerm]
      exact equiv_refl _
  · by_cases used : 0 < observed.num <;>
      simp only [cellCost, used, live, dif_neg, dif_pos, Distros.finiteKLTerm] <;> exact equiv_refl _

/-- Average the calibrated local costs. The absolute-continuity witness
prevents an invented finite penalty for positive mass at a null reference cell. -/
def expectedCost {A : Type u} [DecidableEq A] (p q : Distros.Distro A) (grid : Distros.EntropyGrid A)
    (_dominated : p.GridAbsolutelyContinuous q grid) : ExactLog :=
  listSum (grid.cells.map (fun a => S.cellCost (p.pmf a) (q.pmf a)))

/-- On the supported finite class, a rule that minimizes expected
calibrated local score ranks laws exactly as KL minimization. Averaging
the cell scores is the stated selection premise here. -/
theorem expected_cost_kl {A : Type u} [DecidableEq A] (p q : Distros.Distro A) (grid : Distros.EntropyGrid A)
    (pSupport : p.AlmostSurely (fun a => a ∈ grid.cells))
    (qSupport : q.AlmostSurely (fun a => a ∈ grid.cells))
    (dominated : p.GridAbsolutelyContinuous q grid) :
    Equiv (S.expectedCost p q grid dominated)
      (p.relativeEntropyOnSupport q grid pSupport qSupport dominated) := by
  refine equiv_trans ?_ (equiv_symm (p.relativeEntropyOnSupport_eq_gridSum q grid pSupport qSupport dominated))
  unfold Distros.finiteKLSum
  rw [List.map_map]
  exact listSum_map_congr _ _ _ (fun cell _ => S.cellCost_kl (p.pmf cell) (q.pmf cell))

end Thesis.Probability.CalibratedTicketScore
