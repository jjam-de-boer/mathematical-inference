import Thesis.Probability.Distros.EntropyFibreConditioning
import Thesis.Probability.ExactLogConvex
import Thesis.Probability.Distros.RelativeEntropyRefinement

/-!
# Comparing actual conditional laws within a semantic class

The algebraic remainder in the quotient chain rule is exactly the
probability-weighted KL of the actual conditionals. This identifies the
information lost by forgetting an encoding. The loss is nonnegative,
and at a live class it is zero exactly when its two conditionals agree.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

theorem fibreConditional_pmf (law : Distro A) (f : A → B) (b : B)
    (live : law.record.EventPositive (fibreEvidence f b)) (cell : A) (inside : f cell = b) :
    QProb.Equiv ((fibreConditional law f b live).pmf cell)
      (QProb.div (law.pmf cell) (law.record.probVal (fibreEvidence f b)) live) := by
  have equation := law.record.conditionOn_probVal (fibreEvidence f b) (singletonEvent cell) live
  rw [fibre_event_eq f b cell inside] at equation
  exact equation

private theorem conditionalDominance (p q : Distro A) (f : A → B) (source : EntropyGrid A)
    (dominated : p.GridAbsolutelyContinuous q source) (b : B)
    (pLive : p.record.EventPositive (fibreEvidence f b)) (qLive : q.record.EventPositive (fibreEvidence f b)) :
    (fibreConditional p f b pLive).GridAbsolutelyContinuous (fibreConditional q f b qLive) (fibreGrid source f b) := by
  intro cell member live
  have inside : f cell = b := of_decide_eq_true (List.mem_filter.mp member).2
  have observed := (QProb.equiv_num_pos_iff (fibreConditional_pmf p f b pLive cell inside)).mp live
  have pPositive := Nat.pos_of_mul_pos_right observed
  have qPositive := dominated cell (List.mem_filter.mp member).1 pPositive
  exact (QProb.equiv_num_pos_iff (fibreConditional_pmf q f b qLive cell inside)).mpr
    (Nat.mul_pos qPositive q.record.den_pos)

theorem fibre_reference_live (p q : Distro A) (source : EntropyGrid A) (f : A → B) (b : B)
    (dominated : p.GridAbsolutelyContinuous q source)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ source.cells))
    (live : p.record.EventPositive (fibreEvidence f b)) :
    q.record.EventPositive (fibreEvidence f b) := by
  let target : EntropyGrid B := ⟨[b], by simp⟩
  have mapped := p.map_gridAbsolutelyContinuous q f source target pSupport qSupport dominated
    b (List.mem_cons_self ..)
  exact (QProb.equiv_num_pos_iff (q.map_pmf f b)).mp
    (mapped ((QProb.equiv_num_pos_iff (p.map_pmf f b)).mpr live))

/-- The nonzero-weight block in the chain rule compares supported
conditionals, rather than raw subprobability restrictions. -/
theorem Distro.weightedConditionalKL_live (p q : Distro A) (source : EntropyGrid A)
    (f : A → B) (b : B)
    (dominated : p.GridAbsolutelyContinuous q source)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ source.cells))
    (pLive : p.record.EventPositive (fibreEvidence f b)) (qLive : q.record.EventPositive (fibreEvidence f b)) :
    ExactLog.Equiv (weightedConditionalKL (p.fiberMassPairs q source f b))
      (ExactLog.scaleRatio (p.record.probVal (fibreEvidence f b))
        ((fibreConditional p f b pLive).relativeEntropyOnSupport (fibreConditional q f b qLive)
          (fibreGrid source f b) (fibreConditional_support p f source pSupport b pLive)
          (fibreConditional_support q f source qSupport b qLive)
          (conditionalDominance p q f source dominated b pLive qLive))) := by
  let cells := source.fiber f b
  let pairs := p.fiberMassPairs q source f b
  let totalP := QProb.listSum (pairs.map Prod.fst)
  let totalQ := QProb.listSum (pairs.map Prod.snd)
  have pMass : QProb.Equiv totalP (p.record.probVal (fibreEvidence f b)) := by
    simpa only [totalP, pairs, fiberMassPairs, List.map_map, Function.comp_def] using
      fibre_probability p f source pSupport b
  have qMass : QProb.Equiv totalQ (q.record.probVal (fibreEvidence f b)) := by
    simpa only [totalQ, pairs, fiberMassPairs, List.map_map, Function.comp_def] using
      fibre_probability q f source qSupport b
  have hp := (QProb.equiv_num_pos_iff pMass).mpr pLive
  have hq := (QProb.equiv_num_pos_iff qMass).mpr qLive
  change ExactLog.Equiv (weightedConditionalKL pairs) _
  unfold weightedConditionalKL
  rw [dif_pos hp, dif_pos hq]
  apply ExactLog.scaleRatio_congr pMass
  refine ExactLog.equiv_trans ?_ (ExactLog.equiv_symm
    ((fibreConditional p f b pLive).relativeEntropyOnSupport_eq_gridSum
      (fibreConditional q f b qLive) (fibreGrid source f b) _ _ _))
  simp only [finiteKLSum, pairs, fiberMassPairs, List.map_map, Function.comp_def, fibreGrid]
  apply ExactLog.listSum_map_congr
  intro cell listed
  have inside : f cell = b := of_decide_eq_true (List.mem_filter.mp listed).2
  have observed := QProb.equiv_trans (QProb.div_congr (QProb.equiv_refl (p.pmf cell)) pMass hp pLive)
    (QProb.equiv_symm (fibreConditional_pmf p f b pLive cell inside))
  have reference := QProb.equiv_trans (QProb.div_congr (QProb.equiv_refl (q.pmf cell)) qMass hq qLive)
    (QProb.equiv_symm (fibreConditional_pmf q f b qLive cell inside))
  exact finiteKLTerm_congr
    (by simpa only [totalP, pairs, fiberMassPairs, List.map_map, Function.comp_def] using observed)
    (by simpa only [totalQ, pairs, fiberMassPairs, List.map_map, Function.comp_def] using reference)

theorem Distro.weightedConditionalKL_null (p q : Distro A) (source : EntropyGrid A)
    (f : A → B) (b : B) (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (null : ¬ p.record.EventPositive (fibreEvidence f b)) :
    weightedConditionalKL (p.fiberMassPairs q source f b) = ExactLog.zero := by
  have mass : QProb.Equiv (QProb.listSum ((p.fiberMassPairs q source f b).map Prod.fst))
      (p.record.probVal (fibreEvidence f b)) := by
    simpa only [fiberMassPairs, List.map_map, Function.comp_def] using fibre_probability p f source pSupport b
  exact dif_neg (fun live => null ((QProb.equiv_num_pos_iff mass).mp live))

theorem Distro.weightedConditionalKL_nonnegative (p q : Distro A) (source : EntropyGrid A)
    (f : A → B) (b : B) (dominated : p.GridAbsolutelyContinuous q source)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ source.cells)) :
    ExactLog.LE ExactLog.zero (weightedConditionalKL (p.fiberMassPairs q source f b)) := by
  by_cases live : p.record.EventPositive (fibreEvidence f b)
  · have qLive := fibre_reference_live p q source f b dominated pSupport qSupport live
    have split := p.weightedConditionalKL_live q source f b dominated pSupport qSupport live qLive
    exact (ExactLog.le_congr (ExactLog.equiv_refl _) split).mpr (ExactLog.scaleRatio_nonnegative _
      ((fibreConditional p f b live).relativeEntropyOnSupport_nonnegative
        (fibreConditional q f b qLive) (fibreGrid source f b) _ _ _))
  · rw [p.weightedConditionalKL_null q source f b pSupport live]
    exact ExactLog.le_refl _

/-- Equality in the nonzero class term is equality of the entire
conditional law. This supplies the equality test for a reference lift. -/
theorem Distro.weightedConditionalKL_zero_iff (p q : Distro A) (source : EntropyGrid A)
    (f : A → B) (b : B) (dominated : p.GridAbsolutelyContinuous q source)
    (pSupport : p.AlmostSurely (fun cell => cell ∈ source.cells))
    (qSupport : q.AlmostSurely (fun cell => cell ∈ source.cells))
    (pLive : p.record.EventPositive (fibreEvidence f b)) (qLive : q.record.EventPositive (fibreEvidence f b)) :
    ExactLog.Equiv (weightedConditionalKL (p.fiberMassPairs q source f b)) ExactLog.zero ↔
      (fibreConditional p f b pLive).SameLaw (fibreConditional q f b qLive) := by
  have form := p.weightedConditionalKL_live q source f b dominated pSupport qSupport pLive qLive
  have zero := ExactLog.scaleRatio_zero_value (p.record.probVal (fibreEvidence f b))
  have zeroCriterion := (fibreConditional p f b pLive).relativeEntropyOnSupport_zero_iff
    (fibreConditional q f b qLive) (fibreGrid source f b)
    (fibreConditional_support p f source pSupport b pLive)
    (fibreConditional_support q f source qSupport b qLive)
    (conditionalDominance p q f source dominated b pLive qLive)
  have equality := (ExactLog.scaleRatio_equiv_iff (p.record.probVal (fibreEvidence f b)) pLive _ ExactLog.zero).trans
    zeroCriterion
  exact ⟨fun same => equality.mp (ExactLog.equiv_trans (ExactLog.equiv_symm form)
      (ExactLog.equiv_trans same (ExactLog.equiv_symm zero))),
    fun same => ExactLog.equiv_trans form (ExactLog.equiv_trans (equality.mpr same) zero)⟩

end Thesis.Probability.Distros
