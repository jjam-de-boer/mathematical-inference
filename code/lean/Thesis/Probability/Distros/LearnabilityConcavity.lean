import Thesis.Probability.Distros.StochasticLearnability

/-!
For a finite stochastic experiment the transcript law of every
attained information-maximizing prior is unique. This can hold even
when several distinct class masses induce that law. Duplicate
hypotheses with the same transcript row always leave a free split.
-/

namespace Thesis.Probability.Distros.StochasticStudy

open FiniteProbRecord

variable {H : Type u} {Y : Type v} (study : StochasticStudy H Y)

private def half : QProb := ⟨1, 2, by decide⟩

private def midpoint (p q : Distro H) : Distro H := p.mixture q 1 1 (by decide)

private def weighted (prior : Distro H) (entry : H × Nat) : QProb :=
  ⟨entry.2, prior.record.den, prior.record.den_pos⟩

private theorem left_weight (p q : Distro H) (entry : H × Nat) :
    QProb.Equiv (weighted (midpoint p q) (entry.1, q.record.den * entry.2))
      (QProb.mul half (weighted p entry)) := by
  simp only [weighted, midpoint, Distro.mixture, FiniteProbRecord.mixture, half, QProb.Equiv, QProb.mul, Nat.one_mul, show 1+1 = 2 from rfl]
  ac_rfl

private theorem right_weight (p q : Distro H) (entry : H × Nat) :
    QProb.Equiv (weighted (midpoint p q) (entry.1, p.record.den * entry.2))
      (QProb.mul half (weighted q entry)) := by
  simp only [weighted, midpoint, Distro.mixture, FiniteProbRecord.mixture, half, QProb.Equiv, QProb.mul, Nat.one_mul, show 1+1 = 2 from rfl]
  ac_rfl

private theorem normalized_output (prior : Distro H) (event : Event Y) :
    QProb.Equiv ((study.output prior).record.probVal event)
      (QProb.listSum (prior.record.atoms.map fun entry =>
        QProb.mul (weighted prior entry) ((study.row entry.1).record.probVal event))) := by
  let install := fun h => (study.row h).record
  let items := RecordMixture.sampledTickets prior.record install
  have total := RecordMixture.sampledTickets_total prior.record install
  refine QProb.equiv_trans (RecordMixture.ofTickets_event_normalized items (total.symm ▸ prior.record.den_pos) event) ?_
  simp only [items, RecordMixture.sampledTickets, List.map_map, Function.comp_def]
  apply QProb.listSum_map_congr
  intro entry
  apply QProb.mul_congr _ (QProb.equiv_refl _)
  change QProb.Equiv ⟨entry.2, RecordMixture.totalTickets items, total.symm ▸ prior.record.den_pos⟩ (weighted prior entry)
  simp only [QProb.Equiv, weighted, show RecordMixture.totalTickets items = prior.record.den from total]

theorem midpoint_output (p q : Distro H) :
    (study.output (midpoint p q)).SameLaw ((study.output p).mixture (study.output q) 1 1 (by decide)) := by
  intro event
  refine QProb.equiv_trans (study.normalized_output (midpoint p q) event) ?_
  refine QProb.equiv_symm (QProb.equiv_trans
    ((study.output p).record.mixture_probVal (study.output q).record 1 1 (by decide) event)
    (QProb.equiv_trans (QProb.weightedPair_eq_sum 1 1 (by decide) _ _ ) ?_))
  have pExpand := study.normalized_output p event
  have qExpand := study.normalized_output q event
  refine QProb.equiv_trans (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) pExpand)
    (QProb.mul_congr (QProb.equiv_refl _) qExpand)) ?_
  have pScaled := QProb.mul_listSum half (p.record.atoms.map fun entry =>
    QProb.mul (weighted p entry) ((study.row entry.1).record.probVal event))
  have qScaled := QProb.mul_listSum half (q.record.atoms.map fun entry =>
    QProb.mul (weighted q entry) ((study.row entry.1).record.probVal event))
  refine QProb.equiv_trans (QProb.add_congr pScaled qScaled) ?_
  simp only [midpoint, Distro.mixture, FiniteProbRecord.mixture, Nat.one_mul, List.map_append,
    List.map_map, Function.comp_def]
  refine QProb.equiv_trans ?_ (QProb.equiv_symm (QProb.listSum_append _ _))
  apply QProb.add_congr
  · apply QProb.listSum_map_congr
    intro entry
    exact QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.mul_congr
      (QProb.equiv_symm (left_weight p q entry)) (QProb.equiv_refl _))
  · apply QProb.listSum_map_congr
    intro entry
    exact QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) (QProb.mul_congr
      (QProb.equiv_symm (right_weight p q entry)) (QProb.equiv_refl _))

variable [DecidableEq Y]

private def average (x y : ExactLog) : ExactLog :=
  ExactLog.add (ExactLog.scaleRatio half x) (ExactLog.scaleRatio half y)

theorem midpoint_conditionalEntropy (p q : Distro H) :
    ExactLog.Equiv (study.conditionalEntropy (midpoint p q))
      (average (study.conditionalEntropy p) (study.conditionalEntropy q)) := by
  have pScaled := ExactLog.listSum_scaleRatio (p.record.atoms.map fun entry =>
    ExactLog.scaleRatio (weighted p entry) ((study.row entry.1).entropy study.grid (study.supports entry.1))) half
  have qScaled := ExactLog.listSum_scaleRatio (q.record.atoms.map fun entry =>
    ExactLog.scaleRatio (weighted q entry) ((study.row entry.1).entropy study.grid (study.supports entry.1))) half
  refine ExactLog.equiv_trans ?_ (ExactLog.add_congr pScaled qScaled)
  simp only [conditionalEntropy, midpoint, Distro.mixture, FiniteProbRecord.mixture, Nat.one_mul,
    List.map_append, List.map_map, Function.comp_def, ExactLog.listSum_append, ExactLog.scaleRatio_mul]
  apply ExactLog.add_congr
  · apply ExactLog.listSum_map_congr
    intro entry _
    exact ExactLog.scaleRatio_weight_congr (left_weight p q entry) _
  · apply ExactLog.listSum_map_congr
    intro entry _
    exact ExactLog.scaleRatio_weight_congr (right_weight p q entry) _

private theorem avg_sub (a b c d : ExactLog) :
    ExactLog.Equiv (average (ExactLog.sub a c) (ExactLog.sub b d))
      (ExactLog.sub (average a b) (average c d)) := by
  unfold average ExactLog.sub
  refine ExactLog.equiv_trans (ExactLog.add_congr
    (ExactLog.scaleRatio_add_value _ _ _) (ExactLog.scaleRatio_add_value _ _ _)) ?_
  rw [ExactLog.scaleRatio_neg, ExactLog.scaleRatio_neg, ExactLog.neg_add]
  exact ExactLog.add_four _ _ _ _

/-- Among attained optima in a midpoint-closed class, the induced
transcript law is forced. The statement applies to rational priors
even when the unconstrained optimum exists only in the completion. -/
theorem maximizing_output_unique (admitted : Distro H → Prop)
    (closed : ∀ p q, admitted p → admitted q → admitted (midpoint p q))
    (p q : Distro H) (pValid : admitted p) (qValid : admitted q)
    (pBest : ∀ r, admitted r → ExactLog.LE (study.gain r) (study.gain p))
    (qBest : ∀ r, admitted r → ExactLog.LE (study.gain r) (study.gain q)) :
    (study.output p).SameLaw (study.output q) := by
  let m := midpoint p q
  let a := (study.output p).entropy study.grid (study.output_support p)
  let b := (study.output q).entropy study.grid (study.output_support q)
  let c := study.conditionalEntropy p
  let d := study.conditionalEntropy q
  have eqGain : ExactLog.Equiv (study.gain q) (study.gain p) :=
    (ExactLog.equiv_iff_le _ _).mpr ⟨pBest q qValid, qBest p pValid⟩
  have sameAvg : ExactLog.Equiv (average (study.gain p) (study.gain q)) (study.gain p) :=
    ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.scaleRatio_value_congr half eqGain))
      (ExactLog.convexPair_constant 1 1 (by decide) (study.gain p))
  have optimum := pBest m (closed p q pValid qValid)
  have adjusted := (ExactLog.le_congr
    (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.neg_congr (study.midpoint_conditionalEntropy p q)))
    (ExactLog.equiv_trans (ExactLog.equiv_symm sameAvg) (avg_sub a b c d))).mp optimum
  have reverse := (ExactLog.add_le_add_right_iff _ _ (ExactLog.neg (average c d))).mp adjusted
  let mix := (study.output p).mixture (study.output q) 1 1 (by decide)
  have outputMatches := Distro.entropy_sameLaw (study.midpoint_output p q) study.grid (study.output_support m)
    ((study.output p).mixture_support (study.output q) 1 1 (by decide) _ (study.output_support p) (study.output_support q))
  have upper := (ExactLog.le_congr outputMatches (ExactLog.equiv_refl _)).mp reverse
  have compare := (study.output p).entropy_mixture_comparison (study.output q) study.grid
    (study.output_support p) (study.output_support q) 1 1 (by decide) (by decide) (by decide)
  exact compare.2.mp ((ExactLog.equiv_iff_le _ _).mpr ⟨compare.1, upper⟩)

end Thesis.Probability.Distros.StochasticStudy
