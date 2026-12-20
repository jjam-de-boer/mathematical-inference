import Thesis.Probability.Distros.EmpiricalUrnConcentration
import Thesis.Probability.Distros.RelativeEntropyGrouping

/-!
The operational divergence of a supported empirical type is exactly
the library's finite KL sum on the list of normalized colour weights.
A gap of `log₂ base` per draw gives the factor `base^sampleSize` in the
finite conditional concentration bound. The rate applies relative to
the witness available at that sample size.
-/

namespace Thesis.Probability.Distros

open ExactLog

namespace SupportedType

/-- A per-draw KL gap turns into an exponential separation between the
two normalized type likelihood costs. -/
theorem type_cost_of_gap {best other weights : List Nat} (b : SupportedType best weights)
    (o : SupportedType other weights) (nPos : 0 < best.sum) (sPos : 0 < weights.sum)
    (size : other.sum = best.sum) (base : PositiveRatio)
    (gap : LE (add (log base) (b.empiricalKL nPos sPos))
      (o.empiricalKL (size.symm ▸ nPos) sPos)) :
    PositiveRatio.LE (PositiveRatio.mul (base.pow best.sum) (b.ratio best.sum weights.sum nPos sPos))
      (o.ratio other.sum weights.sum (size.symm ▸ nPos) sPos) := by
  let rb := b.ratio best.sum weights.sum nPos sPos
  let ro := o.ratio other.sum weights.sum (size.symm ▸ nPos) sPos
  have divide_add (x y : ExactLog) :
      Equiv (divideNat (add x y) best.sum nPos)
        (add (divideNat x best.sum nPos) (divideNat y best.sum nPos)) := by
    have inverse (value : ExactLog) : divideNat value best.sum nPos = scaleRatio ⟨1, best.sum, nPos⟩ value := by
      apply ExactLog.ext
      · simp only [divideNat, scaleRatio, PositiveRatio.pow_one]
      · rfl
    simp only [inverse]
    exact scaleRatio_add_value _ _ _
  have observed : Equiv (o.empiricalKL (size.symm ▸ nPos) sPos) (divideNat (log ro) best.sum nPos) := by
    refine equiv_trans (o.empiricalKL_eq_logRatio (size.symm ▸ nPos) sPos) ?_
    have equal : divideNat (log ro) other.sum (size.symm ▸ nPos) = divideNat (log ro) best.sum nPos := by
      exact congrArg (fun degree => divideNat (log ro) degree.val degree.property)
        (Subtype.ext (show other.sum = best.sum from size) :
          (⟨other.sum, size.symm ▸ nPos⟩ : {n : Nat // 0 < n}) = ⟨best.sum, nPos⟩)
    rw [equal]
    exact equiv_refl _
  have requested : Equiv (add (log base) (b.empiricalKL nPos sPos))
      (divideNat (log (PositiveRatio.mul (base.pow best.sum) rb)) best.sum nPos) := by
    rw [← log_mul, log_pow]
    exact equiv_trans (add_congr (equiv_symm (divideNat_scaleNat _ _ _)) (b.empiricalKL_eq_logRatio nPos sPos))
      (equiv_symm (divide_add _ _))
  apply (log_le_log_iff _ _).mp
  exact (divideNat_le_divideNat_iff best.sum nPos _ _).mp ((le_congr requested observed).mp gap)

end SupportedType

/-- Exponential finite upper bound in terms of a supported empirical KL
witness and a stated per-draw gap. Accumulating colours contributes only
the count-box polynomial. -/
theorem empirical_KL_tail (weights best : List Nat) (positive : 0 < weights.sum)
    (nPos : 0 < best.sum) (fits : SupportedType best weights)
    (evidence bad : Event (List Nat)) (feasible : evidence best = true) (base : PositiveRatio)
    (separation : ∀ atom ∈ (multinomialDistro best.sum weights positive).record.atoms,
      0 < atom.2 → (evidence atom.1 && bad atom.1) = true →
      ∃ support : SupportedType atom.1 weights, ∀ live : 0 < atom.1.sum,
      LE (add (log base) (fits.empiricalKL nPos positive)) (support.empiricalKL live positive)) :
    let draw := multinomialDistro best.sum weights positive
    let g := base.pow best.sum
    ∃ support : draw.record.EventPositive evidence,
    QProb.LE ((draw.conditionOn evidence support).record.probVal bad)
      ⟨(((best.sum + 1) ^ weights.length) * ((best.sum + 1) ^ weights.length)) * g.den, g.num, g.num_pos⟩ := by
  apply empirical_conditional_tail weights best positive nPos fits evidence bad feasible (base.pow best.sum)
  intro atom seen live chosen
  obtain ⟨support, gap⟩ := separation atom seen live chosen
  refine ⟨support, fun here => ?_⟩
  have size := (multinomialAtoms_support best.sum weights atom seen).2
  exact fits.type_cost_of_gap support nPos positive size base (gap here)

end Thesis.Probability.Distros
