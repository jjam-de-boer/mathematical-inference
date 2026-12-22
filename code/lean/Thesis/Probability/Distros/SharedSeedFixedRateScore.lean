import Thesis.Probability.Distros.SharedSeedFixedRateConcentration

/-!
# Secants of the relative mass score

Integer numerators share a denominator throughout the entropy ledger.
Removing a common positive endpoint from the logarithm leaves precisely
the convex excess score of the concentration proof and an affine term.
The zero endpoint is handled by log monotonicity and the null score.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ExactLog

/-- Subtracting the linear contribution of a positive reference endpoint
changes the reference base of the score without changing the ticket units. -/
theorem massScore_change_base (base ref w : Nat) (basePos : 0 < base)
    (refPos : 0 < ref) :
    Equiv (massScore base w basePos)
      (add (massScore ref w refPos) (scaleNat w (log ⟨ref,base,refPos,basePos⟩))) := by
  by_cases live : 0 < w
  · simp only [massScore, dif_pos live]
    rw [← scaleNat_add, log_mul]
    apply scaleNat_congr
    apply (log_equiv_log_iff _ _).mpr
    simp only [PositiveRatio.Equiv, PositiveRatio.toQProb, QProb.Equiv, PositiveRatio.mul]
    ac_rfl
  · have null : w = 0 := by omega
    subst w
    simp only [massScore, dif_neg live, zero_add]
    exact equiv_symm (scaleNat_zero _)

private theorem score_scaled_add (base w width : Nat) (basePos : 0 < base)
    (x : ExactLog) :
    Equiv (scaleNat width (add (massScore base w basePos) (scaleNat w x)))
      (add (scaleNat width (massScore base w basePos)) (scaleNat (width*w) x)) := by
  rw [scaleNat_add, scaleNat_mul, Nat.mul_comm w width]
  exact equiv_refl _

/-- The full score is convex, including the negative scores below the
reference cap and the zero endpoint. -/
theorem massScore_chord (base : Nat) (basePos : 0 < base) :
    DiscreteChord (fun x => massScore base x basePos) := by
  intro lo x hi loLe hiLe
  change LE (scaleNat (hi-lo) (massScore base x basePos))
    (add (scaleNat (hi-x) (massScore base lo basePos)) (scaleNat (x-lo) (massScore base hi basePos)))
  by_cases live : 0 < lo
  · let logShift := log (⟨lo,base,live,basePos⟩ : PositiveRatio)
    let ref := fun w => massScore lo w live
    let shift : ∀ w, Equiv (massScore base w basePos) (add (ref w) (scaleNat w logShift)) :=
      fun w => massScore_change_base base lo w basePos live
    have order := excessScore_chord lo live 0 (x-lo) (hi-lo) (Nat.zero_le _)
      (Nat.sub_le_sub_right hiLe lo)
    rw [Nat.sub_zero, Nat.sub_zero, show hi-lo-(x-lo) = hi-x by omega] at order
    have chord : LE (scaleNat (hi-lo) (ref x))
        (add (scaleNat (hi-x) (ref lo)) (scaleNat (x-lo) (ref hi))) :=
      (le_congr (scaleNat_congr _ (equiv_symm (massScore_eq_excess lo x live loLe)))
        (add_congr
          (scaleNat_congr _ (equiv_symm (equiv_trans (massScore_eq_excess lo lo live (Nat.le_refl _))
            (by rw [Nat.sub_self]; exact equiv_refl _))))
          (scaleNat_congr _ (equiv_symm (massScore_eq_excess lo hi live (by omega)))))).mp order
    have balance : (hi-x)*lo+(x-lo)*hi = (hi-lo)*x := by
      let left := x-lo
      let right := hi-x
      have xeq : x = lo+left := by omega
      have hieq : hi = lo+left+right := by omega
      have width : hi-lo = left+right := by omega
      change right*lo+left*hi = (hi-lo)*x
      rw [width,hieq,xeq]
      simp only [Nat.mul_add,Nat.add_mul]
      ac_rfl
    have rhs := equiv_trans
      (add_congr (equiv_trans (scaleNat_congr _ (shift lo)) (score_scaled_add lo lo _ live logShift))
        (equiv_trans (scaleNat_congr _ (shift hi)) (score_scaled_add lo hi _ live logShift)))
      (equiv_trans (add_four ..) (add_congr (equiv_refl _)
        (equiv_trans (scaleNat_add_weights _ _ logShift) (by rw [balance]; exact equiv_refl _))))
    have lhs := equiv_trans (scaleNat_congr (hi-lo) (shift x)) (score_scaled_add lo x (hi-lo) live logShift)
    exact (le_congr (equiv_symm lhs) (equiv_symm rhs)).mp
      (add_le_add chord (le_refl (scaleNat ((hi-lo)*x) logShift)))
  · have null : lo = 0 := by omega
    subst lo
    have rhs : Equiv (add (scaleNat (hi-x) zero) (scaleNat x (massScore base hi basePos)))
        (scaleNat x (massScore base hi basePos)) := by
      have z := scaleRatio_zero_value (QProb.ofNat (hi-x))
      rw [scaleRatio_ofNat] at z
      exact equiv_trans (add_congr z (equiv_refl _)) (by rw [zero_add]; exact equiv_refl _)
    change LE (scaleNat hi (massScore base x basePos))
      (add (scaleNat (hi-x) zero) (scaleNat x (massScore base hi basePos)))
    apply (le_congr (equiv_refl _) rhs).mpr
    by_cases xPos : 0 < x
    · have hPos := Nat.lt_of_lt_of_le xPos hiLe
      rw [massScore, dif_pos xPos, massScore, dif_pos hPos, scaleNat_mul, scaleNat_mul,
        Nat.mul_comm x hi]
      exact (scaleNat_le_scaleNat_iff _ (Nat.mul_pos hPos xPos) _ _).mpr
        ((log_le_log_iff _ _).mpr (Nat.mul_le_mul_right _ hiLe))
    · have xzero : x = 0 := by omega
      subst x
      have z := scaleRatio_zero_value (QProb.ofNat hi)
      rw [scaleRatio_ofNat] at z
      have left : Equiv (scaleNat hi (massScore base 0 basePos)) zero := by
        simpa only [massScore,Nat.lt_irrefl,dif_neg] using z
      exact (le_congr left (scaleNat_zero _)).mpr (le_refl _)

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
