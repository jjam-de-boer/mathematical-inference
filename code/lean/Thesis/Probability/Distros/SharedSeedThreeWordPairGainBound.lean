import Thesis.Probability.Distros.SharedSeedLocalTransfer

/-!
# Rational remainder for the exact-rate two-flip witness

Applying the log tangent to the repaired ratio gives a rational
gain. At rejection `e/D` it is
`25 e^3 / (8 D (D-e) (2D+3e))` nats. The following comparison
keeps an explicit error even at zero rejection. A denominator
bound and the identity for multiplication by `1 + 3e/(2D)`
are sufficient. No Taylor theorem or optimizer attainment is
needed for this side of the three-word example.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

variable (budget : QProb)

/-- The rational expression obtained by using the lower log tangent
in the equal-odds two-flip calculation. -/
def rationalPairGain (strict : budget.num < budget.den) : QProb :=
  ⟨25*budget.num^3,8*budget.den*(budget.den-budget.num)*(2*budget.den+3*budget.num),
    Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by decide) budget.den_pos) (Nat.sub_pos_of_lt strict))
      (Nat.add_pos_left (Nat.mul_pos (by decide) budget.den_pos) _)⟩

/-- Cubic contribution (25\,\varepsilon^3/16) in natural units. -/
def pairCubic : QProb :=
  ⟨25*budget.num^3,16*budget.den^3,Nat.mul_pos (by decide) (Nat.pow_pos budget.den_pos)⟩

/-- Explicit fourth-order allowance for the witness direction. -/
def pairWitnessError : QProb :=
  ⟨3*budget.num^4,budget.den^4,Nat.pow_pos budget.den_pos⟩

private def lowerPairGain : QProb :=
  ⟨25*budget.num^3,8*budget.den^2*(2*budget.den+3*budget.num),
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos budget.den_pos))
      (Nat.add_pos_left (Nat.mul_pos (by decide) budget.den_pos) _)⟩

private def correction : QProb := ⟨3*budget.num,2*budget.den,Nat.mul_pos (by decide) budget.den_pos⟩

/-- The rational lower witness is within three fourth powers of the
rejection budget of the sharp cubic term. The universal converse
requires separate control of all accepted transfers. -/
theorem pair_rational_remainder (strict : budget.num < budget.den) :
    QProb.LE (pairCubic budget) (QProb.add (rationalPairGain budget strict) (pairWitnessError budget)) := by
  let e := budget.num
  let D := budget.den
  let lower := lowerPairGain budget
  let lead := pairCubic budget
  let sigma := correction budget
  let actual := rationalPairGain budget strict
  have negativeSide : QProb.LE lower actual := by
    change (25*e^3)*(8*D*(D-e)*(2*D+3*e)) ≤ (25*e^3)*(8*D^2*(2*D+3*e))
    apply Nat.mul_le_mul_left _
    rw [Nat.pow_succ D 1,Nat.pow_one,← Nat.mul_assoc 8 D D]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (8*D) (Nat.sub_le D e))
  have belowLead : QProb.LE lower lead := by
    change (25*e^3)*(16*D^3) ≤ (25*e^3)*(8*D^2*(2*D+3*e))
    apply Nat.mul_le_mul_left _
    calc
      _ = (8*D^2)*(2*D) := by
        rw [Nat.pow_succ D 2]
        calc
          _ = (16*D^2)*D := by ac_rfl
          _ = ((8*2)*D^2)*D := rfl
          _ = _ := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  have exactScale : QProb.Equiv (QProb.mul lower (QProb.add QProb.one sigma)) lead := by
    change ((25*e^3)*(1*(2*D)+(3*e)*1))*(16*D^3) =
      (25*e^3)*((8*D^2*(2*D+3*e))*(1*(2*D)))
    simp only [Nat.one_mul,Nat.mul_one]
    rw [Nat.pow_succ D 2]
    calc
      _ = (16*D^2*D)*(25*e^3)*(2*D+3*e) := by ac_rfl
      _ = ((8*2)*D^2*D)*(25*e^3)*(2*D+3*e) := rfl
      _ = _ := by ac_rfl
  have tail : QProb.LE (QProb.mul lead sigma) (pairWitnessError budget) := by
    change ((25*e^3)*(3*e))*D^4 ≤ (3*e^4)*((16*D^3)*(2*D))
    rw [Nat.pow_succ e 3,Nat.pow_succ D 3]
    calc
      _ = (25*3)*((e^3*e)*(D^3*D)) := by ac_rfl
      _ ≤ (3*16*2)*((e^3*e)*(D^3*D)) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ac_rfl
  have split : QProb.LE lead (QProb.add lower (QProb.mul lower sigma)) :=
    QProb.le_congr exactScale (QProb.equiv_trans (QProb.mul_add_distrib _ _ _)
      (QProb.add_congr (QProb.mul_one _) (QProb.equiv_refl _))) (QProb.le_refl _)
  exact QProb.le_trans split (QProb.add_le_add negativeSide
    (QProb.le_trans (QProb.mul_le_mul belowLead (QProb.le_refl _)) tail))

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
