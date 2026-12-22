import Thesis.Probability.Distros.SharedSeedFixedRateConverse

/-!
# The inverse-polynomial scale in the fixed-rate reduction

The acceptance promise is constant. The requested oracle error
shrinks with the codebook. Neighboring clique factors have an
explicit spacing against which the analytic remainders are compared.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

variable {n : Nat} (graph : Graph (Fin n))

/-- The gap between the rational clique factors at consecutive sizes. -/
def factorSpacing (k : Nat) (many : 2 ≤ k) : QProb :=
  ⟨1,2*k*(k-1),Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩

/-- Literal additive oracle tolerance in nats, with numerator one. -/
def fixedTolerance (positive : 0 < n) : QProb :=
  ⟨1,16*n*n*((3*codeSize graph)^3),
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) positive) positive)
      (Nat.pow_pos ((cellMass graph).den_pos))⟩

/-- Rational midpoint between the consecutive clique factors. -/
def factorMidpoint (k : Nat) (many : 2 ≤ k) : QProb :=
  QProb.mul ⟨1,2,by decide⟩ (QProb.add (cliqueValue (k-1) (by omega)) (cliqueValue k (by omega)))

private theorem split_squares (l : Nat) : (l+2)*l+1 = (l+1)*(l+1) := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.two_mul]
  ac_rfl

set_option maxHeartbeats 550000 in
theorem factorSpacing_exact (k : Nat) (many : 2 ≤ k) :
    QProb.Equiv (QProb.add (cliqueValue (k-1) (by omega)) (factorSpacing k many))
      (cliqueValue k (by omega)) := by
  let j := k-1
  have count : (j-1)*k+1 = j*j := by
    let l := k-2
    have e₁ : k = l+2 := by omega
    have e₂ : j = l+1 := by omega
    rw [e₂, show l+1-1 = l by omega, e₁, Nat.mul_comm l]
    exact split_squares l
  let prev : QProb := ⟨j-1,2*j,Nat.mul_pos (by decide) (by omega)⟩
  let now : QProb := ⟨j,2*k,Nat.mul_pos (by decide) (by omega)⟩
  let gap := factorSpacing k many
  let repr : QProb := ⟨(j-1)*k,2*k*j,Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩
  have rearrange : QProb.Equiv prev repr := by
    change (j-1)*(2*k*j) = ((j-1)*k)*(2*j)
    ac_rfl
  change QProb.Equiv (QProb.add prev gap) now
  refine QProb.equiv_trans (QProb.add_congr rearrange (QProb.equiv_refl gap)) ?_
  refine QProb.equiv_trans (QProb.add_mk_same_den (2*k*j) gap.den_pos ((j-1)*k) 1) ?_
  change ((j-1)*k+1)*(2*k) = j*(2*k*j)
  rw [count]
  ac_rfl

theorem factorSpacing_floor (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) :
    QProb.LE ⟨1,2*n*n,Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)⟩
      (factorSpacing k many) := by
  change 1*(2*k*(k-1)) ≤ 1*(2*n*n)
  exact Nat.mul_le_mul_left 1 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 kn)
    (Nat.le_trans (Nat.sub_le _ _) kn))

theorem referenceOdds_half_cell :
    QProb.LE (QProb.mul ⟨1,2,by decide⟩ (cellMass graph)) (referenceOdds graph) := by
  change (1*2)*(4*anchorCount graph) ≤ 1*(2*(3*(2*anchorCount graph+1)))
  omega

/-- The tolerance is the cell mass cubed divided by 128 times n squared. -/
theorem fixedTolerance_formula (positive : 0 < n) :
    let c := readMass (cellMass graph)
    Equiv (readMass (fixedTolerance graph positive))
      (c*ᶜc*ᶜc*ᶜreadMass ⟨1,128*n*n, Nat.mul_pos (Nat.mul_pos (by decide) positive) positive⟩) := by
  intro c
  let cap := cellMass graph
  let p : QProb := ⟨1,128*n*n,Nat.mul_pos (Nat.mul_pos (by decide) positive) positive⟩
  let c2 := QProb.mul cap cap
  let c3 := QProb.mul c2 cap
  have ratio : QProb.Equiv (fixedTolerance graph positive) (QProb.mul c3 p) := by
    change 1*((((3*codeSize graph)*(3*codeSize graph))*(3*codeSize graph))*(128*n*n)) =
      (((2*2)*2)*1)*(16*n*n*((3*codeSize graph)^3))
    rw [show 128*n*n = 8*(16*n*n) by simp only [←Nat.mul_assoc]]
    simp only [Nat.one_mul,Nat.mul_one,Nat.pow_succ,Nat.pow_zero]
    ac_rfl
  exact equiv_trans (readMass_equiv ratio) (equiv_trans (readMass_mul c3 p)
    (mul_congr (equiv_trans (readMass_mul c2 cap)
      (mul_congr (readMass_mul cap cap) (equiv_refl c))) (equiv_refl _)))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
