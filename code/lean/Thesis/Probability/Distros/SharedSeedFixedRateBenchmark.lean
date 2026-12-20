import Thesis.Probability.Distros.SharedSeedCubicCoefficient

/-!
# A positive fixed-rate gap between two three-bit codes

The two codes have the same size, so their one-flip contribution is
identical. Only the code containing a pair at distance two has an
additional cubic term. A single rational rejection budget, chosen
using the checked quartic constants for these two codes, leaves a
positive gap even between a feasible witness for that code and the
universal upper bound for the other code.

This is a fixed-size benchmark for a candidate reduction. It gives no
uniform promise about the quartic constants of a growing codebook.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRateBenchmark

open ConstructiveReal FiniteProduct

local instance benchmarkWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def origin : Word 3 := fun _ => false
private def nearWord : Word 3 := fun i => decide (i.val < 2)
private def farWord : Word 3 := fun _ => true

private def twoWords (word : Word 3) (distinct : origin ≠ word)
    (separated : ∀ i : Fin 3,
      flipAt i origin ∉ [origin,word] ∧ flipAt i word ∉ [origin,word]) : Code 3 where
  grid := ⟨[origin,word],List.nodup_cons.mpr ⟨(by simpa using distinct),by simp⟩⟩
  positive := by change 0 < 2; decide
  separated i w contained := by
    rcases List.mem_cons.mp contained with first | second
    · subst w
      exact (separated i).1
    · obtain rfl := List.mem_singleton.mp second
      exact (separated i).2

/-- Two accepted words differing in exactly two coordinates. -/
def nearCode : Code 3 := twoWords nearWord (by decide +kernel) (by decide +kernel)

/-- Two accepted words differing in every coordinate. -/
def farCode : Code 3 := twoWords farWord (by decide +kernel) (by decide +kernel)

private theorem nearMany : 2 ≤ nearCode.grid.cells.length := by decide +kernel
private theorem farMany : 2 ≤ farCode.grid.cells.length := by decide +kernel

/-- An explicit absolute rational budget. The radius denominators
make both frontier bounds applicable. Eight times the summed
remainders is conservative enough for a strict rational cubic gap. -/
def budget : QProb :=
  ⟨1, nearCode.quadraticRejectionRadius.den + farCode.quadraticRejectionRadius.den +
    8*(nearCode.cubicFrontierConstant + farCode.cubicFrontierConstant) + 2, by omega⟩

private def polynomial (code : Code 3) (many : 2 ≤ code.grid.cells.length) : SignedRatio :=
  let D := budget.toSignedRatio
  SignedRatio.add
    (SignedRatio.mul code.quadraticCoefficient.toSignedRatio (SignedRatio.mul D D))
    (SignedRatio.mul (code.frontierCubicCoefficient many) (SignedRatio.mul D (SignedRatio.mul D D)))

private def remainder (code : Code 3) : SignedRatio :=
  let D := budget.toSignedRatio
  SignedRatio.mul (QProb.ofNat code.cubicFrontierConstant).toSignedRatio
    (SignedRatio.mul (SignedRatio.mul D D) (SignedRatio.mul D D))

/-- Margin in natural units, equal to one half of the cubic signal. -/
def margin : SignedRatio :=
  let D := budget.toSignedRatio
  SignedRatio.mul ⟨1,2,by decide⟩ (SignedRatio.mul D (SignedRatio.mul D D))

private theorem polynomial_real (code : Code 3) (many : 2 ≤ code.grid.cells.length) :
    Equiv (code.cliqueSavingPolynomial many budget) (ofSignedRatio (polynomial code many)) := by
  refine equiv_trans (code.cliqueSavingPolynomial_normalized many budget) ?_
  let D := budget.toSignedRatio
  have sq := ofSignedRatio_mul D D
  have cube := equiv_trans (mul_congr (equiv_refl _) sq) (ofSignedRatio_mul D (SignedRatio.mul D D))
  unfold quadraticCubic polynomial
  refine equiv_trans (add_congr ?_ ?_) (ofSignedRatio_add _ _)
  · exact equiv_trans (mul_congr (equiv_refl _) sq) (ofSignedRatio_mul _ _)
  · exact equiv_trans (mul_congr (equiv_refl _) cube) (ofSignedRatio_mul _ _)

private theorem remainder_real (code : Code 3) :
    Equiv (Code.cubicRemainder code.cubicFrontierConstant budget) (ofSignedRatio (remainder code)) := by
  let D := budget.toSignedRatio
  let C := (QProb.ofNat code.cubicFrontierConstant).toSignedRatio
  change Equiv (mul (ofSignedRatio C)
    (mul (mul (ofSignedRatio D) (ofSignedRatio D)) (mul (ofSignedRatio D) (ofSignedRatio D)))) _
  have sq := ofSignedRatio_mul D D
  have fourth := equiv_trans (mul_congr sq sq) (ofSignedRatio_mul _ _)
  exact equiv_trans (mul_congr (equiv_refl _) fourth) (ofSignedRatio_mul _ _)

private theorem separation_arithmetic :
    SignedRatio.LE (SignedRatio.add
      (SignedRatio.add (SignedRatio.add (polynomial farCode farMany) (remainder farCode)) margin)
      (remainder nearCode)) (polynomial nearCode nearMany) := by
  decide +kernel

/-- At the same positive rational budget, an exact rational protocol
for the near pair saves at least the displayed positive margin more
seed entropy than any feasible protocol for the far pair. It does
not require an attaining protocol for the latter code. -/
theorem fixed_rate_separation :
    0 < budget.num ∧ budget.num < budget.den ∧ SignedRatio.LE SignedRatio.zero margin ∧
    ∃ witness : Protocol (Word 3) 3, nearCode.Feasible witness (otherMass budget) ∧
      ∀ {Z : Type u} [DecidableEq Z] (model : Protocol Z 3),
        farCode.Feasible model (otherMass budget) →
        LE (add (farCode.naturalSaving model) (ofSignedRatio margin)) (nearCode.naturalSaving witness) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have nearBound := Code.cubic_frontier.{0} nearCode nearMany budget (by decide +kernel)
  have farBound := Code.cubic_frontier.{u} farCode farMany budget (by decide +kernel)
  obtain ⟨witness,fit,lower⟩ := nearBound.2
  refine ⟨witness,fit,fun model feasible => ?_⟩
  have arithmetic := (ofSignedRatio_le_iff _ _).mpr separation_arithmetic
  have lift := equiv_trans (add_congr (equiv_trans
    (add_congr (equiv_trans (add_congr (polynomial_real farCode farMany) (remainder_real farCode))
      (ofSignedRatio_add _ _)) (equiv_refl (ofSignedRatio margin))) (ofSignedRatio_add _ _)) (remainder_real nearCode))
    (ofSignedRatio_add _ _)
  have mid := (le_congr (equiv_symm lift) (equiv_symm (polynomial_real nearCode nearMany))).mp arithmetic
  apply (add_le_add_right_iff _ _ (Code.cubicRemainder nearCode.cubicFrontierConstant budget)).mp
  have upper := farBound.1 model feasible
  exact le_trans (add_le_add (add_le_add upper (le_refl _)) (le_refl _)) (le_trans mid lower)

theorem margin_strictly_positive : 0 < margin.num := by decide +kernel

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRateBenchmark
