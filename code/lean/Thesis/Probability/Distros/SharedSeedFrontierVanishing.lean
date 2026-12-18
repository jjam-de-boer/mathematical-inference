import Thesis.Probability.Distros.SharedSeedFrontierPrecision

/-!
# The current queries require vanishing oracle tolerance

The rejection budget in the cubic reduction decreases with the
input dimension. At that actual queried budget the saving itself
is small, independently of the unknown clique number. This bounds
the saving of every finite rational seed that satisfies the promise.
A certain sampler supplies the other side of the oracle contract.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision

open ConstructiveReal FiniteProduct

local instance vanishingWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (a : QProb) : ConstructiveReal := ofSignedRatio a.toSignedRatio

private theorem qreal_le {a b : QProb} (below : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem qreal_add (a b : QProb) :
    Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_eq {a b : QProb} (same : QProb.Equiv a b) : Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_scale (N : Nat) (e : QProb) :
    Equiv (mul (qreal (QProb.ofNat N)) (qreal e)) (qreal (QProb.scale N e)) := by
  have shape : QProb.Equiv (QProb.mul (QProb.ofNat N) e) (QProb.scale N e) := by
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]
  exact equiv_trans (ofSignedRatio_mul _ _) (equiv_trans
    (by unfold qreal; rw [QProb.toSignedRatio_mul]; exact equiv_refl _) (qreal_eq shape))

private theorem merge_scale (a b : Nat) (e : QProb) :
    Equiv (add (qreal (QProb.scale a e)) (qreal (QProb.scale b e))) (qreal (QProb.scale (a+b) e)) :=
  equiv_trans (qreal_add _ _) (qreal_eq (QProb.equiv_trans
    (QProb.add_mk_same_den e.den e.den_pos _ _) (by simp only [QProb.Equiv,QProb.scale,Nat.add_mul])))

private theorem tolerance_coarse (n N : Nat) (positive : 0 < n) :
    QProb.LE (tolerance n N positive) (QProb.scale (N*N) (budget n N)) := by
  let D := budgetDenominator n N
  change N*N*D ≤ (N*N*1)*(16*n*n*(D*(D*D)))
  have wide : 1 ≤ 16*n*n*(D*D) := Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos (by decide) positive) positive)
    (Nat.mul_pos (budgetDenominator_pos n N) (budgetDenominator_pos n N))
  calc
    _ = ((N*N)*D)*1 := (Nat.mul_one _).symm
    _ ≤ ((N*N)*D)*(16*n*n*(D*D)) := Nat.mul_le_mul_left _ wide
    _ = _ := by simp only [Nat.mul_one]; ac_rfl

/-- Uniform in the code and in the seed, saving at the existing tiny
query budget is at most `1/(n+2)` nats. The quadratic allowance,
cubic allowance and certified quartic error each fit in one copy
of `N² ε`, where epsilon is the reduction's chosen budget. -/
theorem saving_le_inverse_dimension {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)
    {Z : Type u} [DecidableEq Z] (model : Protocol Z n)
    (fit : code.Feasible model (otherMass (budget n code.grid.cells.length))) :
    LE (code.naturalSaving model) (qreal (⟨1,n+2,by omega⟩ : QProb)) := by
  let N := code.grid.cells.length
  let D := budgetDenominator n N
  let e := budget n N
  let x := qreal e
  let allowance := qreal (QProb.scale (N*N) e)
  have dimension := code.dim_positive many
  have budgetShape : 60*N*N*(n+2) ≤ D := by
    change _ ≤ 60*N*N*(n+2) + 16*n*n*(quarticCount n N+1) + 1
    omega
  have unit : QProb.LE e QProb.one := by
    change 1*1 ≤ 1*D
    simpa only [Nat.one_mul] using budgetDenominator_pos n N
  have sign : LE zero x := qreal_le (QProb.zero_le e)
  have squared : LE (mul x x) x :=
    (le_congr (equiv_refl _) (mul_one x)).mp (mul_le_mul_nonnegative sign (qreal_le unit))
  have cubed : LE (mul x (mul x x)) x :=
    le_trans (mul_le_mul_nonnegative sign squared) squared
  have coefficient : QProb.LE code.quadraticCoefficient (QProb.ofNat (N*N)) := by
    change (N-1)*1 ≤ (N*N)*2
    rw [Nat.mul_one]
    exact Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ code.positive) (Nat.le_mul_of_pos_right _ (by decide)))
  have quadratic := mul_le_mul (qreal_le coefficient) squared (qreal_le (QProb.zero_le _)) sign
  have cubic := le_trans
    (mul_le_mul_nonnegative_right (mul_nonnegative sign (square_nonnegative x)) (code.cliqueCoefficient_bounds many).2)
    (mul_le_mul_nonnegative (qreal_le (QProb.zero_le (QProb.ofNat (N*N)))) cubed)
  have total := add_le_add (add_le_add quadratic cubic)
      (le_trans (remainder_le_tolerance code dimension) (qreal_le (tolerance_coarse n N dimension)))
  have merged : Equiv (add (add allowance allowance) allowance) (qreal (QProb.scale (3*(N*N)) e)) := by
    refine equiv_trans (add_congr (merge_scale _ _ _) (equiv_refl _)) (equiv_trans (merge_scale _ _ _) ?_)
    have count : (N*N+N*N)+(N*N) = 3*(N*N) := by
      simp only [show 3 = 2+1 from rfl, Nat.add_mul,Nat.two_mul,Nat.one_mul]
    rw [count]
    exact equiv_refl _
  have bound : QProb.LE (QProb.scale (3*(N*N)) e) (⟨1,n+2,by omega⟩ : QProb) := by
    change (3*(N*N)*1)*(n+2) ≤ 1*D
    simp only [Nat.mul_one,Nat.one_mul]
    have smaller : 3*(N*N)*(n+2) ≤ 60*N*N*(n+2) := by
      rw [Nat.mul_assoc 60 N N]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    exact Nat.le_trans smaller budgetShape
  have read := (le_congr (equiv_refl _) (equiv_trans
    (add_congr (add_congr (qreal_scale _ _) (qreal_scale _ _)) (equiv_refl _)) merged)).mp total
  exact le_trans ((code.cubic_frontier many e (budget_near code)).1 model fit)
    (le_trans read (qreal_le bound))


/-- If a positive oracle tolerance is fixed, the zero reply meets the
ordinary approximate value contract on all the current queries once
the code dimension exceeds its denominator. Feasibility at certainty
supplies a saving of exactly zero on the witness side of the contract. -/
theorem zero_answers_at_fixed_error {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)
    (error : PositiveRatio) (large : error.den ≤ n+2) :
    Answers code (budget n code.grid.cells.length) error.toQProb SignedRatio.zero := by
  constructor
  · intro Z _ model fit
    have enough : QProb.LE (⟨1,n+2,by omega⟩ : QProb) error.toQProb := by
      change 1*error.den ≤ error.num*(n+2)
      rw [Nat.one_mul]
      exact Nat.le_trans large (Nat.le_mul_of_pos_left _ error.num_pos)
    exact (le_congr (equiv_refl _) (equiv_symm (zero_add _))).mp
      (le_trans (saving_le_inverse_dimension code many model fit) (qreal_le enough))
  · intro margin
    refine ⟨code.certainWitness,code.certainWitness_fit _ (otherMass_bounded _),?_⟩
    have e := (ExactLog.sub_equiv_zero_iff _ _).mpr (ExactLog.equiv_symm code.certainWitness_cost)
    have lift := ExactLog.interpret_ofSignedRatio SignedRatio.zero
    rw [ExactLog.ofSignedRatio_zero] at lift
    have saving : Equiv (code.naturalSaving code.certainWitness) zero :=
      equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_congr e) lift) (equiv_refl _)) (zero_mul _)
    have sum := (le_congr (zero_add zero) (equiv_refl _)).mp
      (add_le_add (qreal_le (QProb.zero_le error.toQProb)) (qreal_le (QProb.zero_le margin.toQProb)))
    exact (le_congr (equiv_refl _) (equiv_trans (equiv_symm (zero_add _))
      (add_congr (equiv_symm saving) (equiv_refl _)))).mp sum

end Thesis.Probability.Distros.SharedSeedAcceptance.FrontierPrecision
