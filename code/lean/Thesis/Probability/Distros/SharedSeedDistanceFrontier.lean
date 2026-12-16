import Thesis.Probability.Distros.SharedSeedDistanceConverse
import Thesis.Probability.Distros.SharedSeedDistanceBudgetWitness

/-!
# Sharp higher-distance frontier at a rejection budget

The reference is the exact natural-unit saving of the one-flip seed at the
promised rejection. The acceptance promise is a lower bound. The converse
therefore compares the exact reference costs at actual and promised rates
before moving the nonnegative Lagrangian term and the remainder to the budget.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance distanceFrontierWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n)

private def qreal (a : QProb) : ConstructiveReal := ofSignedRatio a.toSignedRatio

private theorem qreal_le {a b : QProb} (below : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem lnSign : LE zero lnTwo :=
  le_trans (qreal_le (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower

private theorem power_mono {a b : QProb} (below : QProb.LE a b) (j : Nat) :
    QProb.LE (oddsPower a j) (oddsPower b j) := by
  induction j with
  | zero => exact QProb.le_refl _
  | succ j ih => exact QProb.mul_le_mul below ih

private theorem nats_sub (a b : ExactLog) :
    Equiv (mul (ExactLog.sub a b).interpret lnTwo)
      (sub (mul a.interpret lnTwo) (mul b.interpret lnTwo)) :=
  equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_add _ _)
    (add_congr (equiv_refl _) (ExactLog.interpret_neg _))) (equiv_refl _)) (sub_mul _ _ _)

/-- The higher-distance radius fits both the converse and the rational
odds calibration. It is positive by construction. -/
theorem distance_budget_supported (budget : QProb)
    (small : QProb.LE budget code.distanceConcentrationRadius) :
    budget.num < budget.den := by
  apply code.quadraticBudget_supported budget
  refine QProb.le_trans small ?_
  let N := code.grid.cells.length
  change 1*(60*N*N*(n+2)) ≤ 1*(60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1)
  omega

private theorem distance_odds_small (budget : QProb)
    (small : QProb.LE budget code.distanceConcentrationRadius) :
    QProb.LE (code.oddsTarget budget (code.distance_budget_supported budget small)) half := by
  let N := code.grid.cells.length
  have within : 2*N+1 ≤ code.distanceConcentrationRadius.den := by
    change 2*N+1 ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1
    have order : 2*N ≤ 8*N*(n+2) :=
      Nat.le_trans (Nat.mul_le_mul_right N (by decide)) (Nat.le_mul_of_pos_right _ (Nat.succ_pos (n+1)))
    omega
  have ordered := Nat.le_trans (Nat.mul_le_mul_left budget.num within) small
  have combined : (N*budget.num)*2+budget.num ≤ budget.den := by
    simpa only [QProb.LE,distanceConcentrationRadius,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,
      Nat.mul_comm,Nat.mul_one,Nat.one_mul] using ordered
  change (N*budget.num)*2 ≤ 1*(budget.den-budget.num)
  omega

private theorem lagrangian_nonneg (k : Nat) (center : Word n) (listed : center ∈ code.grid.cells) (pivot : Fin n) :
    LE zero (codeLagrangian code k center listed pivot) := by
  obtain ⟨c,inside,weights,low,_⟩ := codeLagrangian_witness code k center listed pivot PositiveRatio.one
  exact le_trans (qreal_le (QProb.zero_le (objective (hyperedges code c k) weights))) low

/-- The exact one-flip profile in natural units, including all of its
higher-order contributions. The centre and pivot witness its realization. -/
def oneFlipNaturalProfile (center : Word n) (listed : center ∈ code.grid.cells) (pivot : Fin n)
    (budget : QProb) (strict : budget.num < budget.den) : ConstructiveReal :=
  let rate := otherMass budget
  code.naturalSaving (code.oneFlipWitness center rate (Nat.sub_pos_of_lt strict) (otherMass_bounded budget) listed pivot)

/-- The explicit common remainder constant used for both sides of the
higher-distance expansion. Here k+1 is the minimum distance. -/
def distanceFrontierConstant (k : Nat) : Nat :=
  code.distanceConverseConstant k + witnessBudgetConstant code.grid.cells.length (k+1)

private theorem scale_mono_nat (p : QProb) {a b : Nat} (below : a ≤ b) :
    QProb.LE (QProb.scale a p) (QProb.scale b p) :=
  QProb.le_of_same_den rfl (Nat.mul_le_mul_right p.num below)

/-- At the promised rejection the one-flip-relative saving is bounded
above by the leading Lagrangian expression and its higher-order modulus.
An actual rejection of zero is handled by the certain-acceptance bound. -/
theorem distance_converse_budget {Z : Type u} [DecidableEq Z] (model : Protocol Z n)
    (k : Nat) (degree : 0 < k) (separated : SeparatedAt code (k+1))
    (budget : QProb) (small : QProb.LE budget code.distanceConcentrationRadius)
    (center : Word n) (listed : center ∈ code.grid.cells) (pivot : Fin n)
    (fit : code.Feasible model (otherMass budget)) :
    let N := code.grid.cells.length
    let a := otherMass budget
    let ref := code.oneFlipWitness center a (Nat.sub_pos_of_lt (code.distance_budget_supported budget small))
      (otherMass_bounded budget) listed pivot
    LE (mul (ExactLog.sub ref.cost model.cost).interpret lnTwo)
      (add (mul (codeLagrangian code (k+1) center listed pivot)
        (qreal (QProb.scale (N^(k+1)) (oddsPower budget (k+2)))))
        (qreal (QProb.scale (code.distanceConverseConstant k) (oddsPower budget (k+3))))) := by
  intro N a ref
  let d := code.rejection model
  let L := codeLagrangian code (k+1) center listed pivot
  have sign : LE zero L := code.lagrangian_nonneg (k+1) center listed pivot
  have unit : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_of_lt (code.distance_budget_supported budget small)
  have below := code.rejection_le_budget model budget unit fit
  by_cases live : 0 < d.num
  · have actual := code.distance_converse_actual model fit k degree separated (QProb.le_trans below small) live center listed pivot
    let rate := model.proposal.probVal code.accept
    let now := code.oneFlipWitness center rate fit.supported (model.proposal.probVal_le_one code.accept) listed pivot
    have monotone : LE (mul ref.cost.interpret lnTwo) (mul now.cost.interpret lnTwo) :=
      code.oneFlip_cost_nats_mono center listed pivot a rate (Nat.sub_pos_of_lt (code.distance_budget_supported budget small))
        fit.supported (otherMass_bounded budget) (model.proposal.probVal_le_one code.accept) fit.rate
    have monotoneGap := (le_congr (equiv_symm (nats_sub _ _)) (equiv_symm (nats_sub _ _))).mp
      (add_le_add monotone (le_refl (neg (mul model.cost.interpret lnTwo))))
    exact le_trans monotoneGap (le_trans actual (add_le_add
      (mul_le_mul_nonnegative sign (qreal_le (QProb.scale_le_scale (N^(k+1)) (power_mono below (k+2)))))
      (qreal_le (QProb.scale_le_scale (code.distanceConverseConstant k) (power_mono below (k+3))))))
  · have sum := (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
    have certain : QProb.LE QProb.one (model.proposal.probVal code.accept) := by
      change 1*model.proposal.den ≤ eventMass model.proposal.atoms code.accept*1
      have empty := Nat.eq_zero_of_not_pos live
      change eventMass model.proposal.atoms (fun v => !code.accept v) = 0 at empty
      rw [empty,Nat.add_zero] at sum
      simp only [Nat.one_mul,Nat.mul_one,sum,Nat.le_refl]
    have bound := code.certain_lower model ⟨fit.supported,certain,fit.uniform⟩
    have refBelow := ExactLog.le_trans (ref.seed.entropy_le_log_card ref.grid ref.support code.positive) bound
    have diff := (ExactLog.sub_le_zero_iff _ _).mpr refBelow
    have readZero : Equiv ExactLog.zero.interpret zero := ExactLog.interpret_ofSignedRatio SignedRatio.zero
    have noGain := mul_le_mul_nonnegative_right lnSign ((le_congr (equiv_refl _) readZero).mp (ExactLog.interpret_mono diff))
    refine le_trans ((le_congr (equiv_refl _) (zero_mul _)).mp noGain) ?_
    exact (le_congr (zero_add _) (equiv_refl _)).mp (add_le_add
      (mul_nonnegative sign (qreal_le (QProb.zero_le _))) (qreal_le (QProb.zero_le _)))

private theorem profile_shift (ref cost logSize : ExactLog) :
    Equiv (mul (ExactLog.sub logSize cost).interpret lnTwo)
      (add (mul (ExactLog.sub logSize ref).interpret lnTwo) (mul (ExactLog.sub ref cost).interpret lnTwo)) := by
  refine equiv_trans (nats_sub _ _) (equiv_symm (equiv_trans
    (add_congr (nats_sub _ _) (nats_sub _ _)) ?_))
  refine equiv_trans (add_assoc _ _ _) (add_congr (equiv_refl _) ?_)
  refine equiv_trans (equiv_symm (add_assoc _ _ _)) ?_
  exact equiv_trans (add_congr (equiv_trans (add_comm _ _) (add_neg _)) (equiv_refl _)) (zero_add _)

set_option maxHeartbeats 1300000 in
/-- Uniform accepted laws on a separated binary code have the exact
one-flip baseline plus N^(k+1) times the largest local Lagrangian at
order k+2. Both the universal converse and the feasible rational
witness use the same explicit order-k+3 remainder at a positive
rational radius. Only the finite rational protocol model is used. -/
theorem distance_frontier (k : Nat) (degree : 0 < k) (separated : SeparatedAt code (k+1))
    (budget : PositiveRatio) (small : QProb.LE budget.toQProb code.distanceConcentrationRadius)
    (center : Word n) (listed : center ∈ code.grid.cells) (pivot : Fin n) :
    let N := code.grid.cells.length
    let e := budget.toQProb
    let strict := code.distance_budget_supported e small
    let leading := add (code.oneFlipNaturalProfile center listed pivot e strict)
      (mul (codeLagrangian code (k+1) center listed pivot)
        (qreal (QProb.scale (N^(k+1)) (oddsPower e (k+2)))))
    let error := qreal (QProb.scale (code.distanceFrontierConstant k) (oddsPower e (k+3)))
    (∀ {Z : Type u} [DecidableEq Z] (model : Protocol Z n), code.Feasible model (otherMass e) →
      LE (code.naturalSaving model) (add leading error)) ∧
    ∃ model : Protocol (Word n) n, code.Feasible model (otherMass e) ∧
      LE leading (add (code.naturalSaving model) error) := by
  intro N e strict leading error
  let a := otherMass e
  let ref := code.oneFlipWitness center a (Nat.sub_pos_of_lt strict) (otherMass_bounded e) listed pivot
  let r := oddsPower e (k+3)
  constructor
  · intro Z _ model fit
    have up := code.distance_converse_budget model k degree separated e small center listed pivot fit
    have widened := le_trans up (add_le_add (le_refl _)
      (qreal_le (scale_mono_nat r (Nat.le_add_right (code.distanceConverseConstant k) (witnessBudgetConstant N (k+1))))))
    exact (le_congr (equiv_symm (profile_shift ref.cost model.cost code.logSize))
      (equiv_symm (add_assoc _ _ _))).mp (add_le_add (le_refl (code.naturalSaving ref)) widened)
  · obtain ⟨selected,inside,model,fit,lower⟩ := witness_at_budget code (k+1) (Nat.succ_pos k)
      separated center listed pivot budget strict (code.distance_odds_small e small)
    refine ⟨model,fit,?_⟩
    let selectedRef := code.oneFlipWitness selected a (Nat.sub_pos_of_lt strict) (otherMass_bounded e) inside pivot
    have same := code.oneFlipWitness_cost_center a (Nat.sub_pos_of_lt strict) (otherMass_bounded e) selected center inside listed pivot pivot
    have sameGap : Equiv (mul (ExactLog.sub selectedRef.cost model.cost).interpret lnTwo)
        (mul (ExactLog.sub ref.cost model.cost).interpret lnTwo) :=
      equiv_trans (nats_sub _ _) (equiv_trans
        (add_congr (mul_congr same (equiv_refl _)) (equiv_refl _)) (equiv_symm (nats_sub _ _)))
    have wide := le_trans ((le_congr (equiv_refl _) (add_congr sameGap (equiv_refl _))).mp lower)
      (add_le_add (le_refl _) (qreal_le (scale_mono_nat r
        (Nat.le_add_left (witnessBudgetConstant N (k+1)) (code.distanceConverseConstant k)))))
    exact (le_congr (equiv_refl _) (equiv_trans (equiv_symm (add_assoc _ _ _))
      (add_congr (equiv_symm (profile_shift ref.cost model.cost code.logSize)) (equiv_refl _)))).mp
      (add_le_add (le_refl (code.naturalSaving ref)) wide)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
