import Thesis.Probability.Distros.SharedSeedDistancePowerExpansion
import Thesis.Probability.Distros.SharedSeedDistanceCalibration
import Thesis.Probability.Distros.SharedSeedDistanceBaseline
import Thesis.Probability.Distros.SharedSeedLagrangianValue

/-!
# Sharp higher-distance witnesses at a promised rejection budget

The objective approximation and the acceptance calibration have
different jobs. The former loses at most one power of the rejection
budget in the leading coefficient. The latter approaches the budget
from the feasible side, closely enough to preserve both that leading
power and the exact one-flip reference cost.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance budgetWitnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 1300000

private def qreal (a : QProb) : ConstructiveReal := ofSignedRatio a.toSignedRatio

private theorem qreal_le {a b : QProb} (order : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_eq {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) :
    Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (a b : QProb) :
    Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem power_mono {a b : QProb} (order : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul order ih

private theorem power_one (k : Nat) : QProb.Equiv (oddsPower QProb.one k) QProb.one := by
  induction k with
  | zero => exact QProb.equiv_refl _
  | succ k ih => exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) (QProb.mul_one _)

private theorem power_live (p : QProb) (positive : 0 < p.num) (k : Nat) :
    0 < (oddsPower p k).num := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos positive ih

private theorem collect_error (a b : Nat) (p : QProb) :
    Equiv (add (qreal (QProb.scale a p)) (qreal (QProb.scale b p))) (qreal (QProb.scale (a+b) p)) := by
  refine equiv_trans (qreal_add _ _) (qreal_eq ?_)
  refine QProb.equiv_trans (QProb.add_mk_same_den p.den p.den_pos _ _) ?_
  simp only [QProb.Equiv,QProb.scale,Nat.add_mul]

private theorem lnTwo_nonneg : LE zero lnTwo := by
  have floor := qreal_le (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)
  exact le_trans floor lnTwo_lower

private theorem lnTwo_unit : LE lnTwo one :=
  (le_congr (one_mul lnTwo) coefficient_mul_lnTwo).mp
    (mul_le_mul_nonnegative_right lnTwo_nonneg RationalLogSecant.one_le_limit)

private theorem compare_cost_gap (a b z : ExactLog) (e : QProb)
    (bound : ExactLog.LE a (ExactLog.add b (ExactLog.ofSignedRatio e.toSignedRatio))) :
    LE (mul (ExactLog.sub a z).interpret lnTwo)
      (add (mul (ExactLog.sub b z).interpret lnTwo) (qreal e)) := by
  have edited := ExactLog.interpret_mono (ExactLog.add_le_add bound (ExactLog.le_refl (ExactLog.neg z)))
  have rearrange : ExactLog.Equiv (ExactLog.add (ExactLog.add b (ExactLog.ofSignedRatio e.toSignedRatio)) (ExactLog.neg z))
      (ExactLog.add (ExactLog.sub b z) (ExactLog.ofSignedRatio e.toSignedRatio)) := by
    rw [ExactLog.add_assoc]
    refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) (ExactLog.add_comm _ _)) ?_
    exact ExactLog.equiv_symm (by unfold ExactLog.sub; rw [ExactLog.add_assoc]; exact ExactLog.equiv_refl _)
  have rhs := equiv_trans (ExactLog.interpret_congr rearrange) (ExactLog.interpret_add _ _)
  have sign := lnTwo_nonneg
  have scaled := mul_le_mul_nonnegative_right sign ((le_congr (equiv_refl _) rhs).mp edited)
  have split := (le_congr (equiv_refl _) (add_mul _ _ _)).mp scaled
  have eBound := mul_le_mul_nonnegative (qreal_le (QProb.zero_le e)) lnTwo_unit
  have eExact := mul_congr (ExactLog.interpret_ofSignedRatio e.toSignedRatio) (equiv_refl lnTwo)
  have converted := (le_congr (equiv_symm eExact) (mul_one _)).mp eBound
  exact le_trans split (add_le_add (le_refl _) converted)

/-- Explicit common witness allowance at order `degree+2`.
The four terms pay for log and odds normalization, budget rounding,
grid maximization, and comparison of the exact one-flip costs. -/
def witnessBudgetConstant (N degree : Nat) : Nat :=
  (1+(degree+1)*(N-1))*N^(degree+1) + N^(degree+1)*(degree+1) + N^degree + 1

/-- At the at-least promise, rational witnesses give the proposed
higher-distance leading gain over the exact one-flip reference.
The constructive Lagrangian need only be enclosed, and the witness
uses the actual selected cell and normalized rational weights. -/
theorem witness_at_budget (code : Code n) (degree : Nat) (degreePositive : 0 < degree)
    (separated : SeparatedAt code degree) (initial : Word n) (initialIn : initial ∈ code.grid.cells)
    (pivot : Fin n) (budget : PositiveRatio) (strict : budget.num < budget.den)
    (small : QProb.LE (code.oddsTarget budget.toQProb strict) half) :
    let N := code.grid.cells.length
    let e := budget.toQProb
    let a := otherMass e
    let live : 0 < a.num := Nat.sub_pos_of_lt strict
    let L := codeLagrangian code degree initial initialIn pivot
    ∃ center, ∃ listed : center ∈ code.grid.cells, ∃ W : Protocol (Word n) n,
      code.Feasible W a ∧
      let reference := code.oneFlipWitness center a live (otherMass_bounded e) listed pivot
      LE (mul L (qreal (QProb.scale (N^degree) (oddsPower e (degree+1)))))
        (add (mul (ExactLog.sub reference.cost W.cost).interpret lnTwo)
          (qreal (QProb.scale (witnessBudgetConstant N degree) (oddsPower e (degree+2))))) := by
  intro N e a live L
  let R := oddsPower e (degree+2)
  let t := code.grid.continuityThreshold R
  let τ := QProb.mul R t
  have eUnit : QProb.LE e QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_of_lt strict
  have RUnit : QProb.LE R QProb.one :=
    QProb.le_congr (QProb.equiv_refl _) (power_one (degree+2)) (power_mono eUnit (degree+2))
  have tUnit : QProb.LE t QProb.one := by
    change 1*1 ≤ 1*t.den
    simpa only [Nat.one_mul] using t.den_pos
  have τR : QProb.LE τ R :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) tUnit)
  have τt : QProb.LE τ t :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul RUnit (QProb.le_refl _))
  have RLive : 0 < R.num := power_live e budget.num_pos (degree+2)
  -- Search for a local objective within one budget unit of its supremum.
  -- This error is multiplied by a power of degree one higher than the
  -- minimum distance, so it only contributes to the stated remainder.
  obtain ⟨center,listed,weights,_,valueNear⟩ := codeLagrangian_witness code degree initial initialIn pivot budget
  obtain ⟨scale,scaleSmall,fit,actualUnder,actualNear⟩ :=
    exists_calibrated_product code center listed weights e τ strict (Nat.mul_pos RLive Nat.zero_lt_one) small
  let odds := Code.scaledOdds weights.prob scale
  let W := code.oddsProduct center odds listed
  let d := code.rejection W
  let accepted := W.proposal.probVal code.accept
  let actualOne := code.oneFlipWitness center accepted fit.supported (W.proposal.probVal_le_one code.accept) listed pivot
  let ref := code.oneFlipWitness center a live (otherMass_bounded e) listed pivot
  let V := objective (hyperedges code center degree) weights
  let S := QProb.scale (N^degree) (oddsPower e (degree+1))
  let C₀ := (1+(degree+1)*(N-1))*N^(degree+1)
  let C₁ := N^(degree+1)*(degree+1)
  let C₂ := N^degree
  refine ⟨center,listed,W,fit,?_⟩
  have sum : accepted.num+d.num = accepted.den :=
    (eventMass_add_complement W.proposal.atoms code.accept).trans W.proposal.total_mass
  have aEq : accepted = otherMass d := by
    have remain : d.den-d.num = accepted.num := by
      have den : d.den = accepted.den := rfl
      omega
    change (⟨accepted.num,accepted.den,accepted.den_pos⟩ : QProb) = ⟨d.den-d.num,d.den,d.den_pos⟩
    rw [remain]
    rfl
  have dUnit : QProb.LE d QProb.one := W.proposal.probVal_le_one (complement code.accept)
  have first : QProb.LE accepted (QProb.add a t) := by
    rw [aEq]
    exact Code.otherMass_le_add_of_reverse dUnit eUnit
      (QProb.le_trans actualNear (QProb.add_le_add (QProb.le_refl _) τt))
  have second : QProb.LE a (QProb.add accepted t) := QProb.le_trans fit.rate (QProb.le_add_left _ _)
  -- The feasible-side approximation preserves acceptance. Entropy
  -- continuity transfers the exact one-flip reference to the promised
  -- rate, including any heavy-cell rounding in its rational law.
  have costClose : LE (mul (ExactLog.sub actualOne.cost W.cost).interpret lnTwo)
      (add (mul (ExactLog.sub ref.cost W.cost).interpret lnTwo) (qreal R)) :=
    compare_cost_gap _ _ _ R
      (code.oneFlip_cost_continuity center listed pivot accepted a R fit.supported live
        (W.proposal.probVal_le_one code.accept) (otherMass_bounded e) RLive first second).1
  have oddsSmall := scaled_lt_one weights scale scaleSmall
  have scaleUnit : QProb.LT scale QProb.one := by
    change scale.num*2 ≤ 1*scale.den at scaleSmall
    change scale.num*1 < 1*scale.den
    have p := scale.den_pos
    omega
  have witness := witness_entropy_expansion code center listed degree degreePositive separated weights scale scaleUnit
    (scaled_weights_sum weights scale) oddsSmall pivot
  -- Move the leading power from actual to promised rejection. Both
  -- rates are in the unit interval; the modulus for the power is
  -- therefore just its exponent times the calibrated rate error.
  have shifted : QProb.LE (oddsPower e (degree+1))
      (QProb.add (oddsPower d (degree+1)) (QProb.scale (degree+1) R)) := by
    have pow := oddsPower_le_add dUnit eUnit actualNear degree
    refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _)
      (QProb.scale_congr _ (QProb.equiv_trans (QProb.mul_congr (power_one degree) (QProb.equiv_refl τ)) (QProb.one_mul _)))) pow) ?_
    exact QProb.add_le_add (QProb.le_refl _) (QProb.scale_le_scale _ τR)
  have valueCap : QProb.LE V (QProb.ofNat N) := local_objective_le_code_length _ _ _ _
  let lead := QProb.mul V (QProb.scale (N^degree) (oddsPower d (degree+1)))
  have scoreShift : QProb.LE (QProb.mul V S) (QProb.add lead (QProb.scale C₁ R)) := by
    have lift := QProb.mul_le_mul (QProb.le_refl V) (QProb.scale_le_scale (N^degree) shifted)
    have expand : QProb.Equiv
        (QProb.mul V (QProb.scale (N^degree)
          (QProb.add (oddsPower d (degree+1)) (QProb.scale (degree+1) R))))
        (QProb.add lead (QProb.mul V (QProb.scale (N^degree) (QProb.scale (degree+1) R)))) :=
      QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl V) (QProb.scale_add _ _ _))
        (QProb.mul_add_distrib _ _ _)
    have collect : QProb.Equiv (QProb.mul (QProb.ofNat N) (QProb.scale (N^degree) (QProb.scale (degree+1) R)))
        (QProb.scale C₁ R) := by
      simp only [C₁,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.pow_succ,Nat.one_mul]
      ac_rfl
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) expand lift)
      (QProb.add_le_add (QProb.le_refl lead) (QProb.le_congr (QProb.equiv_refl _) collect
        (QProb.mul_le_mul valueCap (QProb.le_refl _))))
  have lagrangianShift : LE (mul L (qreal S)) (add (qreal (QProb.mul V S)) (qreal (QProb.scale C₂ R))) := by
    have lift := mul_le_mul_nonnegative_right (qreal_le (QProb.zero_le S)) valueNear
    have extra : QProb.Equiv (QProb.mul e S) (QProb.scale C₂ R) := by
      simp only [R,S,C₂,QProb.Equiv,QProb.mul,QProb.scale,oddsPower]
      ac_rfl
    exact (le_congr (equiv_refl _) (equiv_trans (add_mul _ _ _)
      (add_congr (qreal_mul _ _) (equiv_trans (qreal_mul _ _) (qreal_eq extra))))).mp lift
  have passWitness := le_trans witness (add_le_add costClose
    (qreal_le (QProb.scale_le_scale C₀ (power_mono actualUnder (degree+2)))))
  have passScore := le_trans ((le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le scoreShift))
    (add_le_add passWitness (le_refl _))
  have total := le_trans lagrangianShift (add_le_add passScore (le_refl _))
  let h := mul (ExactLog.sub ref.cost W.cost).interpret lnTwo
  have collect : Equiv (add (add (add h (qreal R)) (qreal (QProb.scale C₀ R)))
      (qreal (QProb.scale C₁ R))) (add h (qreal (QProb.scale (1+C₀+C₁) R))) := by
    have norm : QProb.Equiv R (QProb.scale 1 R) := by simp only [QProb.Equiv,QProb.scale,Nat.one_mul]
    refine equiv_trans (add_assoc _ _ _) (equiv_trans (add_assoc _ _ _) ?_)
    apply add_congr (equiv_refl _)
    refine equiv_trans (add_congr (qreal_eq norm) (collect_error C₀ C₁ R)) ?_
    have sum := collect_error 1 (C₀+C₁) R
    rwa [← Nat.add_assoc] at sum
  have constant : 1+C₀+C₁+C₂ = witnessBudgetConstant N degree := by
    change 1+C₀+C₁+C₂ = C₀+C₁+C₂+1
    ac_rfl
  exact (le_congr (equiv_refl _) (equiv_trans (add_congr collect (equiv_refl _))
    (equiv_trans (add_assoc _ _ _) (add_congr (equiv_refl _) (by
      have sum := collect_error (1+C₀+C₁) C₂ R
      rwa [constant] at sum))))).mp total

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
