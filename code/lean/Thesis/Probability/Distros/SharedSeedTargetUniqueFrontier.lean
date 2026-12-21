import Thesis.Probability.Distros.SharedSeedTargetBudgetWitness
import Thesis.Probability.Distros.SharedSeedTargetUniqueConverse

/-!
# Matching geometry bounds at the acceptance promise

Both directions compare with the exact one-flip reference at
the promised budget. The converse starts from physical rejection
and uses monotonicity of the reference cost and the nonnegative
correction. The witness chooses a rational direction close to the
certified supremum and a physical rate on the feasible side.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance uniqueFrontierWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem power_mono {a b : QProb} (below : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul below ih

private theorem scale_mono (r : QProb) {a b : Nat} (ordered : a ≤ b) :
    QProb.LE (QProb.scale a r) (QProb.scale b r) :=
  QProb.le_of_same_den rfl (Nat.mul_le_mul_right r.num ordered)

/-- One positive rational radius fitting both the witness
calibration and the universal entropy payment estimates. -/
def targetUniqueFrontierRadius {n : Nat} (code : Code n) (target : Distro (Word n)) : PositiveRatio :=
  let D := target.record.den
  ⟨1,(targetGeometryRadius code target).den+4*D*D+1,by decide,by omega⟩

private theorem targetUniqueRadius_parts {n : Nat} (code : Code n) (target : Distro (Word n)) :
    let D := target.record.den
    let r := (targetUniqueFrontierRadius code target).toQProb
    QProb.LE r (targetGeometryRadius code target) ∧ QProb.LE r ⟨1,4*D*D,
      Nat.mul_pos (Nat.mul_pos (by decide) target.record.den_pos) target.record.den_pos⟩ := by
  intro D r
  constructor
  · change 1*(targetGeometryRadius code target).den ≤ 1*((targetGeometryRadius code target).den+4*D*D+1)
    omega
  · change 1*(4*D*D) ≤ 1*((targetGeometryRadius code target).den+4*D*D+1)
    omega

private theorem fit_actual_le_budget {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n)
    (model : Protocol Z n) (target : Distro (Word n)) (budget : PositiveRatio) (strict : budget.num < budget.den)
    (fit : code.TargetFeasible model target (otherMass budget.toQProb)) :
    QProb.LE (code.rejection model) budget.toQProb := by
  let r := code.rejection model
  let a := model.proposal.probVal code.accept
  have split : a.num+r.num = a.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have read : QProb.Equiv (otherMass a) r := by
    change (a.den-a.num)*a.den = r.num*a.den
    rw [show a.den-a.num = r.num by omega]
  have invert : QProb.Equiv (otherMass (otherMass budget.toQProb)) budget.toQProb := by
    change (budget.den-(budget.den-budget.num))*budget.den = budget.num*budget.den
    rw [show budget.den-(budget.den-budget.num) = budget.num by omega]
  exact QProb.le_congr read invert
    (otherMass_antitone fit.rate (otherMass_bounded budget.toQProb) (model.proposal.probVal_le_one code.accept))

/-- Use one integer remainder multiplier for the matching
witness and converse after reinserting the exact reference cost. -/
def targetUniqueFrontierConstant {n : Nat} (code : Code n) (target : Distro (Word n))
    (rows k : Nat) : Nat :=
  targetUniqueConverseConstant code target k+targetWitnessConstant target.record.den rows (k+1)

set_option maxHeartbeats 1500000 in
/-- At separation k+2 the unique-heaviest frontier has the exact
one-flip reference plus the log-weighted degree-(k+2) correction,
up to the same explicit order-(k+3) allowance on both sides.
The lower bound uses a feasible finite rational protocol. The
upper bound quantifies over every finite seed law meeting the
acceptance promise, even those with zero actual rejection. -/
theorem target_unique_frontier {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (h : Word n) (hIn : h ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, w ≠ h → QProb.LT (target.pmf w) (target.pmf h))
    (k : Nat) (separated : SeparatedAt code (k+2)) (pivot : Fin n)
    (budget : PositiveRatio) (strict : budget.num < budget.den)
    (small : QProb.LE budget.toQProb (targetUniqueFrontierRadius code target).toQProb) :
    let e := budget.toQProb
    let a := otherMass e
    let maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf h) := fun w inside => by
      by_cases same : w = h
      · subst w
        exact QProb.le_refl _
      · exact Nat.le_of_lt (heaviest w inside same)
    let ref := code.nonuniformOneFlip h a (Nat.sub_pos_of_lt strict) (otherMass_bounded e)
      target targetSupport (positive h hIn) hIn pivot
    let obj := targetFlipObjective code target positive h hIn maximal (k+2)
    let lead := mul (targetFlipCoefficient code target positive h hIn maximal (k+2) pivot) (qreal (oddsPower e (k+2)))
    let err := qreal (QProb.scale (targetUniqueFrontierConstant code target obj.rows.length k) (oddsPower e (k+3)))
    (∃ W : Protocol (Word n) n, code.TargetFeasible W target a ∧
      LE lead (add (sub (nats ref.cost) (nats W.cost)) err)) ∧
    (∀ (Z : Type u) [DecidableEq Z] (model : Protocol Z n), code.TargetFeasible model target a →
      LE (sub (nats ref.cost) (nats model.cost)) (add lead err)) := by
  intro e a maximal ref obj lead err
  let U := targetUniqueConverseConstant code target k
  let W := targetWitnessConstant target.record.den obj.rows.length (k+1)
  let C := targetUniqueFrontierConstant code target obj.rows.length k
  have radius := targetUniqueRadius_parts code target
  have separatedTwo : SeparatedAt code 2 := fun x xIn y yIn apart =>
    Nat.le_trans (by omega) (separated x xIn y yIn apart)
  obtain ⟨trial,feasible,lower⟩ := target_witness_at_budget code target targetSupport positive h hIn maximal (k+1)
    separatedTwo pivot budget strict (QProb.le_trans small radius.2)
  have witnessError := leReal (scale_mono (oddsPower e (k+3)) (show W ≤ C from Nat.le_add_left _ _))
  refine ⟨⟨trial,feasible,le_trans lower (add_le_add (le_refl _) witnessError)⟩,?_⟩
  intro Z _ model fit
  let r := code.rejection model
  let c := targetFlipCoefficient code target positive h hIn maximal (k+2) pivot
  have actual := fit_actual_le_budget code model target budget strict fit
  have upper := target_unique_converse_actual code model target fit targetSupport positive h hIn heaviest maximal k
    separated pivot (QProb.le_trans actual (QProb.le_trans small radius.1))
  have correction := mul_le_mul_nonnegative (target_coefficient_nonnegative code target positive h hIn maximal (k+2) pivot)
    (leReal (power_mono actual (k+2)))
  have remainder : LE (qreal (QProb.scale U (oddsPower r (k+3)))) err :=
    leReal (QProb.le_trans (QProb.scale_le_scale U (power_mono actual (k+3)))
      (scale_mono (oddsPower e (k+3)) (show U ≤ C from Nat.le_add_right _ _)))
  exact carry_target_reference code model target targetSupport positive h hIn maximal a (Nat.sub_pos_of_lt strict)
    (otherMass_bounded e) fit pivot (add lead err) (le_trans upper (add_le_add correction remainder))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
