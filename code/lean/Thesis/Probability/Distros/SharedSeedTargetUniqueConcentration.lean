import Thesis.Probability.Distros.SharedSeedTargetFrontierReference
import Thesis.Probability.Distros.SharedSeedTargetCoarseScore
import Thesis.Probability.Distros.SharedSeedTargetKLPower
import Thesis.Probability.Distros.SharedSeedTargetOffRejection
import Thesis.Probability.Distros.SharedSeedTargetChargeBounds

/-!
# Quantitative concentration at the strict target maximum

At first we only use the degree of the retained score. If a
protocol can compete with the reference, that score and its
quadratic KL allowance must pay for its nondominant labels and
off-centre rejection. Consequently both masses are of order
k+1 at separation k+1. These estimates allow the final
coefficient to come from the single heaviest fibre.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance uniqueConcentrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qNonneg (p : QProb) : LE zero (qreal p) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le p))

private theorem sumScales (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r))) (qreal (QProb.scale (i+j) r)) := by
  have addEq : Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r)))
      (qreal (QProb.add (QProb.scale i r) (QProb.scale j r))) := by
    unfold qreal
    rw [QProb.toSignedRatio_add]
    exact ofSignedRatio_add _ _
  refine equiv_trans addEq (eqReal (QProb.equiv_trans
    (QProb.add_mk_same_den r.den r.den_pos _ _) ?_))
  simp only [QProb.Equiv,QProb.scale,Nat.add_mul]

/-- Initial order-(k+1) entropy allowance used to control the
weights of the nonleading parts of a competitive candidate. -/
def targetUniqueChargeConstant {n : Nat} (code : Code n) (target : Distro (Word n)) (k : Nat) : Nat :=
  code.grid.cells.length*(target.record.den+1)*(8*target.record.den)^k+targetKLConstant code target k

set_option maxHeartbeats 1300000 in
/-- A competitive candidate for a strictly heaviest target leaves
only order-(k+1) seed mass in nondominant labels and order-(k+1)
rejection outside the heaviest fibre. Its history and actual
parameters need no positive lower bound on rejection itself. -/
theorem target_unique_concentration {Z : Type u} [DecidableEq Z] {n : Nat}
    (code : Code n) (model : Protocol Z n) (target : Distro (Word n))
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, w ≠ center → QProb.LT (target.pmf w) (target.pmf center)) (pivot : Fin n)
    (k : Nat) (separated : SeparatedAt code (k+1))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target))
    (competitive : ExactLog.LE model.cost
      (code.nonuniformOneFlip center (model.proposal.probVal code.accept)
        fit.supported (model.proposal.probVal_le_one code.accept) target targetSupport (positive center listed) listed pivot).cost) :
    let r := code.rejection model
    let C := targetUniqueChargeConstant code target k
    QProb.LE (code.outsideMass model) (QProb.scale (2*C) (oddsPower r (k+1))) ∧
      QProb.LE (targetOffRejection code model center) (QProb.scale ((4*target.record.den)*C) (oddsPower r (k+1))) := by
  intro r C
  let D := target.record.den
  let a := model.proposal.probVal code.accept
  let aUnit := model.proposal.probVal_le_one code.accept
  let ref := code.nonuniformOneFlip center a fit.supported aUnit target targetSupport (positive center listed) listed pivot
  let A := code.outsideMass model
  let R := targetOffRejection code model center
  let δ := (targetConcentrationRadius target).toQProb
  let bound := QProb.scale C (oddsPower r (k+1))
  have maximal (w : Word n) (inside : w ∈ code.grid.cells) : QProb.LE (target.pmf w) (target.pmf center) := by
    by_cases same : w = center
    · subst w
      exact QProb.le_refl _
    · exact Nat.le_of_lt (heaviest w inside same)
  have compet := target_competitive_of_reference code target targetSupport positive center listed maximal
    a fit.supported aUnit pivot model.cost competitive
  have H := targetGeometryRadius_checks code target r small
  have outer : QProb.LE A (targetOutsideTolerance code target) :=
    fit.outside_le_of_entropy_continuity code model targetSupport compet _ Nat.zero_lt_one H.2.1
  have penalty := target_rational_rejection_charge code model target fit targetSupport positive center listed heaviest pivot H.2.2.1
  have paid := target_competitive_budget code model target fit targetSupport positive compet small k separated ref.cost
    (mul (qreal R) (qreal δ)) penalty
  have gain : LE zero (sub (nats ref.cost) (nats model.cost)) :=
    (zero_le_sub_iff _ _).mpr
      (mul_le_mul_nonnegative_right
        (le_trans (qNonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower)
        (ExactLog.interpret_mono competitive))
  have parts := competitive_charge_le_transfer (sub (nats ref.cost) (nats model.cost))
    (targetDominantScore code model) (targetKLAllowance code target k r)
    (qreal A) (mul (qreal R) (qreal δ)) gain paid
  have score := target_coarse_dominant_score code model target fit positive outer small k separated
  have kl := targetKLAllowance_bound code target k (k+1) r (model.proposal.probVal_le_one (complement code.accept))
    (Nat.le_add_right _ _)
  have joint := (le_congr (equiv_refl _) (sumScales _ _ (oddsPower r (k+1)))).mp (add_le_add score kl)
  have both : LE (add (mul (qreal half) (qreal A)) (mul (qreal R) (qreal δ))) (qreal bound) :=
    le_trans parts joint
  have individual := target_charge_parts (mul_nonnegative (qNonneg half) (qNonneg A))
    (mul_nonnegative (qNonneg R) (qNonneg δ)) both
  have smallA := target_inverse_charge 2 (by decide) A bound
    ((le_congr (mul_comm _ _) (equiv_refl _)).mp individual.1)
  have smallR := target_inverse_charge (4*D) (Nat.mul_pos (by decide) target.record.den_pos) R bound individual.2
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (by
      simp only [bound,QProb.Equiv,QProb.scale,Nat.mul_assoc]) smallA,
    QProb.le_congr (QProb.equiv_refl _) (by
      simp only [bound,D,QProb.Equiv,QProb.scale,Nat.mul_assoc]) smallR⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
