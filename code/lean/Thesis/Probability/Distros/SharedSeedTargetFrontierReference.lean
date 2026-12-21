import Thesis.Probability.Distros.SharedSeedTargetWitnessGain

/-!
# Comparing physical and promised rates

At certain acceptance the one-flip reference has the target law.
At a heaviest cell its exact entropy is increasing with
acceptance. This allows a correction established at the physical
rate to be used at the promised rate, including protocols with
zero rejection. A candidate more expensive than the reference
already has a nonpositive correction.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance frontierReferenceWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem lnTwo_nonneg : LE zero lnTwo :=
  le_trans ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
    RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower

/-- At acceptance one the concentrated reference has the exact
target entropy, independently of its centre and pivot. -/
theorem one_flip_cost_at_certainty {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (center : Word n) (listed : center ∈ code.grid.cells) (live : 0 < (target.pmf center).num) (pivot : Fin n) :
    let ref := code.nonuniformOneFlip center QProb.one Nat.zero_lt_one (QProb.le_refl QProb.one)
      target targetSupport live listed pivot
    ExactLog.Equiv ref.cost (target.entropy code.grid targetSupport) := by
  intro ref
  have cost := code.nonuniformOneFlip_cost center QProb.one Nat.zero_lt_one (QProb.le_refl QProb.one)
    target targetSupport live listed pivot
  refine ExactLog.equiv_trans cost (ExactLog.listSum_map_congr code.grid.cells _ _ ?_)
  intro w _
  apply entropyTerm_congr
  have zeroMass : (if w = center then otherMass QProb.one else QProb.zero) = QProb.zero := by
    by_cases same : w = center
    · rw [if_pos same]
      rfl
    · rw [if_neg same]
  rw [zeroMass]
  exact QProb.equiv_trans (QProb.add_zero _) (QProb.one_mul _)

set_option maxHeartbeats 900000 in
/-- Competitiveness against the exact reference implies the weaker
target-entropy premise needed for modal concentration. -/
theorem target_competitive_of_reference {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center))
    (rate : QProb) (live : 0 < rate.num) (unit : QProb.LE rate QProb.one) (pivot : Fin n) (cost : ExactLog)
    (competitive : ExactLog.LE cost
      (code.nonuniformOneFlip center rate live unit target targetSupport (positive center listed) listed pivot).cost) :
    ExactLog.LE cost (target.entropy code.grid targetSupport) := by
  let ref := code.nonuniformOneFlip center rate live unit target targetSupport (positive center listed) listed pivot
  let T := code.nonuniformOneFlip center QProb.one Nat.zero_lt_one (QProb.le_refl QProb.one)
    target targetSupport (positive center listed) listed pivot
  let H := target.entropy code.grid targetSupport
  have chain : LE (nats ref.cost) (nats T.cost) :=
    one_flip_cost_mono_acceptance code target targetSupport positive center listed maximal
      rate QProb.one live Nat.zero_lt_one unit (QProb.le_refl QProb.one) unit pivot
  have cert : ExactLog.Equiv T.cost H :=
    one_flip_cost_at_certainty code target targetSupport center listed (positive center listed) pivot
  have same : Equiv (nats T.cost) (nats H) :=
    mul_congr (ExactLog.interpret_congr cert) (equiv_refl lnTwo)
  have natsOrder : LE (nats ref.cost) (nats H) := (le_congr (equiv_refl (nats ref.cost)) same).mp chain
  have interpreted : LE ref.cost.interpret H.interpret :=
    (mul_le_mul_positive_iff lnTwo RationalLogSecant.limit.positiveInverseLower
      lnTwo_lower ref.cost.interpret H.interpret).mp
      ((le_congr (mul_comm ref.cost.interpret lnTwo) (mul_comm H.interpret lnTwo)).mp natsOrder)
  exact ExactLog.le_trans competitive ((ExactLog.interpret_le_iff ref.cost H).mp interpreted)

/-- Carry any upper correction from a model's actual reference
to the exact reference at the promised rate. Only the correction
needs to be bounded at the larger rejection budget. -/
theorem carry_target_reference {Z : Type u} [DecidableEq Z] {n : Nat}
    (code : Code n) (model : Protocol Z n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (maximal : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center))
    (rate : QProb) (live : 0 < rate.num) (unit : QProb.LE rate QProb.one)
    (fit : code.TargetFeasible model target rate) (pivot : Fin n) (upper : ConstructiveReal)
    (actualBound : LE (sub (nats (code.nonuniformOneFlip center (model.proposal.probVal code.accept)
      fit.supported (model.proposal.probVal_le_one code.accept) target targetSupport (positive center listed) listed pivot).cost)
      (nats model.cost)) upper) :
    LE (sub (nats (code.nonuniformOneFlip center rate live unit
      target targetSupport (positive center listed) listed pivot).cost) (nats model.cost)) upper := by
  have ordered := one_flip_cost_mono_acceptance code target targetSupport positive center listed maximal
    rate (model.proposal.probVal code.accept) live fit.supported unit
    (model.proposal.probVal_le_one code.accept) fit.rate pivot
  exact le_trans (add_le_add ordered (le_refl (neg (nats model.cost)))) actualBound

/-- The noncompetitive branch can always be bounded above by a
nonnegative proposed correction. -/
theorem target_gain_nonpositive_of_reference_le (reference cost : ExactLog)
    (higher : ExactLog.LE reference cost) :
    LE (sub (nats reference) (nats cost)) zero :=
  (sub_le_zero_iff _ _).mpr (mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono higher))

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
