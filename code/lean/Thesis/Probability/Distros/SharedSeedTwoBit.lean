import Thesis.Probability.Distros.SharedSeedBinaryEntropy
import Thesis.Probability.Distros.SharedSeedTwoBitMass

/-!
# Exact entropy frontier for accepting two unequal bits

For a target rate at least one half, the heavy seed branch proposes `01`
with two independent matching probabilities equal to the target.
Its weight is the reciprocal of twice that target, so its contribution
to `01` is exactly half the target. A deterministic `10` branch fills
the deficit in that cell. At one half this branch has zero seed mass.
The same endpoint witness works for every smaller positive threshold.

The converse uses the actual acceptance probability in the seed-mass
cap. Replacing it by a smaller threshold only weakens the cap. The
entropy comparison then applies to every finite seed law, including
seed alphabets larger than the witness's two labels.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

local instance witnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The largest possible seed probability on the upper branch. -/
def twoBitCap (threshold : QProb) (positive : 0 < threshold.num) : QProb :=
  ⟨threshold.den, 2 * threshold.num, Nat.mul_pos (by decide) positive⟩

theorem twoBitCap_bounded (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) : QProb.LE (twoBitCap threshold positive) QProb.one := by
  change threshold.den * 1 ≤ 1 * (2 * threshold.num)
  change 1 * threshold.den ≤ threshold.num * 2 at above
  simpa only [Nat.one_mul, Nat.mul_one, Nat.mul_comm] using above

theorem half_le_twoBitCap (threshold : QProb) (positive : 0 < threshold.num)
    (bounded : QProb.LE threshold QProb.one) : QProb.LE half (twoBitCap threshold positive) := by
  change 1 * (2 * threshold.num) ≤ threshold.den * 2
  have within := num_le_den bounded
  omega

/-- Uniform two-bit acceptance at threshold `threshold ≥ 1/2` requires
at least `h₂(1/(2*threshold))` unconditional shared bits per proposal. -/
theorem Protocol.twoBit_upperBranch_lower [DecidableEq Z] (model : Protocol Z 2)
    (threshold : QProb) (fit : model.Feasible weightOne threshold) (above : QProb.LE half threshold) :
    ExactLog.LE (binaryEntropy (twoBitCap threshold fit.positive)) model.cost := by
  apply model.binaryEntropy_cap_le_cost _
    (twoBitCap_bounded threshold fit.positive above)
  intro z listed
  let a := model.acceptance weightOne
  let p := model.seed.pmf z
  have weight := model.twoBit_seed_cap fit.uniform z listed
  change 2 * (a.num * p.num) * 1 ≤ 1 * (1 * (a.den * p.den)) at weight
  simp only [Nat.mul_one, Nat.one_mul] at weight
  have comp : threshold.num * a.den ≤ a.num * threshold.den := fit.accepted
  have compared := Nat.mul_le_mul_right (2 * p.num) comp
  have cap := Nat.mul_le_mul_right threshold.den weight
  have bridgeLeft : (p.num * (2 * threshold.num)) * a.den =
      (threshold.num * a.den) * (2 * p.num) := by ac_rfl
  have bridgeMiddle : (a.num * threshold.den) * (2 * p.num) =
      (2 * (a.num * p.num)) * threshold.den := by ac_rfl
  have bridgeRight : (a.den * p.den) * threshold.den = (threshold.den * p.den) * a.den := by ac_rfl
  rw [← bridgeLeft, bridgeMiddle] at compared
  rw [bridgeRight] at cap
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans compared cap) a.den_pos

/-- Rational witness for every upper-branch rate, including the endpoint
at one half. The seed bit `true` names the larger branch. -/
def twoBitWitness (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one) :
    Protocol Bool 2 where
  seed := bitLaw (twoBitCap threshold positive) (twoBitCap_bounded threshold positive above)
  grid := bitGrid
  support := fun atom _ _ => bitGrid_complete atom.1
  chance := fun seed i => if seed then
    (if i = 0 then otherMass threshold else threshold)
    else (if i = 0 then QProb.one else QProb.zero)
  bounded := by
    intro seed i
    by_cases first : i = 0
    · cases seed <;> simp only [Bool.false_eq_true, if_false, if_true, first]
      · exact QProb.le_refl _
      · exact otherMass_bounded threshold
    · cases seed <;> simp only [Bool.false_eq_true, if_false, if_true, if_neg first]
      · exact QProb.zero_le _
      · exact bounded

private theorem component_pair [DecidableEq Z] (model : Protocol Z 2) (z : Z)
    (left right : Bool) :
    QProb.Equiv ((model.component z).probVal (singletonEvent (bitWord left right)))
      (QProb.mul
        ((bitLaw (model.chance z 1) (model.bounded z 1)).pmf right)
        ((bitLaw (model.chance z 0) (model.bounded z 0)).pmf left)) := by
  refine QProb.equiv_trans (model.component_word z (bitWord left right)) ?_
  apply QProb.mul_congr (QProb.equiv_refl _)
  exact QProb.mul_one _

private theorem witness_pair (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one)
    (left right : Bool) :
    let model := twoBitWitness threshold positive above bounded
    let event := singletonEvent (bitWord left right)
    let cap := twoBitCap threshold positive
    QProb.Equiv (model.proposal.probVal event)
      (QProb.add (QProb.mul cap ((model.component true).probVal event))
        (QProb.mul (otherMass cap) ((model.component false).probVal event))) := by
  let model := twoBitWitness threshold positive above bounded
  let event := singletonEvent (bitWord left right)
  have combined := model.proposal_event event
  refine QProb.equiv_trans combined ?_
  apply QProb.add_congr
  · exact QProb.mul_congr (bitLaw_pmf_true _ _) (QProb.equiv_refl _)
  · refine QProb.equiv_trans (QProb.add_zero _) ?_
    exact QProb.mul_congr (bitLaw_pmf_false _ _) (QProb.equiv_refl _)

private def halfRate (threshold : QProb) : QProb :=
  ⟨threshold.num, 2 * threshold.den, Nat.mul_pos (by decide) threshold.den_pos⟩

theorem twoBitWitness_01 (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one) :
    QProb.Equiv ((twoBitWitness threshold positive above bounded).proposal.probVal
      (singletonEvent (bitWord false true))) (halfRate threshold) := by
  let model := twoBitWitness threshold positive above bounded
  let cap := twoBitCap threshold positive
  have live := component_pair model true false true
  have dead := component_pair model false false true
  have first : QProb.Equiv ((model.component true).probVal (singletonEvent (bitWord false true)))
      (QProb.mul threshold threshold) := by
    refine QProb.equiv_trans live (QProb.mul_congr (bitLaw_pmf_true threshold bounded) ?_)
    exact QProb.equiv_trans (bitLaw_pmf_false _ _) (by
      change QProb.Equiv (otherMass (otherMass threshold)) threshold
      rw [otherMass_involutive threshold bounded]
      exact QProb.equiv_refl _)
  have second : QProb.Equiv ((model.component false).probVal (singletonEvent (bitWord false true)))
      QProb.zero := by
    refine QProb.equiv_trans dead (QProb.equiv_trans
      (QProb.mul_congr (bitLaw_pmf_true QProb.zero (QProb.zero_le _)) (QProb.equiv_refl _)) ?_)
    simp [QProb.Equiv, QProb.zero, QProb.mul]
  have vanishes : QProb.Equiv (QProb.mul (otherMass cap) QProb.zero) QProb.zero := by
    simp [QProb.Equiv, QProb.zero, QProb.mul]
  refine QProb.equiv_trans (witness_pair threshold positive above bounded false true) ?_
  refine QProb.equiv_trans (QProb.add_congr
    (QProb.mul_congr (QProb.equiv_refl cap) first)
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) second) vanishes)) ?_
  refine QProb.equiv_trans (QProb.add_zero _) ?_
  unfold cap QProb.Equiv QProb.mul twoBitCap halfRate
  dsimp only
  ac_rfl

-- The remaining accepted cell uses all the light branch and the two
-- mismatches in the heavy branch. The identity is a difference of squares,
-- written with nonnegative differences so it also covers zero remainders.
private theorem mismatch_balance (u v : Nat) (uv : u ≤ v) (vu : v ≤ 2 * u) :
    (v - u) * (v - u) + (2 * u - v) * v = u * u := by
  let d := v - u
  let s := 2 * u - v
  have sumV : u + d = v := Nat.add_sub_of_le uv
  have sumU : s + d = u := by dsimp [s, d]; omega
  change d * d + s * v = u * u
  calc
    d * d + s * v = d * d + (s * u + s * d) := by
      conv => lhs; rhs; rhs; rw [← sumV]
      rw [Nat.mul_add]
    _ = s * u + (s + d) * d := by rw [Nat.add_mul]; ac_rfl
    _ = s * u + d * u := by rw [sumU, Nat.mul_comm u d]
    _ = (s + d) * u := (Nat.add_mul s d u).symm
    _ = u * u := by rw [sumU]

theorem twoBitWitness_10 (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one) :
    QProb.Equiv ((twoBitWitness threshold positive above bounded).proposal.probVal
      (singletonEvent (bitWord true false))) (halfRate threshold) := by
  let model := twoBitWitness threshold positive above bounded
  let cap := twoBitCap threshold positive
  have first : QProb.Equiv ((model.component true).probVal (singletonEvent (bitWord true false)))
      (QProb.mul (otherMass threshold) (otherMass threshold)) :=
    QProb.equiv_trans (component_pair model true true false)
      (QProb.mul_congr (bitLaw_pmf_false threshold bounded) (bitLaw_pmf_true _ _))
  have second : QProb.Equiv ((model.component false).probVal (singletonEvent (bitWord true false)))
      QProb.one :=
    QProb.equiv_trans (component_pair model false true false)
      (QProb.equiv_trans (QProb.mul_congr (bitLaw_pmf_false QProb.zero (QProb.zero_le _))
        (bitLaw_pmf_true QProb.one (QProb.le_refl _))) (QProb.one_mul _))
  refine QProb.equiv_trans (witness_pair threshold positive above bounded true false) ?_
  refine QProb.equiv_trans (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl cap) first)
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) second) (QProb.mul_one _))) ?_
  let u := threshold.num
  let v := threshold.den
  let d := v - u
  let s := 2 * u - v
  have quad : d * d + s * v = u * u :=
    mismatch_balance u v (num_le_den bounded) (num_le_den (twoBitCap_bounded threshold positive above))
  change (v * (d * d) * (2 * u) + s * (2 * u * (v * v))) * (2 * v) =
    u * ((2 * u * (v * v)) * (2 * u))
  calc
    _ = (d * d + s * v) * (2 * u * v * (2 * v)) := by
      rw [Nat.add_mul, Nat.add_mul]
      ac_rfl
    _ = _ := by rw [quad]; ac_rfl

private theorem accepted_bits (word : Word 2) :
    sliceEvent 2 weightOne word =
      union (singletonEvent (bitWord false true)) (singletonEvent (bitWord true false)) word := by
  rw [← bitWord_eta word]
  cases word 0 <;> cases word 1 <;> decide

theorem twoBitWitness_rate (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one) :
    QProb.Equiv ((twoBitWitness threshold positive above bounded).acceptance weightOne) threshold := by
  let model := twoBitWitness threshold positive above bounded
  refine QProb.equiv_trans (model.proposal.probVal_congr _ _ accepted_bits) ?_
  have disjointCells : disjoint (singletonEvent (bitWord false true)) (singletonEvent (bitWord true false)) := by
    intro word first second
    have d1 := of_decide_eq_true first
    have d2 := of_decide_eq_true second
    have impossible := (bitWord_eq_iff false true true false).mp (d1.symm.trans d2)
    cases impossible.1
  refine QProb.equiv_trans (model.proposal.probVal_union_disjoint _ _ disjointCells) ?_
  refine QProb.equiv_trans (QProb.add_congr (twoBitWitness_01 threshold positive above bounded)
    (twoBitWitness_10 threshold positive above bounded)) ?_
  unfold QProb.Equiv QProb.add halfRate
  dsimp only
  rw [← Nat.two_mul]
  ac_rfl

theorem twoBitWitness_feasible (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one) :
    (twoBitWitness threshold positive above bounded).Feasible weightOne threshold := by
  let model := twoBitWitness threshold positive above bounded
  have rate := twoBitWitness_rate threshold positive above bounded
  refine ⟨positive, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm rate) (QProb.le_refl _), ?_⟩
  intro word listed
  have accepted := (mem_sliceGrid word weightOne).mp listed
  have mass : QProb.Equiv (model.proposal.probVal (singletonEvent word)) (halfRate threshold) := by
    rw [accepted_bits] at accepted
    rcases Bool.or_eq_true_iff.mp accepted with first | second
    · have eq : word = bitWord false true := of_decide_eq_true first
      rw [eq]
      exact twoBitWitness_01 threshold positive above bounded
    · have eq : word = bitWord true false := of_decide_eq_true second
      rw [eq]
      exact twoBitWitness_10 threshold positive above bounded
  rw [sliceGrid_two_length]
  refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) mass) ?_
  refine QProb.equiv_trans ?_ (QProb.equiv_symm rate)
  unfold QProb.Equiv QProb.mul QProb.ofNat halfRate
  dsimp only
  ac_rfl

theorem twoBitWitness_cost (threshold : QProb) (positive : 0 < threshold.num)
    (above : QProb.LE half threshold) (bounded : QProb.LE threshold QProb.one) :
    ExactLog.Equiv (twoBitWitness threshold positive above bounded).cost
      (binaryEntropy (twoBitCap threshold positive)) :=
  bitLaw_entropy _ _

/-- Exact optimum for every positive rational threshold in the unit
interval. The two branches agree at one half; the lower branch may
accept at a strictly higher rate than requested. -/
def twoBitFrontier (threshold : QProb) (positive : 0 < threshold.num) : ExactLog :=
  if QProb.LE threshold half then ExactLog.zero else binaryEntropy (twoBitCap threshold positive)

theorem Protocol.twoBitFrontier_lower [DecidableEq Z] (model : Protocol Z 2)
    (threshold : QProb) (fit : model.Feasible weightOne threshold) :
    ExactLog.LE (twoBitFrontier threshold fit.positive) model.cost := by
  by_cases low : QProb.LE threshold half
  · simp only [twoBitFrontier, if_pos low]
    exact model.seed.entropy_nonnegative model.grid model.support
  · simp only [twoBitFrontier, if_neg low]
    have above : QProb.LE half threshold := by
      unfold QProb.LE at *
      omega
    exact model.twoBit_upperBranch_lower threshold fit above

theorem twoBitFrontier_attained (threshold : QProb) (positive : 0 < threshold.num)
    (bounded : QProb.LE threshold QProb.one) :
    ∃ model : Protocol Bool 2, model.Feasible weightOne threshold ∧
      ExactLog.Equiv model.cost (twoBitFrontier threshold positive) := by
  by_cases low : QProb.LE threshold half
  · let model := twoBitWitness half (by decide) (QProb.le_refl _) (by decide)
    have fit := twoBitWitness_feasible half (by decide) (QProb.le_refl _) (by decide)
    refine ⟨model, ⟨positive, QProb.le_trans low fit.accepted, fit.uniform⟩, ?_⟩
    rw [twoBitFrontier, if_pos low]
    refine ExactLog.equiv_trans (twoBitWitness_cost half (by decide) (QProb.le_refl _) (by decide)) ?_
    have equal : QProb.Equiv (twoBitCap half (by decide)) QProb.one := by decide
    refine ExactLog.equiv_trans (binaryEntropy_congr _ _ (by decide) (QProb.le_refl _) equal) ?_
    change ExactLog.Equiv (ExactLog.add (entropyTerm QProb.one) (entropyTerm (otherMass QProb.one))) ExactLog.zero
    rw [entropyTerm_zero_num (otherMass QProb.one) rfl, ExactLog.add_zero]
    exact ExactLog.equiv_refl _
  · have above : QProb.LE half threshold := by
      unfold QProb.LE at *
      omega
    refine ⟨twoBitWitness threshold positive above bounded,
      twoBitWitness_feasible threshold positive above bounded, ?_⟩
    rw [twoBitFrontier, if_neg low]
    exact twoBitWitness_cost threshold positive above bounded

end Thesis.Probability.Distros.SharedSeedAcceptance
