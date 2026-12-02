import Thesis.Probability.Distros.Bernoulli
import Thesis.Probability.Distros.EntropyContinuity
import Thesis.Probability.Distros.LogExpectation
import Thesis.Probability.Distros.EntropyGibbsEquality
import Thesis.Probability.Distros.ConditionalInformation
import Thesis.Probability.ExactLogInterpretation

/-!
# A conditional entropy supremum at vanishing evidence

Two independent Bernoulli switches and an independent quarter coin
generate the full record. The evidence retains settings 10, 01 and 11.
Singleton events on the readout are evaluated after this restriction.
The switch parameters can range over all rational probabilities. The
quarter coin is fixed throughout the family.
-/

namespace Thesis.Examples.TwoSwitchConditionalEntropy

open Probability Probability.Distros
open FiniteProbRecord

/-- Two natural ticket counts specify a rational Bernoulli probability.
Zero on- or off-weight is permitted. -/
structure Switch where
  on : Nat
  off : Nat
  positive : 0 < off + on

def Switch.activation (switch : Switch) : QProb :=
  ⟨switch.on, switch.off + switch.on, switch.positive⟩

/-- Every rational activation probability in the unit interval occurs
in the family, including both deterministic switches. -/
def Switch.ofProbability (p : QProb) (bounded : p.num ≤ p.den) : Switch :=
  ⟨p.num, p.den - p.num, by rw [Nat.sub_add_cancel bounded]; exact p.den_pos⟩

theorem Switch.ofProbability_activation (p : QProb) (bounded : p.num ≤ p.den) :
    (Switch.ofProbability p bounded).activation = p := by
  cases p
  simp only [Switch.activation, Switch.ofProbability, Nat.sub_add_cancel bounded]

inductive Outcome where
  | a | b | c
  deriving DecidableEq

def grid : EntropyGrid Outcome :=
  ⟨[.a, .b, .c], by decide⟩

theorem grid_complete (x : Outcome) : x ∈ grid.cells := by
  cases x <;> decide

/-- The compatible family is the product of the two supplied switches
and the same independent quarter coin, followed by a fixed readout.
At 00 the readout can be chosen arbitrarily, because it is discarded
by the evidence. -/
def source (u v : Switch) : FiniteProbRecord ((Bool × Bool) × Bool) :=
  (((bernoulliDistro u.on u.off u.positive).record).product
    (bernoulliDistro v.on v.off v.positive).record).product
    (bernoulliDistro 1 3 (by decide)).record

def evidence (draw : (Bool × Bool) × Bool) : Bool := draw.1.1 || draw.1.2

def outcome (draw : (Bool × Bool) × Bool) : Outcome :=
  if draw.2 then
    match draw.1 with
    | (true, false) => .b
    | (false, true) => .c
    | _ => .a
  else .a

private def leftWeight (u v : Switch) : Nat := u.on * v.off
private def rightWeight (u v : Switch) : Nat := u.off * v.on
private def bothWeight (u v : Switch) : Nat := u.on * v.on

def evidenceWeight (u v : Switch) : Nat := leftWeight u v + rightWeight u v + bothWeight u v

private theorem evidence_mass (u v : Switch) :
    eventMass (source u v).atoms evidence = 4 * evidenceWeight u v := by
  simp [source, product, bernoulliDistro, eventMass, FiniteProbRecord.weightedCartesian,
    evidence, evidenceWeight, leftWeight, rightWeight, bothWeight, Nat.mul_add, Nat.add_mul,
    Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm]
  omega

theorem evidence_positive_iff (u v : Switch) :
    (source u v).EventPositive evidence ↔ 0 < evidenceWeight u v := by
  change 0 < eventMass _ _ ↔ _
  rw [evidence_mass]
  exact ⟨Nat.pos_of_mul_pos_left, Nat.mul_pos (by decide)⟩

/-- Zero activation for both switches makes conditioning undefined.
The positive-evidence interface cannot manufacture a default entropy. -/
theorem zero_switches_unsupported (u v : Switch) (left : u.on = 0) (right : v.on = 0) :
    ¬ (source u v).EventPositive evidence := by
  rw [evidence_positive_iff]
  simp [evidenceWeight, leftWeight, rightWeight, bothWeight, left, right]

/-- Restrict the full product record by the actual evidence, then read
the outcome. The evidence proof is part of the domain. -/
def conditional (u v : Switch) (positive : (source u v).EventPositive evidence) : Distro Outcome :=
  ⟨((source u v).conditionOn evidence positive).map outcome⟩

/-- Unnormalized conditional cell weights. Settings 10 and 01 spend
three quarters on A and one quarter on B or C, respectively. All four
tickets at 11 give A. -/
def conditionalWeight (u v : Switch) : Outcome → Nat
  | .a => 3 * (leftWeight u v + rightWeight u v) + 4 * bothWeight u v
  | .b => leftWeight u v
  | .c => rightWeight u v

theorem conditional_pmf (u v : Switch) (positive : (source u v).EventPositive evidence) (x : Outcome) :
    QProb.Equiv ((conditional u v positive).pmf x)
      ⟨conditionalWeight u v x, 4 * evidenceWeight u v,
        Nat.mul_pos (by decide) ((evidence_positive_iff u v).mp positive)⟩ := by
  have masses : eventMass ((source u v).atoms.filter (fun atom => evidence atom.1))
      (fun draw => singletonEvent x (outcome draw)) = conditionalWeight u v x := by
    cases x <;> simp [source, product, bernoulliDistro, eventMass, FiniteProbRecord.weightedCartesian,
      evidence, outcome, singletonEvent, conditionalWeight, leftWeight, rightWeight, bothWeight,
      Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm] <;> omega
  change eventMass (((source u v).conditionOn evidence positive).map outcome).atoms (singletonEvent x) *
    (4 * evidenceWeight u v) = conditionalWeight u v x * eventMass (source u v).atoms evidence
  rw [evidence_mass]
  exact congrArg (· * (4 * evidenceWeight u v)) masses

/-- The limiting distribution spends six of eight tickets on A and
one each on B and C. It has positive mass at every outcome. -/
def reference : Distro Outcome :=
  ⟨{
    atoms := [(.a, 6), (.b, 1), (.c, 1)]
    den := 8
    den_pos := by decide
    total_mass := by decide
  }⟩

private def supported (law : Distro Outcome) : law.AlmostSurely (fun x => x ∈ grid.cells) :=
  fun atom _ _ => grid_complete atom.1

def entropy (law : Distro Outcome) : ExactLog := law.entropy grid (supported law)

private def referencePositive : reference.GridPositive grid :=
  fun x _ => by cases x <;> decide

private def baseScore : ExactLog := ExactLog.log ⟨4, 3, by decide, by decide⟩
private def tailScore : ExactLog := ExactLog.log (PositiveRatio.ofNat 6 (by decide))

private def tail (law : Distro Outcome) : QProb := QProb.add (law.pmf .b) (law.pmf .c)

private theorem tailScore_mono (first second : QProb) (ordered : QProb.LE first second) :
    ExactLog.LE (ExactLog.scaleRatio first tailScore) (ExactLog.scaleRatio second tailScore) := by
  change PositiveRatio.LE ((((PositiveRatio.ofNat 6 (by decide)).pow first.num).pow (1 * second.den)))
    ((((PositiveRatio.ofNat 6 (by decide)).pow second.num).pow (1 * first.den)))
  rw [← PositiveRatio.pow_mul, ← PositiveRatio.pow_mul]
  simp only [Nat.one_mul, PositiveRatio.LE, PositiveRatio.toQProb, QProb.LE,
    PositiveRatio.pow, PositiveRatio.ofNat, Nat.one_pow, Nat.mul_one]
  exact Nat.pow_le_pow_right (by decide : 0 < 6) ordered

private theorem cross_eq_tail (law : Distro Outcome) :
    ExactLog.Equiv (law.crossEntropy reference grid (supported law) (supported reference) referencePositive)
      (ExactLog.add baseScore (ExactLog.scaleRatio (tail law) tailScore)) := by
  let extra : Outcome → ExactLog
    | .a => ExactLog.zero
    | .b | .c => tailScore
  have scores : ∀ x (member : x ∈ grid.cells), ExactLog.Equiv
      (ExactLog.log ⟨(reference.pmf x).den, (reference.pmf x).num,
        (reference.pmf x).den_pos, referencePositive x member⟩) (ExactLog.add baseScore (extra x)) := by
    intro x member
    cases x <;> decide +revert
  have bonus : ExactLog.Equiv (law.logExpectation grid (supported law) extra)
      (ExactLog.scaleRatio (tail law) tailScore) := by
    have parts : ExactLog.Equiv
        (ExactLog.add (ExactLog.scaleRatio (law.pmf .a) ExactLog.zero)
          (ExactLog.add (ExactLog.scaleRatio (law.pmf .b) tailScore)
            (ExactLog.add (ExactLog.scaleRatio (law.pmf .c) tailScore) ExactLog.zero)))
        (ExactLog.add ExactLog.zero
          (ExactLog.add (ExactLog.scaleRatio (law.pmf .b) tailScore) (ExactLog.scaleRatio (law.pmf .c) tailScore))) :=
      ExactLog.add_congr (ExactLog.scaleRatio_zero_value _) (ExactLog.add_congr (ExactLog.equiv_refl _)
        (by rw [ExactLog.add_zero]; exact ExactLog.equiv_refl _))
    exact ExactLog.equiv_trans parts (by rw [ExactLog.zero_add]; exact ExactLog.equiv_symm (ExactLog.scaleRatio_add_weight ..))
  exact ExactLog.equiv_trans (law.crossEntropy_eq_logExpectation reference grid (supported law)
    (supported reference) referencePositive (fun x => ExactLog.add baseScore (extra x)) scores)
    (ExactLog.equiv_trans (law.logExpectation_add grid (supported law) (fun _ => baseScore) extra)
      (ExactLog.add_congr (law.logExpectation_constant grid (supported law) baseScore) bonus))

private theorem tail_formula (u v : Switch) (positive : (source u v).EventPositive evidence) :
    QProb.Equiv (tail (conditional u v positive))
      ⟨leftWeight u v + rightWeight u v, 4 * evidenceWeight u v,
        Nat.mul_pos (by decide) ((evidence_positive_iff u v).mp positive)⟩ := by
  refine QProb.equiv_trans (QProb.add_congr (conditional_pmf u v positive .b) (conditional_pmf u v positive .c)) ?_
  simp only [QProb.Equiv, QProb.add, conditionalWeight, ← Nat.add_mul, Nat.mul_assoc]

private theorem tail_le_reference (u v : Switch) (positive : (source u v).EventPositive evidence) :
    QProb.LE (tail (conditional u v positive)) (tail reference) := by
  apply QProb.le_congr (QProb.equiv_symm (tail_formula u v positive))
    (show QProb.Equiv ⟨1, 4, by decide⟩ (tail reference) from by decide)
  change (leftWeight u v + rightWeight u v) * 4 ≤ 1 * (4 * evidenceWeight u v)
  unfold evidenceWeight
  omega

private theorem not_reference (u v : Switch) (positive : (source u v).EventPositive evidence) :
    ¬ (conditional u v positive).SameLaw reference := by
  intro same
  have each (x : Outcome) : QProb.Equiv
      ⟨conditionalWeight u v x, 4 * evidenceWeight u v,
        Nat.mul_pos (by decide) ((evidence_positive_iff u v).mp positive)⟩ (reference.pmf x) :=
    QProb.equiv_trans (QProb.equiv_symm (conditional_pmf u v positive x)) (same (singletonEvent x))
  have left : 0 < leftWeight u v :=
    (QProb.equiv_num_pos_iff (each .b)).mpr (by decide)
  have right : 0 < rightWeight u v :=
    (QProb.equiv_num_pos_iff (each .c)).mpr (by decide)
  have both : 0 < bothWeight u v :=
    Nat.mul_pos (Nat.pos_of_ne_zero (fun h => by simp [leftWeight, h] at left))
      (Nat.pos_of_ne_zero (fun h => by simp [rightWeight, h] at right))
  have equal := QProb.equiv_trans (QProb.equiv_symm (tail_formula u v positive))
    (QProb.equiv_trans (QProb.add_congr (same (singletonEvent .b)) (same (singletonEvent .c)))
      (show QProb.Equiv (tail reference) ⟨1, 4, by decide⟩ from by decide))
  change (leftWeight u v + rightWeight u v) * 4 = 1 * (4 * evidenceWeight u v) at equal
  unfold evidenceWeight at equal
  omega

/-- Every supported switch model has strictly less entropy than the
limit. The reference cross entropy increases with the total mass on B
and C, which is at most one quarter. Equality of Shannon entropies
would therefore force equality in Gibbs' inequality. Positive masses
at both B and C force positive mass at setting 11, which rules out the
reference law. -/
theorem conditional_entropy_strict (u v : Switch) (positive : (source u v).EventPositive evidence) :
    ExactLog.LE (entropy (conditional u v positive)) (entropy reference) ∧
      ¬ ExactLog.LE (entropy reference) (entropy (conditional u v positive)) := by
  let law := conditional u v positive
  have first := law.entropy_le_crossEntropy reference grid (supported law) (supported reference) referencePositive
  have ordered := (ExactLog.add_le_add_left_iff _ _ baseScore).mpr
    (tailScore_mono _ _ (tail_le_reference u v positive))
  have self := reference.crossEntropy_self grid (supported reference) referencePositive
  have second := (ExactLog.le_congr (ExactLog.equiv_symm (cross_eq_tail law))
    (ExactLog.equiv_trans (ExactLog.equiv_symm (cross_eq_tail reference)) self)).mp ordered
  refine ⟨ExactLog.le_trans first second, ?_⟩
  intro reverse
  have fixed := (ExactLog.equiv_iff_le _ _).mpr
    ⟨(ExactLog.le_congr (ExactLog.equiv_refl _) (ExactLog.equiv_symm self)).mp second,
      ExactLog.le_trans ((ExactLog.le_congr self (ExactLog.equiv_refl _)).mpr reverse) first⟩
  have equal := (ExactLog.equiv_iff_le _ _).mpr ⟨ExactLog.le_trans first second, reverse⟩
  exact not_reference u v positive
    ((law.entropy_eq_of_crossEntropy_eq_iff reference grid (supported law) (supported reference)
      referencePositive fixed).mp equal)

/-- At step m both switches have activation 1/(m+2), so even the first
term has support. Indexing from zero avoids a partial predecessor. -/
def stepSwitch (m : Nat) : Switch := ⟨1, m + 1, by omega⟩

theorem step_activation (m : Nat) :
    (stepSwitch m).activation = ⟨1, m + 2, by omega⟩ := rfl

theorem step_supported (m : Nat) : (source (stepSwitch m) (stepSwitch m)).EventPositive evidence := by
  apply (evidence_positive_iff ..).mpr
  simp [stepSwitch, evidenceWeight, leftWeight, rightWeight, bothWeight]

def stepLaw (m : Nat) : Distro Outcome :=
  conditional (stepSwitch m) (stepSwitch m) (step_supported m)

/-- The unnormalized evidence has only linear growth in m, while the
original independent record has quadratic total weight. -/
theorem step_evidence_bound (m : Nat) :
    QProb.LE ((source (stepSwitch m) (stepSwitch m)).probVal evidence) ⟨2, m + 2, by omega⟩ := by
  change eventMass (source (stepSwitch m) (stepSwitch m)).atoms evidence * (m + 2) ≤
    2 * (((m + 1) + 1) * ((m + 1) + 1) * 4)
  rw [evidence_mass]
  have h : 4 * evidenceWeight (stepSwitch m) (stepSwitch m) ≤ 2 * (m + 2) * 4 := by
    simp only [evidenceWeight, leftWeight, rightWeight, bothWeight, stepSwitch, Nat.one_mul, Nat.mul_one]
    omega
  calc
    _ ≤ (2 * (m + 2) * 4) * (m + 2) := Nat.mul_le_mul_right _ h
    _ = _ := by change 2 * (m + 2) * 4 * (m + 2) = 2 * ((m + 2) * (m + 2) * 4); ac_rfl

/-- This gives a modulus for convergence of the unconditioned evidence
mass to zero, in rational arithmetic and with no assumption that a
positive minimum evidence mass exists. -/
theorem step_evidence_small (tolerance : PositiveRatio) (m : Nat) (later : 2 * tolerance.den ≤ m) :
    QProb.LE ((source (stepSwitch m) (stepSwitch m)).probVal evidence) tolerance.toQProb := by
  refine QProb.le_trans (step_evidence_bound m) ?_
  change 2 * tolerance.den ≤ tolerance.num * (m + 2)
  exact Nat.le_trans (Nat.le_trans later (by omega)) (Nat.le_mul_of_pos_left _ tolerance.num_pos)

private def stepDen (m : Nat) : Nat := 4 * ((m + 1) + (m + 1) + 1)
private theorem stepDen_positive (m : Nat) : 0 < stepDen m := by unfold stepDen; omega
private def stepMass (m : Nat) : Outcome → QProb
  | .a => ⟨3 * ((m + 1) + (m + 1)) + 4, stepDen m, stepDen_positive m⟩
  | .b | .c => ⟨m + 1, stepDen m, stepDen_positive m⟩

private theorem step_pmf (m : Nat) (x : Outcome) : QProb.Equiv ((stepLaw m).pmf x) (stepMass m x) := by
  refine QProb.equiv_trans (conditional_pmf (stepSwitch m) (stepSwitch m) (step_supported m) x) ?_
  cases x <;> simp only [conditionalWeight, leftWeight, rightWeight, bothWeight, stepSwitch,
    Nat.one_mul, Nat.mul_one, evidenceWeight, stepMass, stepDen, QProb.Equiv]

private theorem step_A (m : Nat) :
    QProb.Equiv (stepMass m .a) (QProb.add (reference.pmf .a) ⟨1, stepDen m, stepDen_positive m⟩) := by
  change (3 * ((m + 1) + (m + 1)) + 4) * (8 * stepDen m) = (6 * stepDen m + 8) * stepDen m
  rw [← Nat.mul_assoc]
  apply congrArg (· * stepDen m)
  unfold stepDen
  omega

private theorem step_tail (m : Nat) :
    QProb.Equiv (reference.pmf .b) (QProb.add (stepMass m .b) ⟨1, 2 * stepDen m,
      Nat.mul_pos (by decide) (stepDen_positive m)⟩) := by
  rw [show reference.pmf .b = ⟨1, 8, by decide⟩ from rfl]
  simp only [QProb.Equiv, QProb.add, stepMass, Nat.one_mul]
  have factor : (m + 1) * (2 * stepDen m) + stepDen m = ((m + 1) * 2 + 1) * stepDen m := by
    calc
      _ = ((m + 1) * 2) * stepDen m + stepDen m := by rw [Nat.mul_assoc]
      _ = _ := by simpa only [Nat.one_mul] using (Nat.add_mul ((m + 1) * 2) 1 (stepDen m)).symm
  rw [factor]
  have same : stepDen m * 2 = ((m + 1) * 2 + 1) * 8 := by unfold stepDen; omega
  rw [← Nat.mul_assoc, same]
  ac_rfl

/-- Every singleton differs from its limiting value by at most 1/d for
m at least d. The same modulus controls the entire finite outcome law. -/
theorem step_pmf_close (d : Nat) (positive : 0 < d) (m : Nat) (later : d ≤ m) (x : Outcome) :
    QProb.LE ((stepLaw m).pmf x) (QProb.add (reference.pmf x) ⟨1, d, positive⟩) ∧
    QProb.LE (reference.pmf x) (QProb.add ((stepLaw m).pmf x) ⟨1, d, positive⟩) := by
  let cap : QProb := ⟨1, d, positive⟩
  let loss : QProb := ⟨1, stepDen m, stepDen_positive m⟩
  let halfLoss : QProb := ⟨1, 2 * stepDen m, Nat.mul_pos (by decide) (stepDen_positive m)⟩
  have small : QProb.LE loss cap := by change 1 * d ≤ 1 * stepDen m; unfold stepDen; omega
  have halfSmall : QProb.LE halfLoss cap := by change 1 * d ≤ 1 * (2 * stepDen m); unfold stepDen; omega
  suffices compared : QProb.LE (stepMass m x) (QProb.add (reference.pmf x) cap) ∧
      QProb.LE (reference.pmf x) (QProb.add (stepMass m x) cap) by
    exact ⟨QProb.le_congr (QProb.equiv_symm (step_pmf m x)) (QProb.equiv_refl _) compared.1,
      QProb.le_congr (QProb.equiv_refl _)
        (QProb.add_congr (QProb.equiv_symm (step_pmf m x)) (QProb.equiv_refl _)) compared.2⟩
  cases x with
  | a =>
      refine ⟨QProb.le_congr (QProb.equiv_symm (step_A m)) (QProb.equiv_refl _)
        (QProb.add_le_add (QProb.le_refl _) small), ?_⟩
      exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (step_A m))
        (QProb.le_add_left (reference.pmf .a) loss)) (QProb.le_add_left _ _)
  | b | c =>
      have increases := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (step_tail m))
        (QProb.le_add_left (stepMass m .b) halfLoss)
      exact ⟨QProb.le_trans increases (QProb.le_add_left _ _),
        QProb.le_congr (QProb.equiv_symm (step_tail m)) (QProb.equiv_refl _) (QProb.add_le_add (QProb.le_refl _) halfSmall)⟩

/-- All sufficiently late steps approximate the limiting entropy to the
supplied positive rational tolerance. Continuity here concerns the
conditional outcome law. It does not impose a lower bound on evidence. -/
theorem step_entropy_close (tolerance : PositiveRatio) (m : Nat)
    (later : (grid.continuityThreshold tolerance.toQProb).den ≤ m) :
    ExactLog.LE (entropy reference)
      (ExactLog.add (entropy (stepLaw m)) (ExactLog.ofSignedRatio tolerance.toQProb.toSignedRatio)) := by
  let threshold := grid.continuityThreshold tolerance.toQProb
  have coordinate (x : Outcome) := step_pmf_close threshold.den threshold.den_pos m later x
  exact ((stepLaw m).entropy_uniform_continuity reference grid (supported _) (supported _)
    tolerance.toQProb tolerance.num_pos (fun x _ => (coordinate x).1) (fun x _ => (coordinate x).2)).2

/-- The continuity modulus supplies a concrete rational supported witness
for every requested tolerance. -/
theorem near_supremum (tolerance : PositiveRatio) :
    ExactLog.LE (entropy reference)
      (ExactLog.add (entropy (stepLaw (grid.continuityThreshold tolerance.toQProb).den))
        (ExactLog.ofSignedRatio tolerance.toQProb.toSignedRatio)) :=
  step_entropy_close tolerance _ (Nat.le_refl _)

/-- The entropy of the reference is the least upper bound over all
supported rational switch parameters. The preceding strict inequality
shows that no model in that family attains this bound. -/
theorem supremum_le (upper : ExactLog)
    (bounds : ∀ u v positive, ExactLog.LE (entropy (conditional u v positive)) upper) :
    ExactLog.LE (entropy reference) upper := by
  apply ExactLog.le_of_forall_rational_error
  intro tolerance
  let m := (grid.continuityThreshold tolerance.toQProb).den
  exact ExactLog.le_trans (near_supremum tolerance)
    ((ExactLog.add_le_add_right_iff _ _ _).mpr (bounds (stepSwitch m) (stepSwitch m) (step_supported m)))

end Thesis.Examples.TwoSwitchConditionalEntropy
