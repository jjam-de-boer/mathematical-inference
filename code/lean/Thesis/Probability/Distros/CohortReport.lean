import Thesis.Probability.Distros.FiniteWallis
import Thesis.Probability.Distros.EmpiricalUrnGap
import Thesis.Probability.Distros.EntropyBoxSearch

/-!
# Best feasible histogram at a specified cohort size

An IID reference urn and a Boolean report on histograms specify the
finite conditioning problem. The scan minimizes empirical KL over
supported histograms passing the report, using exact comparisons.
Failure is current-size null evidence. Feasibility of constraints on
arbitrary rational probability vectors is a separate problem.
-/

namespace Thesis.Probability.Distros

open Combinatorics FiniteProbRecord ExactLog

namespace SupportedType

theorem of_monomial_pos {counts weights : List Nat} (shape : counts.length = weights.length)
    (live : 0 < natMonomial weights counts) : SupportedType counts weights := by
  induction counts generalizing weights with
  | nil =>
      cases weights with
      | nil => exact .empty
      | cons head tail => cases shape
  | cons count counts ih =>
      cases weights with
      | nil => cases shape
      | cons weight weights =>
          change 0 < weight ^ count * natMonomial weights counts at live
          refine .cons (fun used => ?_) (ih (Nat.succ.inj shape) (Nat.pos_of_mul_pos_left live))
          by_cases possible : 0 < weight
          · exact possible
          · have zero := Nat.eq_zero_of_not_pos possible
            have head := Nat.pos_of_mul_pos_right live
            rw [zero, Nat.zero_pow used] at head
            exact False.elim (Nat.lt_irrefl _ head)

theorem of_positive_type (n : Nat) (counts weights : List Nat) (positive : 0 < weights.sum)
    (shape : counts.length = weights.length) (size : counts.sum = n)
    (live : 0 < ((multinomialDistro n weights positive).pmf counts).num) : SupportedType counts weights := by
  apply of_monomial_pos shape
  have written := (QProb.equiv_num_pos_iff (multinomial_pmf_highestOrder n weights counts positive shape size)).mp live
  change 0 < (fallingFactorial n n * natMonomial weights counts) * 1 at written
  exact Nat.pos_of_mul_pos_left (by simpa only [Nat.mul_one] using written)

end SupportedType

/-- A histogram report describes the conditioning event for one fixed-size
IID experiment. It can admit more than one empirical law. -/
structure CohortReport where
  draws : Nat
  drawsPositive : 0 < draws
  weights : List Nat
  weightsPositive : 0 < weights.sum
  accepts : Event (List Nat)

namespace CohortReport

variable (R : CohortReport)

def law : Distro (List Nat) := multinomialDistro R.draws R.weights R.weightsPositive

structure Fit where
  counts : List Nat
  size : counts.sum = R.draws
  support : SupportedType counts R.weights
  accepted : R.accepts counts = true

def Fit.kl (fit : R.Fit) : ExactLog :=
  fit.support.empiricalKL (fit.size.symm ▸ R.drawsPositive) R.weightsPositive

/-- The selected type as an empirical probability vector, including
the coordinates never observed in this cohort. -/
def Fit.empirical (fit : R.Fit) : ProbabilityVector :=
  ProbabilityVector.ofCounts fit.counts R.draws R.drawsPositive fit.size

private theorem support_shape {counts weights : List Nat} (supported : SupportedType counts weights) :
    counts.length = weights.length := by
  induction supported with
  | empty => rfl
  | cons _ rest ih => simpa only [List.length_cons] using congrArg Nat.succ ih

private theorem uniformCell (m : Nat) (live : 0 < m) (p : QProb) :
    Equiv (finiteKLTerm p ⟨1, m, live⟩)
      (sub (scaleRatio p (log (PositiveRatio.ofNat m live))) (entropyTerm p)) := by
  by_cases used : 0 < p.num
  · let odds : PositiveRatio := ⟨p.num, p.den, used, p.den_pos⟩
    let size := PositiveRatio.ofNat m live
    have qpos : 0 < (⟨1, m, live⟩ : QProb).num := Nat.zero_lt_one
    simp only [finiteKLTerm, relativeEntropyTerm, entropyTerm, dif_pos qpos, dif_pos used]
    change Equiv (scaleRatio p (log (odds.mul size)))
      (sub (scaleRatio p (log size)) (scaleRatio p (log odds.inv)))
    rw [← log_mul]
    have double : Equiv (neg (log odds.inv)) (log odds) := by
      rw [log_inv, neg_neg]
      exact equiv_refl _
    rw [sub, ← scaleRatio_neg]
    exact equiv_trans (scaleRatio_add_value _ _ _) <|
      equiv_trans (add_comm _ _) (add_congr (equiv_refl _) (equiv_symm (scaleRatio_value_congr p double)))
  · have empty := Nat.eq_zero_of_not_pos used
    rw [finiteKLTerm_of_zero _ _ empty, entropyTerm_zero_num _ empty]
    have noMass : QProb.Equiv p QProb.zero := by simp [QProb.Equiv, QProb.zero, empty]
    have absent := equiv_trans (scaleRatio_weight_congr noMass (log (PositiveRatio.ofNat m live)))
      (scaleRatio_zero_weight _)
    exact equiv_symm (equiv_trans (add_congr absent (equiv_refl _)) (add_neg _))

private theorem uniformPairs (counts : List Nat) (m n : Nat) (mPos : 0 < m) (nPos : 0 < n) :
    SupportedType.normalizedPairs n m nPos mPos counts (List.replicate counts.length 1) =
      counts.map (fun count => ((⟨count, n, nPos⟩ : QProb), (⟨1, m, mPos⟩ : QProb))) := by
  induction counts with
  | nil => rfl
  | cons count counts ih =>
      simp only [List.length_cons, List.replicate_succ, SupportedType.normalizedPairs, List.map_cons, ih]

/-- At a declared uniform ticket reference, all feasible fits share
the same log-cardinality offset. This identifies the output criterion
of the native histogram selector with maximum empirical entropy. -/
theorem Fit.kl_uniform (fit : R.Fit) (fair : R.weights = List.replicate R.weights.length 1) :
    Equiv (Fit.kl R fit)
      (sub (log (PositiveRatio.ofNat R.weights.sum R.weightsPositive)) (Fit.empirical R fit).entropy) := by
  let p := Fit.empirical R fit
  let card := log (PositiveRatio.ofNat R.weights.sum R.weightsPositive)
  have length := support_shape fit.support
  have formatted : R.weights = List.replicate fit.counts.length 1 := by rw [length]; exact fair
  have pairs := fit.support.empiricalKL_eq_finiteKLSum (fit.size.symm ▸ R.drawsPositive) R.weightsPositive
  change Equiv (Fit.kl R fit) _ at pairs
  have layout :
      SupportedType.normalizedPairs fit.counts.sum R.weights.sum (fit.size.symm ▸ R.drawsPositive)
        R.weightsPositive fit.counts R.weights =
      p.masses.map (fun prob => (prob, (⟨1, R.weights.sum, R.weightsPositive⟩ : QProb))) := by
    let m := R.weights.sum
    let good := R.weightsPositive
    change SupportedType.normalizedPairs fit.counts.sum m (fit.size.symm ▸ R.drawsPositive) good
      fit.counts R.weights = _
    conv => lhs; arg 6; rw [formatted]
    rw [uniformPairs]
    simp only [p, Fit.empirical, ProbabilityVector.ofCounts, List.map_map, Function.comp_def]
    simp only [fit.size]
    rfl
  rw [layout] at pairs
  refine equiv_trans pairs ?_
  unfold finiteKLSum
  simp only [List.map_map, Function.comp_def]
  refine equiv_trans (ExactLog.listSum_map_congr p.masses _ (fun cell => sub (scaleRatio cell card) (entropyTerm cell))
    (fun cell _ => uniformCell _ _ cell)) ?_
  refine equiv_trans (ExactLog.listSum_map_add p.masses _ _) (add_congr ?_ ?_)
  · exact equiv_trans (listSum_scaleRatio_weights p.masses card)
      (equiv_trans (scaleRatio_weight_congr p.normalized card) (by rw [scaleRatio_one]; exact equiv_refl _))
  · rw [listSum_map_neg]
    exact equiv_refl _

/-- The KL minimizer returned by the histogram scan is a MaxEnt fit
whenever the declared reference has one fair ticket per color. -/
theorem Fit.maxEntropy_of_optimal (fit : R.Fit)
    (fair : R.weights = List.replicate R.weights.length 1)
    (optimal : ∀ other : R.Fit, LE (Fit.kl R fit) (Fit.kl R other)) (other : R.Fit) :
    LE (Fit.empirical R other).entropy (Fit.empirical R fit).entropy := by
  have order := (le_congr (Fit.kl_uniform R fit fair) (Fit.kl_uniform R other fair)).mp (optimal other)
  exact (neg_le_neg_iff _ _).mp ((add_le_add_left_iff _ _ _).mp order)

theorem Fit.positive (fit : R.Fit) : 0 < (R.law.pmf fit.counts).num := by
  let live : 0 < fit.counts.sum := fit.size.symm ▸ R.drawsPositive
  let self := multinomialDistro fit.counts.sum fit.counts live
  have lower := self_type_mass_lower fit.counts live
  have own : 0 < (self.pmf fit.counts).num :=
    Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.zero_lt_one self.record.den_pos) lower)
  have link := (QProb.equiv_num_pos_iff (fit.support.type_probability_ratio live R.weightsPositive)).mpr own
  have seen := Nat.pos_of_mul_pos_right link
  dsimp only [law]
  simpa only [fit.size] using seen

theorem Fit.evidence_positive (fit : R.Fit) : R.law.record.EventPositive R.accepts := by
  exact Nat.lt_of_lt_of_le (fit.positive) (eventMass_mono _ (singletonEvent fit.counts) R.accepts
    (fun counts equal => (of_decide_eq_true equal).symm ▸ fit.accepted))

private def fitAtom (atom : {a // a ∈ R.law.record.atoms}) : Option R.Fit :=
  if used : 0 < atom.val.2 then
    if accepted : R.accepts atom.val.1 = true then
      let info := multinomialAtoms_support R.draws R.weights atom.val atom.property
      some ⟨atom.val.1, info.2, SupportedType.of_positive_type R.draws _ _ R.weightsPositive info.1 info.2
        (Nat.lt_of_lt_of_le used (weight_le_singleton _ atom.val atom.property)), accepted⟩
    else none
  else none

private def fits : List R.Fit := R.law.record.atoms.attach.filterMap R.fitAtom

private theorem Fit.mem_fits (fit : R.Fit) : fit ∈ R.fits := by
  obtain ⟨atom, listed, used, atCounts⟩ :=
    (eventMass_pos_iff_exists_atom R.law.record.atoms (singletonEvent fit.counts)).mp fit.positive
  have same : atom.1 = fit.counts := of_decide_eq_true atCounts
  apply List.mem_filterMap.mpr
  refine ⟨⟨atom, listed⟩, List.mem_attach _ _, ?_⟩
  have accepted : R.accepts atom.1 = true := same.symm ▸ fit.accepted
  simp only [fitAtom, used, accepted, dif_pos]
  cases fit
  cases atom
  cases same
  rfl

/-- Successful minimization includes a fitted histogram and the global
comparison across all originally supported feasible histograms. -/
inductive Selection where
  | unsupported (null : ¬ R.law.record.EventPositive R.accepts)
  | minimum (best : R.Fit) (optimal : ∀ other : R.Fit, LE (Fit.kl R best) (Fit.kl R other))

def select : R.Selection := by
  cases candidates : R.fits with
  | nil =>
      apply Selection.unsupported
      intro live
      obtain ⟨atom, listed, used, accepted⟩ := (eventMass_pos_iff_exists_atom _ _).mp live
      have picked : ∃ fit, R.fitAtom ⟨atom, listed⟩ = some fit := by
        simp only [fitAtom, used, accepted, dif_pos]
        exact ⟨_, rfl⟩
      obtain ⟨fit, selected⟩ := picked
      have belongs : fit ∈ R.fits := List.mem_filterMap.mpr ⟨_, List.mem_attach _ _, selected⟩
      rw [candidates] at belongs
      exact List.not_mem_nil belongs
  | cons first rest =>
      let score := fun fit : R.Fit => neg (Fit.kl R fit)
      let best := PartialMomentProblem.selectScoreMaximum score first rest
      refine .minimum best (fun other => (neg_le_neg_iff _ _).mp ?_)
      have bounds := PartialMomentProblem.selectScoreMaximum_bounds score first rest
      have listed := Fit.mem_fits R other
      rw [candidates] at listed
      rcases List.mem_cons.mp listed with rfl | later
      · exact bounds.1
      · exact bounds.2 _ later

/-- Construct the certified type from positivity of its actual occupancy
probability. The witness comes from a listed contributing atom. -/
def fitOfPositive (counts : List Nat) (used : 0 < (R.law.pmf counts).num)
    (accepted : R.accepts counts = true) : R.Fit := by
  have shape : counts.length = R.weights.length ∧ counts.sum = R.draws := by
    obtain ⟨atom, listed, _, hit⟩ :=
      (eventMass_pos_iff_exists_atom R.law.record.atoms (singletonEvent counts)).mp used
    have same : atom.1 = counts := of_decide_eq_true hit
    exact same ▸ multinomialAtoms_support R.draws R.weights atom listed
  exact ⟨counts, shape.2, SupportedType.of_positive_type _ _ _ R.weightsPositive shape.1 shape.2 used, accepted⟩

/-- Only supported histograms passing the report can count as a
KL-separated departure from the indicated fit. -/
def separated (best : R.Fit) (factor : PositiveRatio) : Event (List Nat) := fun counts =>
  if live : 0 < (R.law.pmf counts).num then
    if accepted : R.accepts counts = true then
      decide (LE (add (log factor) (Fit.kl R best)) (Fit.kl R (R.fitOfPositive counts live accepted)))
    else false
  else false

/-- At the declared finite size, a factor greater than one is a positive
KL gap. For a selected minimizer, this is a bound away from the best
supported feasible histogram. The bound also holds for any fitted witness. -/
theorem conditional_KL_tail (best : R.Fit) (factor : PositiveRatio) :
    let power := factor.pow R.draws
    QProb.LE ((R.law.conditionOn R.accepts (Fit.evidence_positive R best)).record.probVal
      (R.separated best factor))
      ⟨((R.draws + 1) ^ R.weights.length * (R.draws + 1) ^ R.weights.length) * power.den,
        power.num, power.num_pos⟩ := by
  rcases R with ⟨draws, positive, weights, weightPositive, accepts⟩
  rcases best with ⟨counts, size, support, accepted⟩
  change counts.sum = draws at size
  subst draws
  let R : CohortReport := ⟨counts.sum, positive, weights, weightPositive, accepts⟩
  let best : R.Fit := ⟨counts, rfl, support, accepted⟩
  have separation : ∀ atom ∈ R.law.record.atoms, 0 < atom.2 →
      (accepts atom.1 && R.separated best factor atom.1) = true →
      ∃ origin : SupportedType atom.1 weights, ∀ live : 0 < atom.1.sum,
        LE (add (log factor) (support.empiricalKL positive weightPositive)) (origin.empiricalKL live weightPositive) := by
    intro atom listed used seen
    have actual : 0 < (R.law.pmf atom.1).num :=
      Nat.lt_of_lt_of_le used (weight_le_singleton _ atom listed)
    have acceptsAtom : R.accepts atom.1 = true := (Bool.and_eq_true_iff.mp seen).1
    have bad := (Bool.and_eq_true_iff.mp seen).2
    have gap : LE (add (log factor) (Fit.kl R best))
        (Fit.kl R (R.fitOfPositive atom.1 actual acceptsAtom)) := by
      exact of_decide_eq_true (by simpa only [separated, dif_pos actual, dif_pos acceptsAtom] using bad)
    exact ⟨(R.fitOfPositive atom.1 actual acceptsAtom).support, fun _ => gap⟩
  obtain ⟨_, estimate⟩ := empirical_KL_tail weights counts weightPositive positive support accepts
    (R.separated best factor) accepted factor separation
  exact estimate

end CohortReport
end Thesis.Probability.Distros
