import Thesis.Probability.ConstructiveRealRationalEntropyLaw
import Thesis.Probability.ConstructiveRealGibbsFamily
import Thesis.Probability.ConstructiveRealGibbsTiltOptimality
import Thesis.Probability.ConstructiveRealLogInverse
import Thesis.Probability.ConstructiveRealLogOrder

/-!
# Checking an externally proposed maximum-entropy fit

The candidate is an exact rational simplex point. Each original closed
inequality must hold exactly, and each proposed inequality multiplier
must be nonnegative. An equality can be encoded as two opposing rows,
so those signs still permit an arbitrary effective equality multiplier.

The candidate supplies the lower objective value. The log partition
with the proposed multipliers supplies a universal upper bound, even
when the multipliers are far from an optimum. Positive reference
weights allow the same checker to price orbit multiplicities. Both
objective and tolerance are expressed in bits. The returned gap includes
rational enclosure error. A wide gap and an invalid proposal are
separate outcomes.
-/

namespace Thesis.Probability.Distros.RationalEntropyProblem

open ConstructiveReal RationalLinear

variable {variables : Nat}

private theorem sum_transpose (xs : List A) (ys : List B) (term : A → B → ConstructiveReal) :
    Equiv (listSum (xs.map fun x => listSum (ys.map (term x))))
      (listSum (ys.map fun y => listSum (xs.map fun x => term x y))) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, listSum]
      induction ys with
      | nil => exact equiv_refl _
      | cons y ys ih =>
          simp only [List.map_cons, listSum]
          exact equiv_trans ih (equiv_symm (zero_add _))
  | cons x rest ih =>
      simp only [List.map_cons, listSum]
      exact equiv_trans (add_congr (equiv_refl _) ih)
        (equiv_symm (listSum_map_add ys (term x) (fun y => listSum (rest.map fun other => term other y))))

/-- Use the original closed rows as Gibbs features, with declared
positive weights on the finite coordinates. -/
def externalFamily (problem : RationalEntropyProblem variables) (reference : Fin variables → PositiveRatio) :
    FiniteGibbsFamily variables problem.rows.length :=
  ⟨problem.nonempty, reference, fun r i => (problem.rows.get r).coefficients i⟩

/-- Reference-weighted entropy in bits. The second term is the mean
base-two logarithm of the declared reference weights. The implementation
forms both terms in natural units and then calibrates them together. -/
def weightedEntropyBits {problem : RationalEntropyProblem variables} (reference : Fin variables → PositiveRatio)
    (law : problem.RealLaw) : ConstructiveReal :=
  mul (add (mul law.entropy lnTwo)
    (FiniteLinear.pair variables (problem.externalFamily reference).logReference (fun i => (law.mass i).value)))
    RationalLogSecant.limit

/-- The checked objective is the Shannon entropy in bits plus the mean
logarithm of the reference weight, with the same base-two units. -/
theorem weightedEntropyBits_formula {problem : RationalEntropyProblem variables}
    (reference : Fin variables → PositiveRatio) (law : problem.RealLaw) :
    Equiv (weightedEntropyBits reference law)
      (add law.entropy (FiniteLinear.pair variables (fun i => (ExactLog.log (reference i)).interpret)
        (fun i => (law.mass i).value))) := by
  let family := problem.externalFamily reference
  let probabilities := fun i => (law.mass i).value
  let convert := RationalLogSecant.limit
  have unit : Equiv (mul lnTwo convert) one :=
    equiv_trans (mul_comm _ _) coefficient_mul_lnTwo
  have first : Equiv (mul (mul law.entropy lnTwo) convert) law.entropy :=
    equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) unit) (mul_one _))
  have referenceUnits (i : Fin variables) :
      Equiv (mul convert (family.logReference i)) (ExactLog.log (reference i)).interpret := by
    change Equiv (mul convert ((ofSignedRatio (reference i).toSignedRatio).positiveLn (reference i) (le_refl _))) _
    exact equiv_trans (mul_comm _ _) (equiv_trans
      (equiv_symm (positiveLog2_from_positiveLn _ _ _)) (positiveLog2_ofPositiveRatio _ _ _))
  have second := equiv_trans (mul_comm (FiniteLinear.pair variables family.logReference probabilities) convert)
    (equiv_trans (equiv_symm (FiniteLinear.pair_scale_first variables convert family.logReference probabilities))
      (FiniteLinear.pair_congr variables _ _ _ _ referenceUnits (fun _ => equiv_refl _)))
  exact equiv_trans (add_mul _ _ _) (add_congr first second)

private def parameterValues (parameters : Fin n → SignedRatio) (i : Fin n) : ConstructiveReal :=
  ofSignedRatio (parameters i)

/-- Evaluate the weak-duality upper bound for any proposed multipliers.
The multiplier vector is checked separately by the public verifier. -/
def externalDualBits (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (parameters : Fin problem.rows.length → SignedRatio) :
    ConstructiveReal :=
  mul (add ((problem.externalFamily reference).logPartition (parameterValues parameters))
    (realRationalDot problem.rows.length (fun r => (problem.rows.get r).bound) (parameterValues parameters)))
    RationalLogSecant.limit

private theorem energy_row_expectations (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (parameters : Fin problem.rows.length → SignedRatio)
    (law : problem.RealLaw) :
    Equiv (FiniteLinear.pair variables ((problem.externalFamily reference).score (parameterValues parameters))
      (fun i => (law.mass i).value))
      (FiniteLinear.pair problem.rows.length (parameterValues parameters)
        (fun r => realRationalDot variables (problem.rows.get r).coefficients (fun i => (law.mass i).value))) := by
  let columns := List.finRange variables
  let rows := List.finRange problem.rows.length
  let p := fun i => (law.mass i).value
  let params := parameterValues parameters
  let coefficient := fun r i => ofSignedRatio ((problem.rows.get r).coefficients i)
  let terms := fun i r => mul (mul (coefficient r i) (params r)) (p i)
  have expand (i : Fin variables) :
      Equiv (mul ((problem.externalFamily reference).score params i) (p i))
        (listSum (rows.map (terms i))) := by
    refine equiv_trans (mul_congr (realRationalDot_pair _ _ _) (equiv_refl _)) ?_
    simpa only [rows, terms, coefficient, externalFamily, FiniteLinear.pair, List.map_map, Function.comp_def] using
      listSum_mul (rows.map fun r => mul (coefficient r i) (params r)) (p i)
  have collect (r : Fin problem.rows.length) :
      Equiv (listSum (columns.map fun i => terms i r))
        (mul (params r) (realRationalDot variables (problem.rows.get r).coefficients p)) := by
    have reorder (i : Fin variables) :
        Equiv (terms i r) (mul (mul (coefficient r i) (p i)) (params r)) :=
      equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) (mul_comm _ _))
        (equiv_symm (mul_assoc _ _ _)))
    refine equiv_trans (listSum_map_congr columns _ _ (fun i _ => reorder i)) ?_
    have factored := listSum_mul (columns.map fun i => mul (coefficient r i) (p i)) (params r)
    rw [List.map_map] at factored
    exact equiv_trans (equiv_symm factored) (equiv_trans (mul_comm _ _)
      (mul_congr (equiv_refl _) (equiv_symm (realRationalDot_pair _ _ _))))
  exact equiv_trans (listSum_map_congr columns _ _ (fun i _ => expand i))
    (equiv_trans (sum_transpose columns rows terms) (listSum_map_congr rows _ _ (fun r _ => collect r)))

/-- Weak duality over all exact feasible laws, including auxiliary real
laws and feasible faces with zero probabilities. -/
theorem externalDualBits_bound (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (parameters : Fin problem.rows.length → SignedRatio)
    (nonnegative : ∀ r, SignedRatio.Nonnegative (parameters r)) (law : problem.RealLaw) :
    LE (weightedEntropyBits reference law) (problem.externalDualBits reference parameters) := by
  let family := problem.externalFamily reference
  let params := parameterValues parameters
  let values := fun i => (law.mass i).value
  have weighted : LE (FiniteLinear.pair problem.rows.length params
      (fun r => realRationalDot variables (problem.rows.get r).coefficients values))
      (FiniteLinear.pair problem.rows.length params (fun r => ofSignedRatio (problem.rows.get r).bound)) := by
    apply listSum_map_mono
    intro r _
    have valid := law.valid (problem.rows.get r) (List.get_mem ..)
    have positive : LE zero (params r) :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr (nonnegative r))
    exact mul_le_mul_nonnegative positive valid
  have energyBound : LE (FiniteLinear.pair variables (family.score params) values)
      (realRationalDot problem.rows.length (fun r => (problem.rows.get r).bound) params) :=
    (le_congr (equiv_symm (energy_row_expectations problem reference parameters law))
      (equiv_trans (FiniteLinear.pair_comm _ _ _) (equiv_symm (realRationalDot_pair _ _ _)))).mp weighted
  have initial := (family.asTilt params).weighted_upper_bound one law.mass law.normalized
  have natural := le_trans initial (add_le_add (le_refl _) (le_trans
    ((le_congr (one_mul _) (equiv_refl _)).mpr (le_refl _)) energyBound))
  have coefficientPositive : LE zero RationalLogSecant.limit :=
    le_trans ((ofSignedRatio_le_iff SignedRatio.zero SignedRatio.one).mpr (by decide)) RationalLogSecant.one_le_limit
  exact mul_le_mul_nonnegative_right coefficientPositive natural

/-- The candidate satisfies normalization and every original inequality
as rational comparisons. -/
def CandidateFeasible (problem : RationalEntropyProblem variables) (candidate : Fin variables → SignedRatio) : Prop :=
  Simplex candidate ∧ ∀ row ∈ problem.rows, row.Holds candidate

instance (problem : RationalEntropyProblem variables) (candidate : Fin variables → SignedRatio) :
    Decidable (problem.CandidateFeasible candidate) :=
  decidable_of_iff (Satisfies (simplexRows variables) candidate ∧ ∀ row ∈ problem.rows, row.Holds candidate)
    (and_congr (satisfies_simplex_iff variables candidate) Iff.rfl)

/-- Every closed inequality has a nonnegative multiplier. For an exact
moment, use one multiplier for each of its two opposing inequalities. -/
def MultipliersValid (problem : RationalEntropyProblem variables)
    (parameters : Fin problem.rows.length → SignedRatio) : Prop :=
  ∀ r ∈ List.finRange problem.rows.length, SignedRatio.Nonnegative (parameters r)

instance (problem : RationalEntropyProblem variables) (parameters : Fin problem.rows.length → SignedRatio) :
    Decidable (problem.MultipliersValid parameters) :=
  inferInstanceAs (Decidable (∀ r ∈ List.finRange problem.rows.length, SignedRatio.Nonnegative (parameters r)))

def candidateLaw (problem : RationalEntropyProblem variables) (candidate : Fin variables → SignedRatio)
    (valid : problem.CandidateFeasible candidate) : problem.RealLaw :=
  .ofRationalVector problem candidate valid.1 valid.2

private def candidateMass (value : SignedRatio) : QProb := ⟨value.num.toNat, value.den, value.den_pos⟩

private def primalTerm (reference : PositiveRatio) (mass : QProb) : ExactLog :=
  if positive : 0 < mass.num then
    ExactLog.scaleRatio mass (ExactLog.log (reference.mul (PositiveRatio.inv ⟨mass.num, mass.den, positive, mass.den_pos⟩)))
  else ExactLog.zero

private theorem primalTerm_eq (reference : PositiveRatio) (mass : QProb) :
    ExactLog.Equiv (primalTerm reference mass)
      (ExactLog.add (entropyTerm mass) (ExactLog.scaleRatio mass (ExactLog.log reference))) := by
  by_cases positive : 0 < mass.num
  · simp only [primalTerm, entropyTerm, dif_pos positive]
    rw [← ExactLog.log_mul]
    exact ExactLog.equiv_trans (ExactLog.scaleRatio_add_value ..) (ExactLog.add_comm ..)
  · have empty := Nat.eq_zero_of_not_pos positive
    rw [primalTerm, dif_neg positive, entropyTerm_zero_num _ empty, ExactLog.zero_add]
    refine ExactLog.equiv_symm (ExactLog.equiv_trans (ExactLog.scaleRatio_weight_congr ?_ _) (ExactLog.scaleRatio_zero_weight _))
    simp [QProb.Equiv, QProb.zero, empty]

/-- Compute the candidate objective directly from its rational masses.
Each positive coordinate uses a single exact logarithm of its reference
weight divided by its mass. Zero coordinates use the exact zero. -/
def externalPrimalBits (reference : Fin variables → PositiveRatio)
    (candidate : Fin variables → SignedRatio) : ConstructiveReal :=
  listSum ((List.finRange variables).map fun i => (primalTerm (reference i) (candidateMass (candidate i))).interpret)

private theorem externalPrimalBits_eq {problem : RationalEntropyProblem variables}
    (reference : Fin variables → PositiveRatio) (candidate : Fin variables → SignedRatio)
    (valid : problem.CandidateFeasible candidate) :
    Equiv (externalPrimalBits reference candidate) (weightedEntropyBits reference (problem.candidateLaw candidate valid)) := by
  let law := problem.candidateLaw candidate valid
  have candidateMass_embedded (i : Fin variables) : (candidateMass (candidate i)).toSignedRatio = candidate i := by
    have cast : (Int.ofNat (candidate i).num.toNat) = (candidate i).num := Int.toNat_of_nonneg (valid.1.1 i)
    rcases e : candidate i with ⟨num, den, positive⟩
    simp only [e] at cast
    change (⟨Int.ofNat num.toNat, den, positive⟩ : SignedRatio) = ⟨num, den, positive⟩
    rw [cast]
  have cell (i : Fin variables) : Equiv (rationalEntropyTerm (candidateMass (candidate i))) (law.mass i).entropy := by
    have same := candidateMass_embedded i
    have nonnegative := (law.mass i).nonnegative
    have bounded := (law.mass i).bounded
    change LE zero (ofSignedRatio (candidate i)) at nonnegative
    change LE (ofSignedRatio (candidate i)) one at bounded
    rw [← same] at nonnegative bounded
    exact equiv_trans (equiv_symm (realEntropyTerm_ofQProb (candidateMass (candidate i)) nonnegative bounded))
      (realEntropyTerm_congr (by rw [same]; exact equiv_refl _) nonnegative (law.mass i).nonnegative bounded (law.mass i).bounded)
  refine equiv_trans ?_ (equiv_symm (weightedEntropyBits_formula reference law))
  refine equiv_trans (listSum_map_congr (List.finRange variables) _
    (fun i => add (rationalEntropyTerm (candidateMass (candidate i)))
      (mul (ExactLog.log (reference i)).interpret (ofSignedRatio (candidate i)))) (fun i _ => ?_)) ?_
  · let mass := candidateMass (candidate i)
    let reward := ExactLog.log (reference i)
    have scaled := equiv_trans (ExactLog.interpret_scaleRatio mass reward)
      (equiv_trans (scaleRatio_mul mass reward.interpret) (mul_comm ..))
    rw [candidateMass_embedded i] at scaled
    exact equiv_trans (ExactLog.interpret_congr (primalTerm_eq (reference i) mass))
      (equiv_trans (ExactLog.interpret_add ..) (add_congr (equiv_refl _) scaled))
  refine equiv_trans (listSum_map_add _ _ _) (add_congr ?_ (equiv_refl _))
  unfold RealLaw.entropy realEntropySum
  rw [List.map_map]
  exact listSum_map_congr _ _ _ (fun i _ => cell i)

private theorem embedded_rationalDot (size : Nat) (coefficients values : Fin size → SignedRatio) :
    Equiv (realRationalDot size coefficients (fun i => ofSignedRatio (values i)))
      (ofSignedRatio (rationalDot size coefficients values)) := by
  induction size with
  | zero => exact equiv_refl _
  | succ size ih =>
      exact equiv_trans (add_congr (ofSignedRatio_mul _ _)
        (ih (fun i => coefficients i.castSucc) (fun i => values i.castSucc))) (ofSignedRatio_add _ _)

private def zeroScores (problem : RationalEntropyProblem variables)
    (parameters : Fin problem.rows.length → SignedRatio) : Prop :=
  ∀ i ∈ List.finRange variables,
    (rationalDot problem.rows.length (fun j => (problem.rows.get j).coefficients i) parameters).num = 0

private instance (problem : RationalEntropyProblem variables) (parameters : Fin problem.rows.length → SignedRatio) :
    Decidable (zeroScores problem parameters) := inferInstanceAs (Decidable (∀ i ∈ List.finRange variables, _ = (0 : Int)))

private theorem reference_sum_positive (reference : Fin variables → PositiveRatio) (cells : List (Fin variables))
    (nonempty : cells ≠ []) : 0 < (QProb.listSum (cells.map fun i => (reference i).toQProb)).num := by
  cases cells with
  | nil => exact False.elim (nonempty rfl)
  | cons i rest =>
      change 0 < (reference i).num * (QProb.listSum _).den + _
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (reference i).num_pos (QProb.listSum _).den_pos) (Nat.le_add_right _ _)

private def referenceSum (problem : RationalEntropyProblem variables) (reference : Fin variables → PositiveRatio) : PositiveRatio :=
  let total := QProb.listSum ((List.finRange variables).map fun i => (reference i).toQProb)
  ⟨total.num, total.den, reference_sum_positive reference _ (fun empty =>
    List.not_mem_nil (α := Fin variables) (a := ⟨0, problem.nonempty⟩) (empty ▸ List.mem_finRange _)), total.den_pos⟩

private theorem sum_embedded_qprob (values : List QProb) :
    Equiv (listSum (values.map fun value => ofSignedRatio value.toSignedRatio))
      (ofSignedRatio (QProb.listSum values).toSignedRatio) := by
  induction values with
  | nil => exact equiv_refl _
  | cons head rest ih =>
      change Equiv (add (ofSignedRatio head.toSignedRatio) (listSum _))
        (ofSignedRatio (QProb.add head (QProb.listSum rest)).toSignedRatio)
      rw [QProb.toSignedRatio_add]
      exact equiv_trans (add_congr (equiv_refl _) ih) (ofSignedRatio_add ..)

/-- If the scores vanish on the entire grid, the partition is the
rational sum of the reference weights. In that case compute its bit
logarithm directly and retain any slack-row multiplier penalty. -/
def evaluateExternalDual (problem : RationalEntropyProblem variables) (reference : Fin variables → PositiveRatio)
    (parameters : Fin problem.rows.length → SignedRatio) : ConstructiveReal :=
  if zeroScores problem parameters then
    add (rationalLog2 (problem.referenceSum reference))
      (mul (ofSignedRatio (rationalDot problem.rows.length (fun r => (problem.rows.get r).bound) parameters)) RationalLogSecant.limit)
  else problem.externalDualBits reference parameters

private theorem evaluateExternalDual_eq (problem : RationalEntropyProblem variables) (reference : Fin variables → PositiveRatio)
    (parameters : Fin problem.rows.length → SignedRatio) :
    Equiv (problem.evaluateExternalDual reference parameters) (problem.externalDualBits reference parameters) := by
  unfold evaluateExternalDual
  split
  next vanishes =>
    let family := problem.externalFamily reference
    let actual := family.asTilt (parameterValues parameters)
    let total := problem.referenceSum reference
    have simplifyWeight (i : Fin variables) :
        Equiv (actual.weight one i) (ofSignedRatio (reference i).toSignedRatio) := by
      let value := rationalDot problem.rows.length (fun j => (problem.rows.get j).coefficients i) parameters
      have rationalZero : SignedRatio.Equiv value SignedRatio.zero := by
        have zeroNum := vanishes i (List.mem_finRange i)
        change value.num = 0 at zeroNum
        simp only [SignedRatio.Equiv, SignedRatio.zero, zeroNum, Int.zero_mul]
      have scoreZero := equiv_trans (embedded_rationalDot problem.rows.length
        (fun j => (problem.rows.get j).coefficients i) parameters) ((ofSignedRatio_equiv_iff _ _).mpr rationalZero)
      have zeroNeg : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (zero_add zero))
      have logWeight : Equiv (actual.logWeight one i) (family.logReference i) :=
        equiv_trans (add_congr (equiv_trans (one_mul _) (equiv_trans (neg_congr scoreZero) zeroNeg)) (equiv_refl _)) (zero_add _)
      exact equiv_trans (exp_congr logWeight) (exp_positiveLn _ _ _)
    have partition : Equiv (actual.partition one) (ofSignedRatio total.toSignedRatio) := by
      refine equiv_trans (listSum_map_congr (List.finRange variables) _ _ (fun i _ => simplifyWeight i)) ?_
      have same := sum_embedded_qprob ((List.finRange variables).map fun i => (reference i).toQProb)
      rw [List.map_map] at same
      exact same
    have logarithm : Equiv (mul (family.logPartition (parameterValues parameters)) RationalLogSecant.limit)
        (rationalLog2 total) := by
      let lower := actual.partitionLower one
      let positive := actual.partition_positive one
      exact equiv_trans (equiv_symm (positiveLog2_from_positiveLn _ lower positive))
        (equiv_trans (positiveLog2_congr partition lower total positive (le_refl _))
          (positiveLog2_ofPositiveRatio total total (le_refl _)))
    have penalty := embedded_rationalDot problem.rows.length (fun r => (problem.rows.get r).bound) parameters
    exact equiv_symm (equiv_trans (add_mul _ _ _) (add_congr logarithm (mul_congr penalty (equiv_refl _))))
  next => exact equiv_refl _

private def threeRatio : SignedRatio := ⟨3, 1, by decide⟩

private def penaltyUpper (amount : SignedRatio) : SignedRatio :=
  if SignedRatio.Nonnegative amount then SignedRatio.mul amount threeRatio else amount

private theorem penalty_upper_bound (amount : SignedRatio) :
    LE (mul (ofSignedRatio amount) RationalLogSecant.limit) (ofSignedRatio (penaltyUpper amount)) := by
  by_cases positive : SignedRatio.Nonnegative amount
  · have admitted : LE zero (ofSignedRatio amount) :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr positive)
    rw [penaltyUpper, if_pos positive]
    exact (le_congr (equiv_refl _) (ofSignedRatio_mul amount threeRatio)).mp
      (mul_le_mul_nonnegative admitted RationalLogSecant.limit_le_three)
  · have small : LE (ofSignedRatio amount) zero := by
      apply (ofSignedRatio_le_iff amount SignedRatio.zero).mpr
      apply (SignedRatio.le_iff_cross amount SignedRatio.zero).mpr
      change amount.num * 1 ≤ 0 * (amount.den : Int)
      simpa only [Int.mul_one, Int.zero_mul] using Int.le_of_lt (Int.lt_of_not_ge positive)
    let value := ofSignedRatio amount
    have negativeZero : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (zero_add zero))
    have admitted : LE zero (neg value) :=
      (le_congr negativeZero (equiv_refl _)).mp ((neg_le_neg_iff value zero).mpr small)
    have lower := mul_le_mul_nonnegative admitted RationalLogSecant.one_le_limit
    have reversed := (neg_le_neg_iff (mul (neg value) one) (mul (neg value) RationalLogSecant.limit)).mpr lower
    have first : Equiv (neg (mul (neg value) RationalLogSecant.limit)) (mul value RationalLogSecant.limit) :=
      equiv_trans (neg_congr (neg_mul ..)) (neg_neg _)
    have second : Equiv (neg (mul (neg value) one)) value := equiv_trans (neg_congr (mul_one _)) (neg_neg _)
    rw [penaltyUpper, if_neg positive]
    exact (le_congr first second).mp reversed

private def cellExponent (problem : RationalEntropyProblem variables)
    (parameters : Fin problem.rows.length → SignedRatio) (i : Fin variables) : SignedRatio :=
  (rationalDot problem.rows.length (fun j => (problem.rows.get j).coefficients i) parameters).neg

private theorem tiltedWeight_rational (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (parameters : Fin problem.rows.length → SignedRatio)
    (i : Fin variables) :
    Equiv (((problem.externalFamily reference).asTilt (parameterValues parameters)).weight one i)
      (mul (RationalExponential.exp (problem.cellExponent parameters i)) (ofSignedRatio (reference i).toSignedRatio)) := by
  let family := problem.externalFamily reference
  have score := embedded_rationalDot problem.rows.length (fun j => (problem.rows.get j).coefficients i) parameters
  have exponent : Equiv (mul one (neg (family.score (parameterValues parameters) i)))
      (ofSignedRatio (problem.cellExponent parameters i)) :=
    equiv_trans (one_mul _) (equiv_trans (neg_congr score) (equiv_symm (ofSignedRatio_neg _)))
  exact equiv_trans (exp_congr (add_congr exponent (equiv_refl _)))
    (equiv_trans (exp_add _ _) (mul_congr (exp_ofSignedRatio _) (exp_positiveLn _ _ _)))

private theorem rational_sum_bound (cells : List A) (value : A → ConstructiveReal)
    (upper : A → SignedRatio) (bound : ∀ i, LE (value i) (ofSignedRatio (upper i))) :
    LE (listSum (cells.map value)) (ofSignedRatio (SignedRatio.listSum (cells.map upper))) := by
  induction cells with
  | nil => exact le_refl _
  | cons i rest ih =>
      exact (le_congr (equiv_refl _) (ofSignedRatio_add _ _)).mp (add_le_add (bound i) ih)

/-- Round the upper partition bound upwards before applying the logarithm.
This prevents the factorial denominators of the exponential series from
becoming the bases of large integer powers in rational log bisection. -/
private def roundPartitionUp (value : SignedRatio) (precision : PositiveRatio) : PositiveRatio :=
  ⟨value.num.toNat * precision.den / value.den + 1, precision.den, Nat.zero_lt_succ _, precision.den_pos⟩

private theorem roundPartitionUp_le (value : SignedRatio) (precision : PositiveRatio) :
    SignedRatio.LE value (roundPartitionUp value precision).toSignedRatio := by
  apply (SignedRatio.le_iff_cross _ _).mpr
  change value.num * (precision.den : Int) ≤
    ((value.num.toNat * precision.den / value.den + 1 : Nat) : Int) * (value.den : Int)
  have rounded : value.num.toNat * precision.den <
      (value.num.toNat * precision.den / value.den + 1) * value.den :=
    (Nat.div_lt_iff_lt_mul value.den_pos).mp (Nat.lt_succ_self _)
  have castRound : (value.num.toNat : Int) * (precision.den : Int) ≤
      ((value.num.toNat * precision.den / value.den + 1 : Nat) : Int) * (value.den : Int) := by
    simpa only [Int.natCast_mul] using (Int.ofNat_le.mpr (Nat.le_of_lt rounded))
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.self_le_toNat _) (Int.natCast_nonneg _)) castRound

/-- Try a direct rational upper bound for a nonconstant partition. The
identity exp(log r - s) = r exp(-s) moves the logarithm of the reference
weight out of the exponential. Each rational exponential has its own
certified enclosure. Only the rounded sum enters the final logarithm. -/
private def directDualUpper (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (parameters : Fin problem.rows.length → SignedRatio)
    (precision : PositiveRatio) :
    { bound : SignedRatio // LE (problem.externalDualBits reference parameters) (ofSignedRatio bound) } := by
  let family := problem.externalFamily reference
  let tilt := family.asTilt (parameterValues parameters)
  let exponent := fun i => RationalExponential.exp (problem.cellExponent parameters i)
  let upper := fun i => SignedRatio.mul ((exponent i).enclose precision).upper (reference i).toSignedRatio
  let total := SignedRatio.listSum ((List.finRange variables).map upper)
  let rounded := roundPartitionUp total precision
  let penalty := rationalDot problem.rows.length (fun r => (problem.rows.get r).bound) parameters
  let bracket := (rationalLog2 rounded).enclose precision
  have perCell (i : Fin variables) : LE (tilt.weight one i) (ofSignedRatio (upper i)) := by
    have nonnegative : LE zero (ofSignedRatio (reference i).toSignedRatio) :=
      (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr (QProb.toSignedRatio_nonnegative _))
    exact (le_congr (equiv_symm (problem.tiltedWeight_rational reference parameters i))
      (ofSignedRatio_mul _ _)).mp (mul_le_mul_nonnegative_right nonnegative ((exponent i).upper_bound precision))
  have rawDirect : LE (tilt.partition one) (ofSignedRatio rounded.toSignedRatio) :=
    le_trans (rational_sum_bound (List.finRange variables) (tilt.weight one) upper perCell)
      ((ofSignedRatio_le_iff _ _).mpr (roundPartitionUp_le total precision))
  have logDirect := positiveLog2_mono (tilt.partition one) (ofSignedRatio rounded.toSignedRatio)
    (tilt.partitionLower one) rounded (tilt.partition_positive one) (le_refl _) rawDirect
  have logValue : LE (mul (family.logPartition (parameterValues parameters)) RationalLogSecant.limit)
      (ofSignedRatio bracket.upper) :=
    le_trans ((le_congr (positiveLog2_from_positiveLn _ _ _)
      (positiveLog2_ofPositiveRatio rounded rounded (le_refl _))).mp logDirect)
      ((rationalLog2 rounded).upper_bound precision)
  have penaltyValue := (le_congr (mul_congr (equiv_symm
    (embedded_rationalDot problem.rows.length (fun r => (problem.rows.get r).bound) parameters)) (equiv_refl _))
    (equiv_refl _)).mp (penalty_upper_bound penalty)
  exact ⟨SignedRatio.add bracket.upper (penaltyUpper penalty),
    (le_congr (equiv_symm (add_mul _ _ _)) (ofSignedRatio_add _ _)).mp (add_le_add logValue penaltyValue)⟩

/-- Bound the dual from an enclosure of its partition value. For
constant zero scores the partition is rational. The conversion factor in
the remaining rational multiplier penalty lies in the proved interval
[1, 3]. This branch therefore avoids an exponential or a secant-limit
evaluation when its rational upper bound already meets the requested
target, or when the penalty interval already lies beyond the target. -/
private def certifiedDualUpper (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (parameters : Fin problem.rows.length → SignedRatio)
    (precision : PositiveRatio) (preferred : SignedRatio) :
    { bound : SignedRatio // LE (problem.externalDualBits reference parameters) (ofSignedRatio bound) } := by
  let fine := fun _ : Unit =>
    let exactValue := problem.evaluateExternalDual reference parameters
    (⟨(exactValue.enclose precision).upper,
      (le_congr (problem.evaluateExternalDual_eq reference parameters) (equiv_refl _)).mp (exactValue.upper_bound precision)⟩ :
      { bound : SignedRatio // LE (problem.externalDualBits reference parameters) (ofSignedRatio bound) })
  if vanishes : zeroScores problem parameters then
    let logarithm := rationalLog2 (problem.referenceSum reference)
    let bracket := logarithm.enclose precision
    let amount := rationalDot problem.rows.length (fun r => (problem.rows.get r).bound) parameters
    let upper := SignedRatio.add bracket.upper (penaltyUpper amount)
    let lower := SignedRatio.sub bracket.lower (penaltyUpper amount.neg)
    if SignedRatio.LE upper preferred ∨ SignedRatio.LE preferred lower then
      refine ⟨upper, ?_⟩
      have same := problem.evaluateExternalDual_eq reference parameters
      unfold evaluateExternalDual at same
      rw [if_pos vanishes] at same
      have combined := add_le_add (logarithm.upper_bound precision) (penalty_upper_bound amount)
      exact (le_congr same (ofSignedRatio_add bracket.upper (penaltyUpper amount))).mp combined
    else exact fine ()
  else
    let direct := problem.directDualUpper reference parameters precision.half.half
    if SignedRatio.LE direct.val preferred then exact direct else exact fine ()

/-- Exact feasibility and a rational bracket on the supremum. The lower
endpoint is attained up to enclosure error by the given candidate. The
upper endpoint bounds every compatible distribution. -/
structure ExternalCertificate (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (candidate : Fin variables → SignedRatio) where
  feasible : problem.CandidateFeasible candidate
  lower : SignedRatio
  upper : SignedRatio
  lowerBound : LE (ofSignedRatio lower) (weightedEntropyBits reference (problem.candidateLaw candidate feasible))
  upperBound : ∀ law : problem.RealLaw, LE (weightedEntropyBits reference law) (ofSignedRatio upper)

/-- The certified rational width, including the errors of both
enclosures. A caller can read it even when the target tolerance failed. -/
def ExternalCertificate.gap {problem : RationalEntropyProblem variables}
    {reference : Fin variables → PositiveRatio} {candidate : Fin variables → SignedRatio}
    (certificate : problem.ExternalCertificate reference candidate) : SignedRatio :=
  SignedRatio.sub certificate.upper certificate.lower

theorem ExternalCertificate.gap_nonnegative {problem : RationalEntropyProblem variables}
    {reference : Fin variables → PositiveRatio} {candidate : Fin variables → SignedRatio}
    (certificate : problem.ExternalCertificate reference candidate) : SignedRatio.Nonnegative certificate.gap :=
  (ofSignedRatio_le_iff certificate.lower certificate.upper).mp
    (le_trans certificate.lowerBound (certificate.upperBound (problem.candidateLaw candidate certificate.feasible)))

inductive ExternalFitResult (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (candidate : Fin variables → SignedRatio)
    (parameters : Fin problem.rows.length → SignedRatio) (tolerance : PositiveRatio) where
  | invalidCandidate : ¬ problem.CandidateFeasible candidate →
      ExternalFitResult problem reference candidate parameters tolerance
  | invalidMultipliers : ¬ problem.MultipliersValid parameters →
      ExternalFitResult problem reference candidate parameters tolerance
  | certified (certificate : problem.ExternalCertificate reference candidate) :
      SignedRatio.LE certificate.upper (SignedRatio.add certificate.lower tolerance.toSignedRatio) →
      ExternalFitResult problem reference candidate parameters tolerance
  | gapTooWide (certificate : problem.ExternalCertificate reference candidate) :
      ¬ SignedRatio.LE certificate.upper (SignedRatio.add certificate.lower tolerance.toSignedRatio) →
      ExternalFitResult problem reference candidate parameters tolerance

/-- Validate the proposal, then enclose the primal and dual values. The
reported gap includes the errors of those enclosures. A wider valid
interval remains available to the caller for refinement. -/
def checkExternalFit (problem : RationalEntropyProblem variables)
    (reference : Fin variables → PositiveRatio) (candidate : Fin variables → SignedRatio)
    (parameters : Fin problem.rows.length → SignedRatio) (tolerance : PositiveRatio) :
    ExternalFitResult problem reference candidate parameters tolerance :=
  if valid : problem.CandidateFeasible candidate then
    if signs : problem.MultipliersValid parameters then
      let precision := tolerance.half.half
      let candidateValue := externalPrimalBits reference candidate
      let lower := candidateValue.enclose precision
      let preferred := SignedRatio.add lower.lower tolerance.toSignedRatio
      let upper := problem.certifiedDualUpper reference parameters precision preferred
      let certificate : problem.ExternalCertificate reference candidate := {
        feasible := valid
        lower := lower.lower
        upper := upper.val
        lowerBound := (le_congr (equiv_refl _) (externalPrimalBits_eq reference candidate valid)).mp
          (candidateValue.lower_bound precision)
        upperBound := fun law => le_trans
          (problem.externalDualBits_bound reference parameters (fun r => signs r (List.mem_finRange r)) law)
          upper.property
      }
      if gap : SignedRatio.LE certificate.upper (SignedRatio.add certificate.lower tolerance.toSignedRatio) then
        .certified certificate gap
      else .gapTooWide certificate gap
    else .invalidMultipliers signs
  else .invalidCandidate valid

end Thesis.Probability.Distros.RationalEntropyProblem
