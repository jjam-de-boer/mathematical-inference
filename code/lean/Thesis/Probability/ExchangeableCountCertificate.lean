import Thesis.Probability.ExchangeableCountBinomial
import Thesis.Probability.ConstructiveRealMomentApproximation
import Thesis.Probability.Distros.EntropyContinuity
import Thesis.Probability.ExactLogRationalArithmetic

/-!
# Count certificates on the original binary domain

A count is a label, while its binomial multiplicity counts distinct strings.
The count constraints refer to the number of active bits and the number of
unordered active pairs. Both observables are constant on each count fiber.
This module constructs the full witness as a proof-side distribution and
relates its singleton probabilities to the executable query. The checker
and the point query still use only count cells.
-/

namespace Thesis.Probability.Distros.ExchangeableCountEntropy

open RationalLinear

local instance (n : Nat) : DecidableEq (Fin n → Bool) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The original constraints are expectations on full binary strings.
An omitted pair moment makes no claim about that expectation. -/
def StringFeasible (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (law : Distro (Fin n → Bool)) : Prop :=
  SignedRatio.Equiv (law.rationalExpectation (fun string => ones (count n string))) mean ∧
  ∀ target, pairs = some target →
    SignedRatio.Equiv (law.rationalExpectation (fun string => activePairs (count n string))) target

/-- A string with k active bits has choose(k,2) unordered active pairs.
The executable uses the factorial quotient for this same integer. -/
theorem activePairs_num (n : Nat) (string : Fin n → Bool) :
    (activePairs (count n string)).num = (Combinatorics.binom (trueCount n string) 2 : Int) := by
  simp only [activePairs, count, countBinom_eq]

private theorem probabilityList_pmf_on_grid [DecidableEq A] (grid : EntropyGrid A) (default : A)
    (mass : A → QProb) (nonempty : 0 < grid.cells.length)
    (normalized : QProb.Equiv (QProb.listSum (grid.cells.map mass)) QProb.one)
    (cell : A) (member : cell ∈ grid.cells) :
    QProb.Equiv ((probabilityList grid.cells default mass nonempty normalized).pmf cell) (mass cell) := by
  let law := probabilityList grid.cells default mass nonempty normalized
  let event := FiniteProbRecord.singletonEvent cell
  let indicator : A → SignedRatio := fun x => if event x then SignedRatio.one else SignedRatio.zero
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (SignedRatio.equiv_symm (law.rationalExpectation_indicator event)) ?_
  refine SignedRatio.equiv_trans (probabilityList_expectation grid.cells default mass nonempty normalized indicator) ?_
  refine SignedRatio.equiv_trans (SignedRatio.listSum_map_congr grid.cells _
    (fun x => if x = cell then (mass cell).toSignedRatio else SignedRatio.zero) ?_)
    (SignedRatio.listSum_list_select grid.cells cell (fun x => (mass x).toSignedRatio) grid.distinct member)
  intro x
  by_cases same : x = cell
  · subst x
    simp only [indicator, event, FiniteProbRecord.singletonEvent, decide_true, if_true]
    exact SignedRatio.mul_one _
  · simp only [indicator, event, FiniteProbRecord.singletonEvent, same, decide_false, Bool.false_eq_true, if_false]
    exact SignedRatio.mul_zero _

/-- Uniformly spend each count's probability over its distinct strings.
The full list is used only when constructing this semantic witness. -/
def lift (n : Nat) (law : Distro (Fin (n + 1))) : Distro (Fin n → Bool) :=
  probabilityList (binaryGrid n).cells (fun _ => false) (stringMass n law)
    (List.length_pos_of_mem (binaryGrid_complete n (fun _ => false))) (stringMass_normalized n law)

theorem lift_pmf (n : Nat) (law : Distro (Fin (n + 1))) (string : Fin n → Bool) :
    QProb.Equiv ((lift n law).pmf string) (stringMass n law string) :=
  probabilityList_pmf_on_grid (binaryGrid n) _ _ _ _ string (binaryGrid_complete n string)

/-- Compressing the lift recovers the count law on every event. This uses
the sum of singleton masses in a fiber and includes fibers of mass zero. -/
theorem compress_lift (n : Nat) (law : Distro (Fin (n + 1))) :
    ((lift n law).map (count n)).SameLaw law := by
  apply Distro.sameLaw_of_pmf
  intro k
  exact QProb.equiv_trans (Distro.map_pmf_fiber (lift n law) (count n) (binaryGrid n) (binaryGrid_complete n) k)
    (QProb.equiv_trans (QProb.listSum_map_congr _ _ _ (lift_pmf n law)) (stringMass_fiber n law k))

/-- Entropy decomposes as the count entropy plus the mean log multiplicity.
Using singleton equality here makes the theorem independent of how the
full witness clears denominators. -/
theorem lift_entropy (n : Nat) (law : Distro (Fin (n + 1))) :
    ExactLog.Equiv ((lift n law).entropy (binaryGrid n) (fun atom _ _ => binaryGrid_complete n atom.1))
      (countEntropy n law) := by
  refine ExactLog.equiv_trans ?_ (stringMass_entropy n law)
  simp only [Distro.entropy, entropySum, List.map_map, Function.comp_def]
  exact ExactLog.listSum_map_congr _ _ _ (fun string _ => entropyTerm_congr (lift_pmf n law string))

private def defaultCount (n : Nat) : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩

private theorem count_getD (n : Nat) (i : Fin ((List.finRange (n + 1)).length)) :
    (List.finRange (n + 1)).getD i.val (defaultCount n) = Fin.cast List.length_finRange i := by
  rw [← List.getElem_eq_getD (h := i.isLt), List.getElem_finRange]

private theorem simplex_cast {a b : Nat} (same : a = b) (candidate : Fin b → SignedRatio)
    (simplex : Simplex candidate) : Simplex (fun i => candidate (Fin.cast same i)) := by
  cases same
  exact simplex

/-- Realize the exact feasible count vector as a rational law on count
labels. Its denominator representation can differ from the input vector. -/
def countLaw (n : Nat) (candidate : Fin (n + 1) → SignedRatio) (simplex : Simplex candidate) :
    Distro (Fin (n + 1)) :=
  simplexGrid (List.finRange (n + 1)) (defaultCount n)
    (fun i => candidate (Fin.cast List.length_finRange i)) (simplex_cast List.length_finRange candidate simplex)
    (List.length_finRange.symm ▸ Nat.succ_pos n)

theorem countLaw_pmf (n : Nat) (candidate : Fin (n + 1) → SignedRatio) (simplex : Simplex candidate)
    (k : Fin (n + 1)) :
    SignedRatio.Equiv ((countLaw n candidate simplex).pmf k).toSignedRatio (candidate k) := by
  let i := Fin.cast (List.length_finRange (n := n + 1)).symm k
  have mass := simplexGrid_pmf (List.finRange (n + 1)) (defaultCount n)
    (fun index => candidate (Fin.cast List.length_finRange index)) (simplex_cast List.length_finRange candidate simplex)
    (List.length_finRange.symm ▸ Nat.succ_pos n) (finRange_nodup _) i
  rw [count_getD] at mass
  have castBack : Fin.cast List.length_finRange i = k := Fin.ext rfl
  rw [castBack] at mass
  exact mass

/-- Every checked feasible candidate gives an actual law whose masses
are those returned by the direct point query, including forced zeros. -/
theorem lift_countLaw_pmf (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (n + 1) → SignedRatio) (valid : (problem n mean pairs).CandidateFeasible candidate)
    (string : Fin n → Bool) :
    QProb.Equiv ((lift n (countLaw n candidate valid.1)).pmf string)
      (checkedStringMass n mean pairs candidate valid string) := by
  refine QProb.equiv_trans (lift_pmf n _ string) (QProb.mul_congr ?_ (QProb.equiv_refl _))
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  exact SignedRatio.equiv_trans (countLaw_pmf n candidate valid.1 (count n string))
    (SignedRatio.equiv_symm (massProbability_spec (candidate (count n string)) (valid.1.1 _)))

private theorem rationalDot_neg (size : Nat) (feature values : Fin size → SignedRatio) :
    SignedRatio.Equiv (rationalDot size (fun i => (feature i).neg) values)
      (rationalDot size feature values).neg := by
  induction size with
  | zero => exact SignedRatio.equiv_refl _
  | succ size ih =>
      exact SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.neg_mul _ _)
        (ih (fun i => feature i.castSucc) (fun i => values i.castSucc)))
        (SignedRatio.equiv_symm (SignedRatio.neg_add _ _))

private theorem rationalDot_congr_values (size : Nat) (feature first second : Fin size → SignedRatio)
    (same : ∀ i, SignedRatio.Equiv (first i) (second i)) :
    SignedRatio.Equiv (rationalDot size feature first) (rationalDot size feature second) := by
  induction size with
  | zero => exact SignedRatio.equiv_refl _
  | succ size ih =>
      exact SignedRatio.add_congr (SignedRatio.mul_congr (SignedRatio.equiv_refl _) (same (Fin.last size)))
        (ih (fun i => feature i.castSucc) (fun i => first i.castSucc) (fun i => second i.castSucc)
          (fun i => same i.castSucc))

private theorem rationalDot_as_sum (size : Nat) (feature values : Fin size → SignedRatio) :
    SignedRatio.Equiv (rationalDot size feature values)
      (SignedRatio.listSum ((List.finRange size).map (fun i => SignedRatio.mul (feature i) (values i)))) := by
  induction size with
  | zero => exact SignedRatio.equiv_refl _
  | succ size ih =>
      rw [List.finRange_succ_last, List.map_append]
      refine SignedRatio.equiv_trans (SignedRatio.add_congr (SignedRatio.equiv_refl _)
        (ih (fun i => feature i.castSucc) (fun i => values i.castSucc))) ?_
      refine SignedRatio.equiv_trans (SignedRatio.add_comm _ _) ?_
      exact SignedRatio.equiv_symm (SignedRatio.equiv_trans (SignedRatio.listSum_append _ _)
        (SignedRatio.add_congr (by simp only [List.map_map, Function.comp_def]; exact SignedRatio.equiv_refl _)
          (SignedRatio.add_zero _)))

private theorem exact_row_pair_iff (feature values : Fin size → SignedRatio) (target : SignedRatio) :
    (∀ row ∈ ([⟨feature, target⟩, ⟨fun i => (feature i).neg, target.neg⟩] :
      List (RationalConstraint size)), row.Holds values) ↔
      SignedRatio.Equiv (rationalDot size feature values) target := by
  let value := rationalDot size feature values
  have reversed : (RationalConstraint.mk (fun i => (feature i).neg) target.neg).Holds values ↔
      SignedRatio.LE target value :=
    (SignedRatio.le_congr (rationalDot_neg size feature values) (SignedRatio.equiv_refl _)).trans
      (SignedRatio.neg_le_neg_iff _ _)
  constructor
  · intro rows
    exact SignedRatio.equiv_of_le_of_le
      (rows _ (List.mem_cons_self ..)) (reversed.mp (rows _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · intro equal row listed
    have forward := (SignedRatio.le_congr equal (SignedRatio.equiv_refl _)).mpr (SignedRatio.le_refl target)
    have backward := (SignedRatio.le_congr (SignedRatio.equiv_refl _) equal).mpr (SignedRatio.le_refl target)
    rcases List.mem_cons.mp listed with rfl | listed
    · exact forward
    rcases List.mem_singleton.mp listed with rfl
    exact reversed.mpr backward

private theorem feasible_rows_iff (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (values : Fin (n + 1) → SignedRatio) :
    (problem n mean pairs).CandidateFeasible values ↔
      Simplex values ∧ SignedRatio.Equiv (rationalDot (n + 1) ones values) mean ∧
        ∀ target, pairs = some target → SignedRatio.Equiv (rationalDot (n + 1) activePairs values) target := by
  let pairRows : Option SignedRatio → List (RationalConstraint (n + 1)) := fun target =>
    match target with
    | none => []
    | some value => [⟨activePairs, value⟩, ⟨fun k => (activePairs k).neg, value.neg⟩]
  change (Simplex values ∧ ∀ row ∈ [⟨ones, mean⟩, ⟨fun k => (ones k).neg, mean.neg⟩] ++ pairRows pairs,
    row.Holds values) ↔ _
  refine and_congr Iff.rfl ?_
  constructor
  · intro rows
    refine ⟨(exact_row_pair_iff ones values mean).mp (fun row mem => rows row (List.mem_append_left _ mem)), ?_⟩
    intro target equal
    subst pairs
    exact (exact_row_pair_iff activePairs values target).mp (fun row mem => rows row (List.mem_append_right _ mem))
  · rintro ⟨meanValid, pairsValid⟩ row listed
    rcases List.mem_append.mp listed with meanRow | pairRow
    · exact (exact_row_pair_iff ones values mean).mpr meanValid row meanRow
    · cases pairs with
      | none => exact False.elim (List.not_mem_nil pairRow)
      | some target => exact (exact_row_pair_iff activePairs values target).mpr (pairsValid target rfl) row pairRow

/-- Signed rational coordinates of the aggregated count PMF. -/
def countPMF (n : Nat) (law : Distro (Fin (n + 1))) (k : Fin (n + 1)) : SignedRatio :=
  (law.pmf k).toSignedRatio

private theorem count_expectation (n : Nat) (law : Distro (Fin (n + 1)))
    (feature : Fin (n + 1) → SignedRatio) :
    SignedRatio.Equiv (law.rationalExpectation feature) (rationalDot (n + 1) feature (countPMF n law)) := by
  refine SignedRatio.equiv_trans (law.rationalExpectation_grid_pmf (countGrid n).cells
    (countGrid n).distinct (fun atom _ _ => List.mem_finRange atom.1) feature) ?_
  exact SignedRatio.equiv_trans (SignedRatio.listSum_map_congr (List.finRange (n + 1)) _ _
    (fun _ => SignedRatio.mul_comm _ _)) (SignedRatio.equiv_symm (rationalDot_as_sum _ _ _))

private theorem dot_one (size : Nat) (values : Fin size → SignedRatio) :
    SignedRatio.Equiv (dot size (fun _ => 1) values) (rationalDot size (fun _ => SignedRatio.one) values) := by
  induction size with
  | zero => exact SignedRatio.equiv_refl _
  | succ size ih =>
      exact SignedRatio.add_congr (SignedRatio.equiv_trans (SignedRatio.one_scaleInt _) (SignedRatio.equiv_symm
        (SignedRatio.one_mul _))) (ih (fun i => values i.castSucc))

private theorem countPMF_simplex (n : Nat) (law : Distro (Fin (n + 1))) : Simplex (countPMF n law) :=
  ⟨fun _ => QProb.toSignedRatio_nonnegative _,
    SignedRatio.equiv_trans (dot_one _ _) (SignedRatio.equiv_trans (SignedRatio.equiv_symm (count_expectation n law _))
      (law.rationalExpectation_constant SignedRatio.one))⟩

/-- Compressing an original feasible law keeps both moments. No symmetry
of its singleton probabilities is required. -/
theorem compress_feasible (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio) (law : Distro (Fin n → Bool))
    (valid : StringFeasible n mean pairs law) :
    (problem n mean pairs).CandidateFeasible (countPMF n (law.map (count n))) := by
  apply (feasible_rows_iff n mean pairs _).mpr
  refine ⟨countPMF_simplex n _, ?_, ?_⟩
  · exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (count_expectation n _ ones))
      (by rw [Distro.rationalExpectation_map]; exact valid.1)
  · intro target specified
    exact SignedRatio.equiv_trans (SignedRatio.equiv_symm (count_expectation n _ activePairs))
      (by rw [Distro.rationalExpectation_map]; exact valid.2 target specified)

/-- Point queries lift to a law satisfying the original, exact rational
expectations. Only the count coefficients enter the feasibility test. -/
theorem lift_countLaw_feasible (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (n + 1) → SignedRatio) (valid : (problem n mean pairs).CandidateFeasible candidate) :
    StringFeasible n mean pairs (lift n (countLaw n candidate valid.1)) := by
  let law := countLaw n candidate valid.1
  have expectation (feature : Fin (n + 1) → SignedRatio) :
      SignedRatio.Equiv ((lift n law).rationalExpectation (fun string => feature (count n string)))
        (rationalDot (n + 1) feature candidate) := by
    rw [← Distro.rationalExpectation_map (lift n law) (count n) feature]
    exact SignedRatio.equiv_trans ((compress_lift n law).rationalExpectation feature)
      (SignedRatio.equiv_trans (count_expectation n law feature)
        (rationalDot_congr_values (n + 1) feature _ _ (countLaw_pmf n candidate valid.1)))
  have rows := (feasible_rows_iff n mean pairs candidate).mp valid
  exact ⟨SignedRatio.equiv_trans (expectation ones) rows.2.1, fun target specified =>
    SignedRatio.equiv_trans (expectation activePairs) (rows.2.2 target specified)⟩

/-- At fixed fiber mass, the uniform conditional law gives the largest
entropy contribution. Normalize only in positive-mass fibers. In a null
fiber every term vanishes, even though its multiplicity is positive. -/
private theorem fiber_entropy_le [DecidableEq A] (fiber : EntropyGrid A) (default : A)
    (nonempty : 0 < fiber.cells.length) (mass : A → QProb) :
    let total := QProb.listSum (fiber.cells.map mass)
    ExactLog.LE (entropySum (fiber.cells.map mass))
      (ExactLog.add (entropyTerm total)
        (ExactLog.scaleRatio total (ExactLog.log (PositiveRatio.ofNat fiber.cells.length nonempty)))) := by
  let masses := fiber.cells.map mass
  let total := QProb.listSum masses
  change ExactLog.LE (entropySum masses)
    (ExactLog.add (entropyTerm total) (ExactLog.scaleRatio total _))
  by_cases positive : 0 < total.num
  · let relative := fun x => QProb.div (mass x) total positive
    have normalized : QProb.Equiv (QProb.listSum (fiber.cells.map relative)) QProb.one := by
      have quotient := QProb.div_listSum_same_denominator masses total positive
      rw [List.map_map] at quotient
      exact QProb.equiv_trans (QProb.equiv_symm quotient) (QProb.div_self total positive)
    let law := probabilityList fiber.cells default relative nonempty normalized
    let supported := probabilityList_supported fiber.cells default relative nonempty normalized
    have inner : ExactLog.Equiv (entropySum (fiber.cells.map relative)) (law.entropy fiber supported) := by
      simp only [Distro.entropy, entropySum, List.map_map, Function.comp_def]
      apply ExactLog.listSum_map_congr
      intro value member
      exact entropyTerm_congr (QProb.equiv_symm
        (probabilityList_pmf_on_grid fiber default relative nonempty normalized value member))
    have uniformBound := (ExactLog.le_congr (ExactLog.equiv_symm inner) (ExactLog.equiv_refl _)).mp
      (law.entropy_le_log_card fiber supported nonempty)
    have scaled := entropySum_scale_normalized total (fiber.cells.map relative) normalized
    rw [List.map_map] at scaled
    have recovered := entropySum_map_congr fiber.cells mass
      (fun x => QProb.mul total (relative x)) (fun x _ => QProb.equiv_symm (QProb.mul_div_cancel (mass x) total positive))
    exact (ExactLog.le_congr (ExactLog.equiv_symm (ExactLog.equiv_trans recovered scaled)) (ExactLog.equiv_refl _)).mp
      (ExactLog.add_le_add (ExactLog.le_refl _) (ExactLog.scaleRatio_mono total uniformBound))
  · have vanished : total.num = 0 := Nat.eq_zero_of_not_pos positive
    have left : ExactLog.Equiv (entropySum masses) ExactLog.zero := by
      unfold entropySum
      rw [← ExactLog.listSum_map_zero masses]
      apply ExactLog.listSum_map_congr
      intro p listed
      rw [entropyTerm_zero_num _ (QProb.listSum_num_eq_zero vanished p listed)]
      exact ExactLog.equiv_refl _
    have right : ExactLog.Equiv (ExactLog.scaleRatio total
        (ExactLog.log (PositiveRatio.ofNat fiber.cells.length nonempty))) ExactLog.zero := by
      let score := ExactLog.log (PositiveRatio.ofNat fiber.cells.length nonempty)
      change PositiveRatio.Equiv ((score.argument.pow total.num).pow 1)
        (PositiveRatio.one.pow (score.degree * total.den))
      rw [vanished, PositiveRatio.pow_zero, PositiveRatio.one_pow, PositiveRatio.one_pow]
      exact PositiveRatio.equiv_refl _
    rw [entropyTerm_zero_num _ vanished, ExactLog.zero_add]
    exact (ExactLog.le_congr left right).mpr (ExactLog.le_refl _)

/-- Within each count fiber, replacing the conditional law by uniform
keeps the count mass and increases its entropy contribution. Summing
the fiber bounds gives the compressed objective for every full law,
including laws that do not start out exchangeable. -/
theorem entropy_le_compress (n : Nat) (law : Distro (Fin n → Bool)) :
    ExactLog.LE (law.entropy (binaryGrid n) (fun atom _ _ => binaryGrid_complete n atom.1))
      (countEntropy n (law.map (count n))) := by
  let grid := binaryGrid n
  let reduced := law.map (count n)
  let score := fun k => ExactLog.scaleRatio (reduced.pmf k) (multiplicityScore n k)
  have grouped := law.entropy_fiber_regroup (count n) grid (countGrid n)
    (fun atom _ _ => binaryGrid_complete n atom.1) (fun k => List.mem_finRange k)
  have termBound (k : Fin (n + 1)) :
      ExactLog.LE (entropySum ((grid.fiber (count n) k).map law.pmf))
        (ExactLog.add (entropyTerm (reduced.pmf k)) (score k)) := by
    let fiber : EntropyGrid (Fin n → Bool) := ⟨grid.fiber (count n) k, grid.fiber_nodup (count n) k⟩
    have size : fiber.cells.length = (multiplicity n k).num := (multiplicity_is_fiber_size n k).symm
    have nonempty : 0 < fiber.cells.length := size.symm ▸ (multiplicity n k).num_pos
    have sameWeight := QProb.equiv_symm (law.map_pmf_fiber (count n) grid (binaryGrid_complete n) k)
    have sameMultiplicity : ExactLog.Equiv (ExactLog.log (PositiveRatio.ofNat fiber.cells.length nonempty))
        (multiplicityScore n k) := by
      apply (ExactLog.log_equiv_log_iff ..).mpr
      change fiber.cells.length * (multiplicity n k).den = (multiplicity n k).num * 1
      rw [size]
      rfl
    exact (ExactLog.le_congr (ExactLog.equiv_refl _)
      (ExactLog.add_congr (entropyTerm_congr sameWeight) (ExactLog.scaleRatio_congr sameWeight sameMultiplicity))).mp
      (fiber_entropy_le fiber (fun _ => false) nonempty law.pmf)
  have separate := ExactLog.listSum_map_add (countGrid n).cells (fun k => entropyTerm (reduced.pmf k)) score
  exact (ExactLog.le_congr (ExactLog.equiv_symm grouped) separate).mp
    (ExactLog.listSum_map_le (countGrid n).cells _ _ (fun k _ => termBound k))

open ConstructiveReal in
/-- The weighted analytic certificate and the exact-log objective use
the same base-two units. Coordinate equality suffices, including at a
zero cell where the continuous extension assigns zero entropy. -/
theorem weightedEntropyBits_eq_countEntropy (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (law : Distro (Fin (n + 1))) (analytic : (problem n mean pairs).RealLaw)
    (same : ∀ i, Equiv (analytic.mass i).value (ofSignedRatio (law.pmf i).toSignedRatio)) :
    Equiv (RationalEntropyProblem.weightedEntropyBits (multiplicity n) analytic) (countEntropy n law).interpret := by
  let cells := List.finRange (n + 1)
  let ordinary := fun i => entropyTerm (law.pmf i)
  let bonus := fun i => ExactLog.scaleRatio (law.pmf i) (multiplicityScore n i)
  have first : Equiv analytic.entropy (ExactLog.listSum (cells.map ordinary)).interpret := by
    refine equiv_trans ?_ (equiv_symm (ExactLog.interpret_listSum (cells.map ordinary)))
    simp only [RationalEntropyProblem.RealLaw.entropy, realEntropySum, List.map_map]
    apply listSum_map_congr
    intro i _
    let rational := law.realUnitMass i
    exact equiv_trans (realEntropyTerm_congr (same i) (analytic.mass i).nonnegative rational.nonnegative
      (analytic.mass i).bounded rational.bounded)
      (realEntropyTerm_ofQProb (law.pmf i) rational.nonnegative rational.bounded)
  have second : Equiv (FiniteLinear.pair (n + 1) (fun i => (ExactLog.log (multiplicity n i)).interpret)
      (fun i => (analytic.mass i).value)) (ExactLog.listSum (cells.map bonus)).interpret := by
    refine equiv_trans ?_ (equiv_symm (ExactLog.interpret_listSum (cells.map bonus)))
    unfold FiniteLinear.pair
    simp only [List.map_map]
    apply listSum_map_congr
    intro i _
    exact equiv_trans (mul_congr (equiv_refl _) (same i))
      (equiv_trans (mul_comm _ _) (equiv_trans (equiv_symm (scaleRatio_mul (law.pmf i) (multiplicityScore n i).interpret))
        (equiv_symm (ExactLog.interpret_scaleRatio (law.pmf i) (multiplicityScore n i)))))
  exact equiv_trans (RationalEntropyProblem.weightedEntropyBits_formula ..)
    (equiv_trans (add_congr first second) (equiv_symm (ExactLog.interpret_add _ _)))

/-- Full Shannon entropy uses every distinct string, while a record may
contain duplicates and explicit null atoms. -/
def stringEntropy (n : Nat) (law : Distro (Fin n → Bool)) : ExactLog :=
  law.entropy (binaryGrid n) (fun atom _ _ => binaryGrid_complete n atom.1)

/-- The original-domain guarantee shared by the certified and wide-gap
branches. The lower bound is realized by the queried feasible candidate.
The upper bound applies to every feasible law, with no symmetry premise. -/
structure StringCertificate (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (n + 1) → SignedRatio)
    (certificate : (problem n mean pairs).ExternalCertificate (multiplicity n) candidate) : Prop where
  feasible : StringFeasible n mean pairs (lift n (countLaw n candidate certificate.feasible.1))
  query : ∀ string, QProb.Equiv ((lift n (countLaw n candidate certificate.feasible.1)).pmf string)
    (checkedStringMass n mean pairs candidate certificate.feasible string)
  lower : ExactLog.LE (ExactLog.ofSignedRatio certificate.lower)
    (stringEntropy n (lift n (countLaw n candidate certificate.feasible.1)))
  upper : ∀ law, StringFeasible n mean pairs law →
    ExactLog.LE (stringEntropy n law) (ExactLog.ofSignedRatio certificate.upper)

open ConstructiveReal in
theorem certificate_onStrings (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (n + 1) → SignedRatio)
    (certificate : (problem n mean pairs).ExternalCertificate (multiplicity n) candidate) :
    StringCertificate n mean pairs candidate certificate := by
  let reduced := countLaw n candidate certificate.feasible.1
  let witness := lift n reduced
  let ideal := (problem n mean pairs).candidateLaw candidate certificate.feasible
  have candidateExact : Equiv (RationalEntropyProblem.weightedEntropyBits (multiplicity n) ideal)
      (stringEntropy n witness).interpret :=
    equiv_trans (weightedEntropyBits_eq_countEntropy n mean pairs reduced ideal (fun i =>
      (ofSignedRatio_equiv_iff _ _).mpr (SignedRatio.equiv_symm (countLaw_pmf n candidate certificate.feasible.1 i))))
      (equiv_symm (ExactLog.interpret_congr (lift_entropy n reduced)))
  refine ⟨lift_countLaw_feasible n mean pairs candidate certificate.feasible,
    lift_countLaw_pmf n mean pairs candidate certificate.feasible, ?_, ?_⟩
  · apply (ExactLog.interpret_le_iff _ _).mp
    exact (le_congr (equiv_symm (ExactLog.interpret_ofSignedRatio certificate.lower)) candidateExact).mp
      certificate.lowerBound
  · intro law valid
    apply ExactLog.le_trans (entropy_le_compress n law)
    let compressed := law.map (count n)
    let analytic := (problem n mean pairs).candidateLaw (countPMF n compressed) (compress_feasible n mean pairs law valid)
    have compressedExact := weightedEntropyBits_eq_countEntropy n mean pairs compressed analytic (fun _ => equiv_refl _)
    apply (ExactLog.interpret_le_iff _ _).mp
    exact (le_congr compressedExact (equiv_symm (ExactLog.interpret_ofSignedRatio certificate.upper))).mp
      (certificate.upperBound analytic)

/-- Successful tolerance check controls the gap to every feasible full
law, in exact entropy bits. In particular it applies when the optimum
exists only as a supremum of rational laws. -/
theorem StringCertificate.objective_gap {n : Nat} {mean : SignedRatio} {pairs : Option SignedRatio}
    {candidate : Fin (n + 1) → SignedRatio}
    {certificate : (problem n mean pairs).ExternalCertificate (multiplicity n) candidate}
    (sound : StringCertificate n mean pairs candidate certificate) (tolerance : PositiveRatio)
    (gap : SignedRatio.LE certificate.upper (SignedRatio.add certificate.lower tolerance.toSignedRatio))
    (law : Distro (Fin n → Bool)) (feasible : StringFeasible n mean pairs law) :
    ExactLog.LE (stringEntropy n law)
      (ExactLog.add (stringEntropy n (lift n (countLaw n candidate certificate.feasible.1)))
        (ExactLog.ofSignedRatio tolerance.toSignedRatio)) := by
  apply ExactLog.le_trans (sound.upper law feasible)
  have gapOrder := (ExactLog.ofSignedRatio_le_iff certificate.upper
    (SignedRatio.add certificate.lower tolerance.toSignedRatio)).mpr ((SignedRatio.le_iff_cross _ _).mp gap)
  apply ExactLog.le_trans gapOrder
  exact (ExactLog.le_congr (ExactLog.ofSignedRatio_add _ _) (ExactLog.equiv_refl _)).mp
    ((ExactLog.add_le_add_right_iff _ _ _).mpr sound.lower)

/-- Semantics of the actual count checker. The invalid branches retain
their specific rational refutations. Both valid branches retain the
full-law bracket, and only the certified branch asserts the requested gap. -/
theorem checkFit_sound (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (n + 1) → SignedRatio) (parameters : Fin (problem n mean pairs).rows.length → SignedRatio)
    (tolerance : PositiveRatio) :
    match checkFit n mean pairs candidate parameters tolerance with
    | .invalidCandidate _ => ¬ (problem n mean pairs).CandidateFeasible candidate
    | .invalidMultipliers _ => ¬ (problem n mean pairs).MultipliersValid parameters
    | .gapTooWide certificate _ => StringCertificate n mean pairs candidate certificate
    | .certified certificate _ =>
        StringCertificate n mean pairs candidate certificate ∧
        ∀ law, StringFeasible n mean pairs law →
          ExactLog.LE (stringEntropy n law)
            (ExactLog.add (stringEntropy n (lift n (countLaw n candidate certificate.feasible.1)))
              (ExactLog.ofSignedRatio tolerance.toSignedRatio)) := by
  cases checkFit n mean pairs candidate parameters tolerance with
  | invalidCandidate refutes => exact refutes
  | invalidMultipliers refutes => exact refutes
  | gapTooWide certificate _ => exact certificate_onStrings n mean pairs candidate certificate
  | certified certificate gap =>
      let sound := certificate_onStrings n mean pairs candidate certificate
      exact ⟨sound, sound.objective_gap tolerance gap⟩

end Thesis.Probability.Distros.ExchangeableCountEntropy
