import Thesis.Probability.Distros.SharedSeedIID
import Thesis.Probability.FiniteProductResponse
import Thesis.Probability.FiniteAMGM

/-!
# Sharp zero-shared-entropy acceptance rate

Zero seed entropy concentrates the *label law* at one label. For an
interior slice and supported acceptance, each slice word then has
positive component mass. Compare two words that exchange a one and a
zero at the desired pair of positions. All the remaining positive
factors cancel. Equality of the two products is exactly equality of
the Bernoulli odds, or equivalently equality of their parameters.

The resulting binomial probability is maximized at the slice fraction
`k/n`. Clearing denominators reduces that optimization to the existing
weighted natural-number AM–GM theorem. No differential calculus or
optimal choice of a real parameter is required.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance oddsWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem cancel_factor {p q r : QProb} (positive : 0 < r.num)
    (same : QProb.Equiv (QProb.mul p r) (QProb.mul q r)) : QProb.Equiv p q := by
  change p.num * r.num * (q.den * r.den) = q.num * r.num * (p.den * r.den) at same
  have moveLeft : p.num * r.num * (q.den * r.den) =
      (p.num * q.den) * (r.num * r.den) := by ac_rfl
  have moveRight : q.num * r.num * (p.den * r.den) =
      (q.num * p.den) * (r.num * r.den) := by ac_rfl
  rw [moveLeft, moveRight] at same
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos positive r.den_pos) same

private theorem odds_equiv {p q : QProb} (hp : QProb.LE p QProb.one) (hq : QProb.LE q QProb.one)
    (cross : QProb.Equiv (QProb.mul p (otherMass q)) (QProb.mul (otherMass p) q)) :
    QProb.Equiv p q := by
  change p.num * (q.den - q.num) * (p.den * q.den) =
    (p.den - p.num) * q.num * (p.den * q.den) at cross
  have cross := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos p.den_pos q.den_pos) cross
  have first := congrArg (p.num * ·) (Nat.sub_add_cancel (num_le_den hq))
  have second := congrArg (· * q.num) (Nat.sub_add_cancel (num_le_den hp))
  change p.num * (q.den - q.num + q.num) = p.num * q.den at first
  change (p.den - p.num + p.num) * q.num = p.den * q.num at second
  rw [Nat.mul_add] at first
  rw [Nat.add_mul] at second
  change p.num * q.den = q.num * p.den
  rw [Nat.mul_comm q.num p.den]
  omega

private def wordTerms [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (word : Word n) (i : Fin n) : QProb :=
  (bitLaw (model.chance z i) (model.bounded z i)).pmf (word i)

private def exceptTwo (i j : Fin n) (masses : Fin n → QProb) : QProb :=
  qProductWithout n j (fun t => if t = i then QProb.one else masses t)

private theorem splitTwo (i j : Fin n) (different : i ≠ j) (masses : Fin n → QProb) :
    QProb.Equiv (qProduct n masses)
      (QProb.mul (QProb.mul (masses i) (masses j)) (exceptTwo i j masses)) := by
  have split := qProduct_coordinate n i masses
  have second := qProduct_coordinate n j (fun t => if t = i then QProb.one else masses t)
  rw [if_neg (Ne.symm different)] at second
  refine QProb.equiv_trans split (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) second) ?_)
  exact QProb.equiv_symm (QProb.mul_assoc _ _ _)

/-- A zero-cost, supported and uniform interior-slice proposal has one
live law whose Bernoulli parameters all agree. -/
theorem Protocol.same_chance_of_seed_one [DecidableEq Z] (model : Protocol Z n) (k : Fin (n + 1))
    (positive : 0 < k.val) (interior : k.val < n) (threshold : QProb)
    (fit : model.Feasible k threshold) (z : Z) (one : QProb.Equiv (model.seed.pmf z) QProb.one)
    (i j : Fin n) : QProb.Equiv (model.chance z i) (model.chance z j) := by
  by_cases same : i = j
  · subst j
    exact QProb.equiv_refl _
  have live (word : Word n) (included : word ∈ (sliceGrid n k).cells) :
      (model.component z).EventPositive (singletonEvent word) := by
    have mass := (QProb.equiv_num_pos_iff (fit.uniform word included)).mpr (fit.supported)
    have proposed := Nat.pos_of_mul_pos_left mass
    exact (QProb.equiv_num_pos_iff (model.proposal_of_seed_one z one (singletonEvent word))).mp proposed
  obtain ⟨word, included, atI, atJ⟩ := slice_has_pair k positive interior i j same
  let swapped := swapAt i j word
  have swappedIncluded : swapped ∈ (sliceGrid n k).cells := by
    apply (mem_sliceGrid _ k).mpr
    change sliceEvent n k (swapAt i j word) = true
    rw [swapAt_preserves_slice]
    exact (mem_sliceGrid _ k).mp included
  have swappedI : swapped i = false := (swapAt_first i j word same).trans atJ
  have swappedJ : swapped j = true := (swapAt_second i j word same).trans atI
  let first := wordTerms model z word
  let second := wordTerms model z swapped
  have remaining : QProb.Equiv (exceptTwo i j first) (exceptTwo i j second) := by
    apply qProductWithout_congr
    intro t awayJ
    by_cases atChosen : t = i
    · simp only [atChosen, if_true]
      exact QProb.equiv_refl _
    · simp only [if_neg atChosen, first, second, wordTerms, swapped,
        swapAt_else i j t word atChosen awayJ]
      exact QProb.equiv_refl _
  have remainingPositive : 0 < (exceptTwo i j first).num := by
    apply (qProduct_num_pos_iff n _).mpr
    intro t
    by_cases atJ' : t = j
    · simp only [if_pos atJ', QProb.one]
      exact Nat.zero_lt_one
    · simp only [if_neg atJ']
      by_cases atI' : t = i
      · simp only [if_pos atI', QProb.one]
        exact Nat.zero_lt_one
      · simp only [if_neg atI']
        exact (model.component_word_positive z word).mp (live word included) t
  let card := QProb.ofNat (sliceGrid n k).cells.length
  have posCard : 0 < card.num := sliceGrid_positive n k
  let p := model.proposal.probVal (singletonEvent word)
  let q := model.proposal.probVal (singletonEvent swapped)
  have matched : QProb.Equiv (QProb.mul card p) (QProb.mul card q) :=
    QProb.equiv_trans (fit.uniform word included) (QProb.equiv_symm (fit.uniform swapped swappedIncluded))
  have equal := cancel_factor posCard (QProb.equiv_trans (QProb.mul_comm p card)
    (QProb.equiv_trans matched (QProb.mul_comm card q)))
  have factor (w : Word n) : QProb.Equiv (model.proposal.probVal (singletonEvent w))
      (QProb.mul (QProb.mul (wordTerms model z w i) (wordTerms model z w j))
        (exceptTwo i j (wordTerms model z w))) :=
    QProb.equiv_trans (model.proposal_of_seed_one z one (singletonEvent w))
      (QProb.equiv_trans (model.component_word z w) (splitTwo i j same (wordTerms model z w)))
  have left := factor word
  have right := QProb.equiv_trans (factor swapped)
    (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm remaining))
  have reduced := cancel_factor remainingPositive (QProb.equiv_trans
    (QProb.equiv_symm left) (QProb.equiv_trans equal right))
  have leftTerms : QProb.Equiv (QProb.mul (first i) (first j))
      (QProb.mul (model.chance z i) (otherMass (model.chance z j))) := by
    simp only [first, wordTerms, atI, atJ]
    exact QProb.mul_congr (bitLaw_pmf_true _ _) (bitLaw_pmf_false _ _)
  have rightTerms : QProb.Equiv (QProb.mul (second i) (second j))
      (QProb.mul (otherMass (model.chance z i)) (model.chance z j)) := by
    simp only [second, wordTerms, swappedI, swappedJ]
    exact QProb.mul_congr (bitLaw_pmf_false _ _) (bitLaw_pmf_true _ _)
  exact odds_equiv (model.bounded z i) (model.bounded z j)
    (QProb.equiv_trans (QProb.equiv_symm leftTerms) (QProb.equiv_trans reduced rightTerms))

private theorem component_iid [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (parameter : QProb) (bounded : QProb.LE parameter QProb.one)
    (common : ∀ i, QProb.Equiv (model.chance z i) parameter) :
    (⟨model.component z⟩ : Distro (Word n)).SameLaw ⟨(iidWitness n parameter bounded).component ()⟩ := by
  apply Distro.sameLaw_of_pmf
  intro word
  refine QProb.equiv_trans (model.component_word z word)
    (QProb.equiv_trans ?_ (QProb.equiv_symm ((iidWitness n parameter bounded).component_word () word)))
  apply qProduct_congr
  intro i
  have same : (bitLaw (model.chance z i) (model.bounded z i)).SameLaw (bitLaw parameter bounded) := by
    apply Distro.sameLaw_of_singletons_except _ _ bitGrid.cells bitGrid.distinct bitGrid_complete false
    intro bit nonzero
    cases bit
    · exact False.elim (nonzero rfl)
    · exact QProb.equiv_trans (bitLaw_pmf_true _ _) (QProb.equiv_trans (common i)
        (QProb.equiv_symm (bitLaw_pmf_true _ _)))
  exact same (singletonEvent (word i))

/-- The rational optimum's common local parameter. -/
def sliceFraction (n : Nat) (k : Fin (n + 1)) (positive : 0 < n) : QProb :=
  ⟨k.val, n, positive⟩

theorem sliceFraction_bounded (n : Nat) (k : Fin (n + 1)) (positive : 0 < n) :
    QProb.LE (sliceFraction n k positive) QProb.one := by
  change k.val * 1 ≤ 1 * n
  simpa only [Nat.mul_one, Nat.one_mul] using Nat.le_of_lt_succ k.isLt

private theorem iid_weight_inequality (n k u v : Nat) (positive : 0 < k) (interior : k < n)
    (uv : u ≤ v) :
    (u ^ k * (v - u) ^ (n - k)) * n ^ n ≤
      (k ^ k * (n - k) ^ (n - k)) * v ^ n := by
  let l := n - k
  let den := v * k * l
  let r := u * n * l
  let s := (v - u) * n * k
  let items := [(r, k), (s, l)]
  have sumKL : k + l = n := Nat.add_sub_of_le (Nat.le_of_lt interior)
  have total : Combinatorics.weightTotal items = n := by
    change k + (l + 0) = n
    rw [Nat.add_zero, sumKL]
  have sum : Combinatorics.weightedSum items ≤ Combinatorics.weightTotal items * den := by
    rw [total]
    change k * r + (l * s + 0) ≤ n * den
    rw [Nat.add_zero]
    apply Nat.le_of_eq
    calc
      k * r + l * s = u * (n * k * l) + (v - u) * (n * k * l) := by
        dsimp only [r, s]
        ac_rfl
      _ = (u + (v - u)) * (n * k * l) := (Nat.add_mul _ _ _).symm
      _ = n * den := by
        rw [Nat.add_sub_of_le uv]
        dsimp only [den]
        ac_rfl
  have estimate := FiniteAMGM.weighted_product_le_pow items den (by rw [total]; omega) sum
  rw [total] at estimate
  change r ^ k * (s ^ l * 1) ≤ den ^ n at estimate
  rw [Nat.mul_one] at estimate
  let cancel := l ^ k * k ^ l
  have factorPositive : 0 < cancel := Nat.mul_pos
    (Nat.pow_pos (Nat.sub_pos_of_lt interior)) (Nat.pow_pos positive)
  have first : r ^ k * s ^ l = (u ^ k * (v - u) ^ l) * n ^ n * cancel := by
    dsimp only [r, s, cancel]
    have splitPower : n ^ n = n ^ k * n ^ l := by
      conv => lhs; rhs; rw [← sumKL]
      rw [Nat.pow_add]
    rw [splitPower]
    simp only [Nat.mul_pow]
    ac_rfl
  have second : den ^ n = (k ^ k * l ^ l) * v ^ n * cancel := by
    dsimp only [den, cancel]
    simp only [Nat.mul_pow]
    have kPower : k ^ n = k ^ k * k ^ l := by
      conv => lhs; rhs; rw [← sumKL]
      rw [Nat.pow_add]
    have lPower : l ^ n = l ^ k * l ^ l := by
      conv => lhs; rhs; rw [← sumKL]
      rw [Nat.pow_add]
    rw [kPower, lPower]
    ac_rfl
  rw [first, second] at estimate
  exact Nat.le_of_mul_le_mul_right estimate factorPositive

theorem iidRate_le_sliceFraction (n : Nat) (k : Fin (n + 1)) (positive : 0 < k.val)
    (interior : k.val < n) (chance : QProb) (bounded : QProb.LE chance QProb.one) :
    QProb.LE (iidRate n k chance) (iidRate n k (sliceFraction n k (Nat.zero_lt_of_lt interior))) := by
  have power := iid_weight_inequality n k.val chance.num chance.den positive interior
    (num_le_den bounded)
  have bounded := Nat.mul_le_mul_left (Combinatorics.binom n k.val) power
  change Combinatorics.binom n k.val * chance.num ^ k.val *
      (chance.den - chance.num) ^ (n - k.val) * n ^ n ≤
    Combinatorics.binom n k.val * k.val ^ k.val * (n - k.val) ^ (n - k.val) * chance.den ^ n
  simpa only [Nat.mul_assoc] using bounded

/-- At zero cost, the acceptance rate is bounded by the binomial mass
at its maximizing rational parameter. The theorem quantifies over
arbitrary original seed grids and any positive supported threshold. -/
theorem Protocol.zeroCost_rate_le [DecidableEq Z] (model : Protocol Z n)
    (k : Fin (n + 1)) (positive : 0 < k.val) (interior : k.val < n)
    (threshold : QProb) (fit : model.Feasible k threshold)
    (free : ExactLog.Equiv model.cost ExactLog.zero) :
    QProb.LE (model.acceptance k) (iidRate n k (sliceFraction n k (Nat.zero_lt_of_lt interior))) := by
  obtain ⟨z, _, concentrated⟩ := model.exists_pmf_one_of_cost_zero free
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt interior⟩
  let parameter := model.chance z i
  have comparison := iidRate_le_sliceFraction n k positive interior parameter (model.bounded z i)
  have likelihood := model.proposal_of_seed_one z concentrated (sliceEvent n k)
  have same := component_iid model z parameter (model.bounded z i)
    (fun j => model.same_chance_of_seed_one k positive interior threshold fit z concentrated j i)
  have rate := QProb.equiv_trans likelihood
    (QProb.equiv_trans (same (sliceEvent n k)) (iidComponent_rate n k parameter (model.bounded z i)))
  exact QProb.le_congr (QProb.equiv_symm rate) (QProb.equiv_refl _) comparison

theorem zeroCost_rate_attained (n : Nat) (k : Fin (n + 1)) (positive : 0 < k.val) (interior : k.val < n) :
    let parameter := sliceFraction n k (Nat.zero_lt_of_lt interior)
    let target := iidRate n k parameter
    let model := iidWitness n parameter (sliceFraction_bounded n k (Nat.zero_lt_of_lt interior))
    model.Feasible k target ∧ ExactLog.Equiv model.cost ExactLog.zero := by
  let parameter := sliceFraction n k (Nat.zero_lt_of_lt interior)
  let bounded := sliceFraction_bounded n k (Nat.zero_lt_of_lt interior)
  have rate := iidWitness_rate n k parameter bounded
  refine ⟨⟨?_, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm rate) (QProb.le_refl _),
    iidWitness_uniform n k parameter bounded⟩, iidWitness_cost n parameter bounded⟩
  exact Nat.mul_pos (Nat.mul_pos (binom_pos_of_le n k.val (Nat.le_of_lt interior)) (Nat.pow_pos positive))
    (Nat.pow_pos (Nat.sub_pos_of_lt interior))

end Thesis.Probability.Distros.SharedSeedAcceptance
