import Thesis.Probability.ConstructiveRealExternalEntropyCertificate
import Thesis.Probability.Distros.Binomial
import Thesis.Probability.Distros.FactorialMoments
import Thesis.Probability.Distros.EntropyDataProcessing
import Thesis.Probability.FiniteUniformProduct
import Thesis.Probability.ConstructivePermutation

/-!
# A compressed maximum-entropy problem on binary counts

The inputs are a length and bounds on the expected number of ones and
the expected number of active pairs. The original binary strings have
one orbit for each possible count. A compressed witness stores a
rational law on these counts. Its point query counts the ones in the
requested string and divides the corresponding orbit mass by the
binomial multiplicity.

The reference weights and constraint coefficients used by the fitting
certificate are computed directly on the count grid. Neither fitting
nor querying the compressed witness builds the original string domain
or a list of permutations.
-/

namespace Thesis.Probability.Distros.ExchangeableCountEntropy

open Combinatorics
open RationalLinear

/-- The orbit label of a binary string, computed in one pass. -/
def count (length : Nat) (string : Fin length → Bool) : Fin (length + 1) :=
  ⟨trueCount length string, Nat.lt_succ_of_le (trueCount_le length string)⟩

/-- Compute the binomial coefficient with two products and one exact
division. The Pascal recurrence is used in the proof of correctness. -/
def countBinom (n k : Nat) : Nat := fallingFactorial n k / fallingFactorial k k

theorem countBinom_eq (n k : Nat) : countBinom n k = binom n k := by
  unfold countBinom
  rw [fallingFactorial_binom]
  exact Nat.mul_div_cancel_left _ (fallingFactorial_pos k k (Nat.le_refl k))

/-- Number of microstates represented by this count. At a boundary
count the multiplicity is one. -/
def multiplicity (length : Nat) (k : Fin (length + 1)) : PositiveRatio :=
  PositiveRatio.ofNat (countBinom length k.val) (by
    rw [countBinom_eq]
    exact binom_pos_of_le length k.val (Nat.le_of_lt_succ k.isLt))

/-- Proof-side grid of full strings. Its construction is absent from
the executable definitions for the count problem and its point queries. -/
def binaryGrid (length : Nat) : EntropyGrid (Fin length → Bool) :=
  ⟨FiniteProduct.enumeration length (fun _ => Bool) (fun _ => [false, true]),
    FiniteProduct.enumeration_nodup length (fun _ => Bool) (fun _ => [false, true])
      (fun _ => inferInstance) (fun _ => by change ([false, true] : List Bool).Nodup; decide)⟩

theorem binaryGrid_complete (length : Nat) (string : Fin length → Bool) :
    string ∈ (binaryGrid length).cells :=
  FiniteProduct.enumeration_complete length (fun _ => Bool) (fun _ => [false, true])
    (fun _ value => by
      change value ∈ ([false, true] : List Bool)
      cases value
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) string

/-- Counting the distinct strings in a count cell gives exactly the
binomial number used by the compressed executable. The equality reuses
the actual unit-weight Bernoulli history count. -/
theorem multiplicity_is_fiber_size (length : Nat) (k : Fin (length + 1)) :
    (multiplicity length k).num =
      ((binaryGrid length).cells.filter (fun string => decide (count length string = k))).length := by
  have unitAtoms : bernoulliProductAtoms length 1 1 (by decide) =
      (binaryGrid length).cells.map (fun string => (string, 1)) :=
    FiniteProduct.atoms_eq_unit length (fun _ => Bool)
      (fun _ => (bernoulliDistro 1 1 (by decide)).record) (fun _ => [false, true]) (fun _ => rfl)
  have eventSame :
      (fun string => decide (trueCount length string = k.val)) =
        (fun string => decide (count length string = k)) := by
    funext string
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun equal => Fin.ext equal, fun equal => congrArg Fin.val equal⟩
  have counted := trueCount_mass length 1 1 (by decide) k.val
  rw [unitAtoms, eventSame, FiniteProbRecord.eventMass_unit, Thesis.Probability.count,
    List.countP_eq_length_filter] at counted
  simpa only [multiplicity, PositiveRatio.ofNat, countBinom_eq, binomTerm, Nat.one_pow, Nat.mul_one] using counted.symm

def ones (k : Fin (length + 1)) : SignedRatio :=
  ⟨k.val, 1, by decide⟩

def activePairs (k : Fin (length + 1)) : SignedRatio :=
  ⟨countBinom k.val 2, 1, by decide⟩

private def exactRows (response : Fin states → SignedRatio) (mean : SignedRatio) :
    List (RationalConstraint states) :=
  [⟨response, mean⟩, ⟨fun i => (response i).neg, mean.neg⟩]

/-- Exact moment rows on the count grid. The pair constraint may be
omitted, leaving just the mean. Both features are integer-valued. -/
def problem (length : Nat) (mean : SignedRatio) (pairs : Option SignedRatio) : RationalEntropyProblem (length + 1) :=
  ⟨Nat.succ_pos _, exactRows (ones (length := length)) mean ++
    (match pairs with
    | none => []
    | some value => exactRows (activePairs (length := length)) value)⟩

/-- Query one binary string from the compressed rational witness.
All strings with the same count have the same returned mass. -/
def stringMass (length : Nat) (law : Distro (Fin (length + 1))) (string : Fin length → Bool) : QProb :=
  QProb.mul (law.pmf (count length string)) (multiplicity length (count length string)).inv.toQProb

theorem stringMass_of_equal_count (length : Nat) (law : Distro (Fin (length + 1)))
    (left right : Fin length → Bool) (same : trueCount length left = trueCount length right) :
    stringMass length law left = stringMass length law right := by
  have labels : count length left = count length right := Fin.ext same
  unfold stringMass
  rw [labels]

/-- The point-query formula spends exactly the given mass of a count
cell. The proof uses the full finite fiber, while the point-query code
uses only its binomial cardinality. -/
theorem stringMass_fiber (length : Nat) (law : Distro (Fin (length + 1))) (k : Fin (length + 1)) :
    QProb.Equiv (QProb.listSum (((binaryGrid length).fiber (count length) k).map (stringMass length law)))
      (law.pmf k) := by
  let fiber := (binaryGrid length).fiber (count length) k
  let point := QProb.mul (law.pmf k) (multiplicity length k).inv.toQProb
  have pointwise := qprob_listSum_map_congr_on_mem fiber (stringMass length law) (fun _ => point) (fun string listed => by
    have label : count length string = k := of_decide_eq_true (List.mem_filter.mp listed).2
    unfold stringMass
    rw [label]
    exact QProb.equiv_refl point)
  have total := QProb.listSum_mk_same_den point.den point.den_pos (fiber.map fun _ => point.num)
  rw [List.map_map] at total
  have sumConstant (values : List (Fin length → Bool)) :
      (values.map fun _ => point.num).sum = values.length * point.num := by
    induction values with
    | nil => simp
    | cons value rest ih => simp [ih, Nat.add_mul, Nat.add_comm]
  have size : fiber.length = (multiplicity length k).num := (multiplicity_is_fiber_size length k).symm
  refine QProb.equiv_trans pointwise (QProb.equiv_trans total ?_)
  change (fiber.map fun _ => point.num).sum * (law.pmf k).den = (law.pmf k).num * point.den
  rw [sumConstant fiber, size]
  simp only [point, QProb.mul, PositiveRatio.inv, PositiveRatio.toQProb,
    multiplicity, PositiveRatio.ofNat, Nat.mul_one]
  ac_rfl

/-- The compressed point queries constitute a normalized full law.
Only the proof uses the list of binary strings. -/
theorem stringMass_normalized (length : Nat) (law : Distro (Fin (length + 1))) :
    QProb.Equiv (QProb.listSum ((binaryGrid length).cells.map (stringMass length law))) QProb.one := by
  letI : DecidableEq (Fin length → Bool) := FiniteProduct.assignmentDecidableEq length (fun _ => Bool) (fun _ => inferInstance)
  let source := binaryGrid length
  let target : EntropyGrid (Fin (length + 1)) := ⟨List.finRange (length + 1), finRange_nodup _⟩
  let key := count length
  let mass := stringMass length law
  have partition := source.fiber_partition target key (fun value _ => List.mem_finRange (key value))
  have sum := QProb.listSum_perm (partition.map mass)
  rw [List.map_flatMap] at sum
  refine QProb.equiv_trans sum (QProb.equiv_trans (QProb.listSum_flatMap target.cells _) ?_)
  exact QProb.equiv_trans (QProb.listSum_map_congr target.cells _ law.pmf (stringMass_fiber length law))
    (law.pmf_grid_normalization target (fun atom _ _ => List.mem_finRange atom.1))

/-- Certify a proposed count fit using only its n+1 rational coordinates
and supplied dual multipliers. The objective includes multiplicities. -/
def checkFit (length : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (length + 1) → SignedRatio)
    (parameters : Fin (problem length mean pairs).rows.length → SignedRatio) (tolerance : PositiveRatio) :
    (problem length mean pairs).ExternalFitResult (multiplicity length) candidate parameters tolerance :=
  (problem length mean pairs).checkExternalFit (multiplicity length) candidate parameters tolerance


private theorem trueCount_as_list_count (n : Nat) (string : Fin n → Bool) :
    trueCount n string = ((List.finRange n).map string).count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [trueCount, List.finRange_succ_last, List.map_append, List.map_map, List.count_append, ih]
      cases last : string (Fin.last n) <;> simp [Function.comp_def, last]

private theorem boolean_counts_length (values : List Bool) :
    values.count true + values.count false = values.length := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      cases value <;> simp <;> omega

/-- Two bit strings are in the same coordinate-permutation orbit exactly
when their counts agree. List permutation states the relation constructively,
without generating the permutations. -/
theorem equal_count_iff_permutation (n : Nat) (left right : Fin n → Bool) :
    count n left = count n right ↔ ((List.finRange n).map left).Perm ((List.finRange n).map right) := by
  constructor
  · intro same
    have ones : ((List.finRange n).map left).count true = ((List.finRange n).map right).count true := by
      rw [← trueCount_as_list_count, ← trueCount_as_list_count]
      exact congrArg Fin.val same
    have leftLength := boolean_counts_length ((List.finRange n).map left)
    have rightLength := boolean_counts_length ((List.finRange n).map right)
    rw [List.length_map, List.length_finRange] at leftLength rightLength
    apply ConstructivePermutation.perm_of_count_eq
    intro bit
    cases bit
    · omega
    · exact ones
  · intro perm
    apply Fin.ext
    change trueCount n left = trueCount n right
    rw [trueCount_as_list_count, trueCount_as_list_count]
    exact perm.count_eq true


/-- The witness on the count grid can be queried directly from a checked
rational vector. Both validation and point queries depend only on the
n+1 count coordinates. -/
def checkedStringMass (length : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (candidate : Fin (length + 1) → SignedRatio)
    (_ : (problem length mean pairs).CandidateFeasible candidate) (string : Fin length → Bool) : QProb :=
  let k := count length string
  let value := candidate k
  QProb.mul ⟨value.num.toNat, value.den, value.den_pos⟩ (multiplicity length k).inv.toQProb


end Thesis.Probability.Distros.ExchangeableCountEntropy
