import Thesis.Probability.Distros.FiniteWallis
import Thesis.Probability.Distros.FactorialMoments
import Thesis.Probability.ExactLogRationalArithmetic

/-!
# Entropy measured by finite descriptions of ordered records

**Question.** How many bits per position distinguish the ordered records
with a declared histogram of label frequencies?

**Domain.** A normalized finite rational law has an explicit common-count
presentation. Repetition scales all counts without changing that law.
Zero-count labels and empty internal records are retained.

**Transformations and composition.** A grouped record specifies a sequence
of group labels and a separate internal sequence for each group. The
multiplicities multiply, including when a group has no occurrences. Dividing
the calibrated count of descriptions by the total record length weights
each internal rate by its share of positions.

**Relations.** More records require at least as many available binary
descriptions. The finite Wallis estimate and integer bit bounds identify
the record rate with the exact Shannon entropy at arbitrary precision.

**Calibration.** A description of length `b` supplies `2^b` binary strings.
The proof starts from comparisons of natural counts, without imposing a
prior choice or an entropy grouping axiom.
-/

namespace Thesis.Probability.Distros

open Combinatorics ExactLog

private def product (values : List Nat) : Nat := values.foldr Nat.mul 1

private theorem product_append (first second : List Nat) :
    product (first ++ second) = product first * product second := by
  induction first with
  | nil => simp [product]
  | cons head tail ih =>
    change head * product (tail ++ second) = (head * product tail) * product second
    rw [ih, Nat.mul_assoc]

private def factorial (n : Nat) : Nat := fallingFactorial n n

private theorem multiply_internal_factorials (counts : List Nat) :
    histogramMultiplicity counts * product (counts.map factorial) = factorial counts.sum := by
  have asCoefficient : ∀ cs : List Nat,
      multinomialWeight (List.replicate cs.length 1) cs = multiCoeff cs := by
    intro cs
    induction cs with
    | nil => rfl
    | cons size rest ih =>
      simp only [List.length_cons, List.replicate_succ, multinomialWeight, multiCoeff,
        Nat.one_pow, Nat.mul_one, ih]
  unfold histogramMultiplicity
  rw [eventMass_multinomialAtoms, if_pos rfl, asCoefficient]
  induction counts with
  | nil => rfl
  | cons size rest ih =>
    change (binom (size + rest.sum) size * multiCoeff rest) *
      (factorial size * product (rest.map factorial)) = factorial (size + rest.sum)
    calc
      _ = binom (size + rest.sum) size * factorial size *
          (multiCoeff rest * product (rest.map factorial)) := by ac_rfl
      _ = _ := by
        rw [ih]
        simpa [factorial] using binom_factorial_split (size + rest.sum) size (Nat.le_add_right _ _)

/-- Group sums count the group-label sequence. The product counts the
separate fine-label sequences within each group. This exact factorization
includes empty groups and zero-count labels. -/
theorem histogramMultiplicity_grouped (groups : List (List Nat)) :
    histogramMultiplicity groups.flatten =
      histogramMultiplicity (groups.map List.sum) * product (groups.map histogramMultiplicity) := by
  have lengthSum : groups.flatten.sum = (groups.map List.sum).sum := by
    induction groups with
    | nil => rfl
    | cons group rest ih =>
      simp only [List.flatten_cons, List.sum_append_nat, List.map_cons, List.sum_cons, ih]
  have factors : product (groups.map histogramMultiplicity) * product (groups.flatten.map factorial) =
      product ((groups.map List.sum).map factorial) := by
    clear lengthSum
    induction groups with
    | nil => rfl
    | cons group rest ih =>
      simp only [List.flatten_cons, List.map_append, product_append, List.map_cons]
      change (histogramMultiplicity group * product (rest.map histogramMultiplicity)) *
        (product (group.map factorial) * product (rest.flatten.map factorial)) =
          factorial group.sum * product ((rest.map List.sum).map factorial)
      calc
        _ = (histogramMultiplicity group * product (group.map factorial)) *
            (product (rest.map histogramMultiplicity) * product (rest.flatten.map factorial)) := by ac_rfl
        _ = _ := by rw [multiply_internal_factorials, ih]
  have positive : ∀ counts : List Nat, 0 < product (counts.map factorial) := by
    intro counts
    induction counts with
    | nil => decide
    | cons size rest ih =>
      exact Nat.mul_pos (fallingFactorial_pos size size (Nat.le_refl _)) ih
  apply Nat.eq_of_mul_eq_mul_right (positive groups.flatten)
  rw [multiply_internal_factorials, lengthSum, Nat.mul_assoc, factors, multiply_internal_factorials]

private theorem all_multiplicities_positive (counts : List Nat) :
    0 < histogramMultiplicity counts := by
  by_cases live : 0 < histogramMultiplicity counts
  · exact live
  · have zero := Nat.eq_zero_of_not_pos live
    have counted := multiply_internal_factorials counts
    rw [zero, Nat.zero_mul] at counted
    exact False.elim ((Nat.ne_of_gt (fallingFactorial_pos counts.sum counts.sum (Nat.le_refl _)))
      counted.symm)

/-- Calibrate the number of ordered descriptions in bits. The empty record
counts as one description, so no logarithm of zero is involved. -/
def recordedInformation (counts : List Nat) : ExactLog :=
  log (PositiveRatio.ofNat (histogramMultiplicity counts) (all_multiplicities_positive counts))

private theorem log_group_product (groups : List (List Nat)) :
    Equiv (listSum (groups.map recordedInformation))
      (log (PositiveRatio.ofNat (product (groups.map histogramMultiplicity)) (by
        induction groups with
        | nil => decide
        | cons group rest ih => exact Nat.mul_pos (all_multiplicities_positive group) ih))) := by
  induction groups with
  | nil => exact equiv_refl _
  | cons group rest ih =>
    simp only [List.map_cons, listSum]
    refine equiv_trans (add_congr (equiv_refl (recordedInformation group)) ih) ?_
    unfold recordedInformation
    rw [log_mul]
    exact equiv_refl _

/-- At every finite histogram, the cost of a full description is the
cost of describing the group sequence plus the internal description costs.
This follows from the count factorization and the additive bit scale. -/
theorem recordedInformation_grouped (groups : List (List Nat)) :
    Equiv (recordedInformation groups.flatten)
      (add (recordedInformation (groups.map List.sum))
        (listSum (groups.map recordedInformation))) := by
  apply equiv_symm
  refine equiv_trans (add_congr (equiv_refl _) (log_group_product groups)) ?_
  unfold recordedInformation
  rw [log_mul]
  apply (log_equiv_log_iff _ _).mpr
  change histogramMultiplicity (groups.map List.sum) * product (groups.map histogramMultiplicity) * 1 =
    histogramMultiplicity groups.flatten * (1 * 1)
  simp only [Nat.mul_one, histogramMultiplicity_grouped]

/-- Bits per position for a nonempty histogram. An internal sequence of
length zero contributes zero bits and is never divided by zero. -/
def recordedRate (counts : List Nat) : ExactLog :=
  if live : 0 < counts.sum then divideNat (recordedInformation counts) counts.sum live else zero

private theorem histogramMultiplicity_of_empty_record (counts : List Nat) (empty : counts.sum = 0) :
    histogramMultiplicity counts = 1 := by
  have counted := multiply_internal_factorials counts
  have units : ∀ values : List Nat, values.sum = 0 →
      product (values.map factorial) = 1 := by
    intro values
    induction values with
    | nil => intro _; rfl
    | cons head tail ih =>
      intro null
      have zeroHead : head = 0 := by simp only [List.sum_cons] at null; omega
      subst head
      have zeroTail : tail.sum = 0 := by simpa using null
      change factorial 0 * product (tail.map factorial) = 1
      rw [ih zeroTail]
      rfl
  rw [units counts empty, Nat.mul_one, empty] at counted
  exact counted

private theorem weighted_rate (group : List Nat) (n : Nat) (live : 0 < n) :
    Equiv (divideNat (recordedInformation group) n live)
      (scaleRatio ⟨group.sum, n, live⟩ (recordedRate group)) := by
  by_cases used : 0 < group.sum
  · rw [recordedRate, dif_pos used, SupportedType.divideNat_eq_scaleRatio,
      SupportedType.divideNat_eq_scaleRatio, scaleRatio_mul]
    apply scaleRatio_weight_congr
    simp only [QProb.Equiv, QProb.mul, Nat.mul_one, Nat.mul_comm]
  · have empty : group.sum = 0 := Nat.eq_zero_of_not_pos used
    have infoZero : Equiv (recordedInformation group) zero := by
      apply (log_equiv_log_iff _ _).mpr
      simp [PositiveRatio.Equiv, PositiveRatio.ofNat, PositiveRatio.toQProb, QProb.Equiv,
        histogramMultiplicity_of_empty_record group empty, PositiveRatio.one]
    rw [recordedRate, dif_neg used, SupportedType.divideNat_eq_scaleRatio]
    exact equiv_trans (scaleRatio_value_congr _ infoZero)
      (equiv_trans (scaleRatio_zero_value _) (equiv_symm (scaleRatio_zero_value _)))

private theorem recordedRate_of_live (counts : List Nat) (live : 0 < counts.sum) :
    recordedRate counts = divideNat (recordedInformation counts) counts.sum live :=
  dif_pos live

/-- The factor on an internal rate is its actual share of positions.
This identity is exact before taking any limit. -/
theorem recordedRate_grouped (groups : List (List Nat)) (live : 0 < groups.flatten.sum) :
    Equiv (recordedRate groups.flatten)
      (add (recordedRate (groups.map List.sum))
        (listSum (groups.map fun group =>
          scaleRatio ⟨group.sum, groups.flatten.sum, live⟩ (recordedRate group)))) := by
  let n := groups.flatten.sum
  have lengthSum : ∀ blocks : List (List Nat), (blocks.map List.sum).sum = blocks.flatten.sum := by
    intro blocks
    induction blocks with
    | nil => rfl
    | cons group rest ih =>
      simp only [List.flatten_cons, List.sum_append_nat, List.map_cons, List.sum_cons, ih]
  have sameTotal : (groups.map List.sum).sum = n := lengthSum groups
  have outerLive : 0 < (groups.map List.sum).sum := sameTotal.symm ▸ live
  rw [recordedRate_of_live _ live, recordedRate_of_live _ outerLive]
  rw [SupportedType.divideNat_eq_scaleRatio, SupportedType.divideNat_eq_scaleRatio]
  refine equiv_trans (scaleRatio_value_congr _ (recordedInformation_grouped groups))
    (equiv_trans (scaleRatio_add_value _ _ _) ?_)
  apply add_congr
  · exact scaleRatio_weight_congr (by simp [QProb.Equiv, sameTotal, n]) _
  · refine equiv_trans (equiv_symm (listSum_scaleRatio _ _)) ?_
    simp only [List.map_map, Function.comp_def]
    apply listSum_map_congr
    intro group _
    rw [← SupportedType.divideNat_eq_scaleRatio]
    exact weighted_rate group n live

/-- Number of bits in a shortest fixed-length binary description for every
record of the stipulated histogram. The integer comparison handles exact
powers of two without rounding them up. -/
def histogramDescriptionBits (counts : List Nat) : Nat :=
  let records := histogramMultiplicity counts
  if records ≤ 2 ^ records.log2 then records.log2 else records.log2 + 1

theorem histogramDescriptionBits_minimal (counts : List Nat) (live : 0 < counts.sum) :
    histogramMultiplicity counts ≤ 2 ^ histogramDescriptionBits counts ∧
      ∀ b, histogramMultiplicity counts ≤ 2 ^ b → histogramDescriptionBits counts ≤ b := by
  let records := histogramMultiplicity counts
  have positive : records ≠ 0 := Nat.ne_of_gt (histogramMultiplicity_positive counts live)
  change records ≤ 2 ^ (if records ≤ 2 ^ records.log2 then records.log2 else records.log2 + 1) ∧
    ∀ b, records ≤ 2 ^ b → (if records ≤ 2 ^ records.log2 then records.log2 else records.log2 + 1) ≤ b
  by_cases exactPower : records ≤ 2 ^ records.log2
  · simp only [if_pos exactPower]
    refine ⟨exactPower, fun b fits => Nat.le_of_not_gt (fun less => ?_)⟩
    have nextPower : 2 ^ b < 2 ^ (b + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))
    have raised := Nat.pow_le_pow_right (by decide : 0 < 2) less
    exact Nat.not_lt_of_ge fits (Nat.lt_of_lt_of_le nextPower
      (Nat.le_trans raised (Nat.log2_self_le positive)))
  · simp only [if_neg exactPower]
    refine ⟨Nat.le_of_lt Nat.lt_log2_self, fun b fits => ?_⟩
    apply Nat.succ_le_iff.mpr
    exact Nat.lt_of_not_ge (fun within =>
      exactPower (Nat.le_trans fits (Nat.pow_le_pow_right (by decide) within)))

private def bits (numerator denominator : Nat) (live : 0 < denominator) : ExactLog :=
  ofSignedRatio ⟨numerator, denominator, live⟩

private theorem bits_whole (n : Nat) :
    bits n 1 (by decide) = log (PositiveRatio.ofNat (2 ^ n) (Nat.pow_pos (by decide))) := by
  apply ExactLog.ext
  · apply PositiveRatio.ext <;> simp [bits, ofSignedRatio, log, PositiveRatio.ofNat]
  · rfl

private theorem divide_whole (k n : Nat) (live : 0 < n) :
    divideNat (bits k 1 (by decide)) n live = bits k n live := by
  apply ExactLog.ext
  · rfl
  · exact Nat.one_mul _

private theorem bits_multiple_whole (m n : Nat) :
    Equiv (scaleNat m (bits n 1 (by decide))) (bits (m * n) 1 (by decide)) := by
  refine equiv_trans (scaleNat_ofSignedRatio _ _) (ofSignedRatio_congr ?_)
  simp [SignedRatio.Equiv, SignedRatio.scaleNat]

private theorem log_bracket (n : Nat) (live : 0 < n) :
    LE (bits n.log2 1 (by decide)) (log (PositiveRatio.ofNat n live)) ∧
      LE (log (PositiveRatio.ofNat n live)) (bits (n.log2 + 1) 1 (by decide)) := by
  rw [bits_whole, bits_whole]
  constructor
  · exact (log_le_log_iff _ _).mpr (by
      simpa [PositiveRatio.LE, PositiveRatio.ofNat, PositiveRatio.toQProb, QProb.LE] using Nat.log2_self_le (Nat.ne_of_gt live))
  · exact (log_le_log_iff _ _).mpr (by
      simpa [PositiveRatio.LE, PositiveRatio.ofNat, PositiveRatio.toQProb, QProb.LE] using Nat.le_of_lt (Nat.lt_log2_self (n := n)))

/-- The calibrated finite record rate has a rational binary bracket.
The same bracket also contains the shortest fixed-length description rate. -/
theorem recordedRate_binary_bracket (counts : List Nat) (live : 0 < counts.sum) :
    let k := (histogramMultiplicity counts).log2
    LE (bits k counts.sum live) (recordedRate counts) ∧
      LE (recordedRate counts) (bits (k + 1) counts.sum live) := by
  dsimp only
  rw [recordedRate_of_live _ live,
    ← divide_whole (histogramMultiplicity counts).log2 counts.sum live,
    ← divide_whole ((histogramMultiplicity counts).log2 + 1) counts.sum live]
  obtain ⟨lower, upper⟩ := log_bracket _ (all_multiplicities_positive counts)
  exact ⟨(divideNat_le_divideNat_iff _ _ _ _).mpr lower,
    (divideNat_le_divideNat_iff _ _ _ _).mpr upper⟩

/-- Integer bounds in bits per position. The interval also contains the
rate of the shortest fixed-length binary description. Its width is one
rounding bit plus the finite Wallis error, with the latter rounded upward. -/
theorem recordDescription_entropy_bounds (counts : List Nat) (live : 0 < counts.sum) :
    let n := counts.sum
    let lower := (histogramMultiplicity counts).log2
    let upper := lower + 1 + counts.length * ((n + 1).log2 + 1)
    let uncertainty := (ProbabilityVector.ofCounts counts n live rfl).entropy
    LE (bits lower n live) uncertainty ∧ LE uncertainty (bits upper n live) := by
  let n := counts.sum
  let records := histogramMultiplicity counts
  let k := records.log2
  let slots := PositiveRatio.ofNat (n + 1) (Nat.succ_pos n)
  let length := divideNat (log (PositiveRatio.ofNat records (histogramMultiplicity_positive counts live))) n live
  let uncertainty := (ProbabilityVector.ofCounts counts n live rfl).entropy
  let error := divideNat (scaleNat counts.length (log slots)) n live
  have wallis := finite_wallis counts live
  change LE zero (sub uncertainty length) ∧ LE (sub uncertainty length) error at wallis
  have wordBounds := log_bracket records (histogramMultiplicity_positive counts live)
  have lowerBits := (divideNat_le_divideNat_iff n live _ _).mpr wordBounds.1
  have upperBits := (divideNat_le_divideNat_iff n live _ _).mpr wordBounds.2
  rw [divide_whole] at lowerBits upperBits
  have slotBounds := (log_bracket (n + 1) (Nat.succ_pos n)).2
  have scaledSlots : LE (scaleNat counts.length (log slots))
      (scaleNat counts.length (bits ((n + 1).log2 + 1) 1 (by decide))) := by
    cases counts.length with
    | zero => exact (le_congr (scaleNat_zero _) (scaleNat_zero _)).mpr (le_refl _)
    | succ d => exact (scaleNat_le_scaleNat_iff _ (Nat.zero_lt_succ d) _ _).mpr slotBounds
  have errorBound : LE error (bits (counts.length * ((n + 1).log2 + 1)) n live) := by
    rw [← divide_whole]
    exact (divideNat_le_divideNat_iff n live _ _).mpr
      (le_trans scaledSlots ((le_congr (equiv_refl _) (bits_multiple_whole _ _)).mp (le_refl _)))
  refine ⟨le_trans lowerBits ((zero_le_sub_iff _ _).mp wallis.1), ?_⟩
  have combined := add_le_add upperBits (le_trans wallis.2 errorBound)
  refine (le_congr (add_sub_cancel _ _) ?_).mp combined
  let within := counts.length * ((n + 1).log2 + 1)
  change Equiv
    (add (ofSignedRatio ⟨Int.ofNat (k + 1), n, live⟩) (ofSignedRatio ⟨Int.ofNat within, n, live⟩))
    (ofSignedRatio ⟨Int.ofNat (k + 1 + within), n, live⟩)
  refine equiv_trans (ofSignedRatio_add _ _) (ofSignedRatio_congr ?_)
  have cast : Int.ofNat (k + 1 + within) = Int.ofNat (k + 1) + Int.ofNat within :=
    Int.natCast_add (k + 1) within
  simp only [SignedRatio.Equiv, SignedRatio.add, Int.natCast_mul, cast, Int.add_mul]
  ac_rfl


private theorem repeated_sum (counts : List Nat) (r : Nat) :
    (counts.map (r * ·)).sum = r * counts.sum := by
  induction counts with
  | nil => simp
  | cons head rest ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

/-- A constructive repetition schedule with a prescribed reciprocal error.
It uses only natural counts and integer powers of two. It is an existence
and accuracy bound, not a practical compressor. -/
def descriptionRepetitions (counts : List Nat) (precision : Nat) : Nat :=
  2 ^ (2 * (precision * (1 + counts.length * ((counts.sum + 1).log2 + 3))))

private theorem repetition_width (counts : List Nat) (precision : Nat) :
    let r := descriptionRepetitions counts precision
    let n := r * counts.sum
    precision * (1 + counts.length * ((n + 1).log2 + 1)) ≤ r := by
  let base := (counts.sum + 1).log2
  let coefficient := 1 + counts.length * (base + 3)
  let k := precision * coefficient
  let r := descriptionRepetitions counts precision
  let n := r * counts.sum
  have rForm : r = 2 ^ (2 * k) := rfl
  have rLive : 0 < r := rForm ▸ Nat.pow_pos (by decide)
  have size : n + 1 ≤ r * (counts.sum + 1) := by
    change r * counts.sum + 1 ≤ r * (counts.sum + 1)
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_left rLive _
  have logBound : (n + 1).log2 ≤ base + 2 * k := by
    have enlarged := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := counts.sum + 1)) rLive
    have bound : n + 1 < 2 ^ (base + 2 * k + 1) := by
      calc
        n + 1 ≤ r * (counts.sum + 1) := size
        _ = (counts.sum + 1) * r := Nat.mul_comm _ _
        _ < 2 ^ (base + 1) * r := enlarged
        _ = 2 ^ (base + 2 * k + 1) := by
          rw [rForm, ← Nat.pow_add]
          congr 1
          omega
    have compared := (Nat.log2_lt (Nat.succ_ne_zero n)).mpr bound
    exact Nat.le_of_lt_succ (by simpa only [Nat.succ_eq_add_one] using compared)
  have expanded : ((n + 1).log2 + 1) ≤ (base + 3) * (k + 1) := by
    rw [Nat.mul_succ, Nat.add_mul]
    omega
  have width : 1 + counts.length * ((n + 1).log2 + 1) ≤ coefficient * (k + 1) := by
    change _ ≤ (1 + counts.length * (base + 3)) * (k + 1)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.succ_pos _) (Nat.mul_le_mul_left _ expanded)
  calc
    _ ≤ precision * (coefficient * (k + 1)) := Nat.mul_le_mul_left _ width
    _ = k * (k + 1) := (Nat.mul_assoc _ _ _).symm
    _ ≤ 2 ^ k * 2 ^ k :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) Nat.lt_two_pow_self
    _ = r := by rw [← Nat.pow_add, rForm, Nat.two_mul]

private theorem repeated_entropy (counts : List Nat) (live : 0 < counts.sum)
    (r : Nat) (repeatedLive : 0 < (counts.map (r * ·)).sum) :
    Equiv (ProbabilityVector.ofCounts (counts.map (r * ·)) _ repeatedLive rfl).entropy
      (ProbabilityVector.ofCounts counts counts.sum live rfl).entropy := by
  apply ProbabilityVector.entropy_congr
  change ProbabilityVector.SameMasses
    (((counts.map (r * ·)).map fun count => ⟨count, (counts.map (r * ·)).sum, repeatedLive⟩))
    (counts.map fun count => ⟨count, counts.sum, live⟩)
  rw [List.map_map]
  apply ProbabilityVector.sameMasses_map
  intro _ _
  simp only [QProb.Equiv, Function.comp_apply, repeated_sum]
  ac_rfl

/-- One repetition count works for every supported histogram whose number of
labels and total fit the given envelope. This lets several rates be compared
at the same repetition, preserving the exact finite grouped-record identity. -/
theorem recordedRate_approximate (counts envelope : List Nat) (live : 0 < counts.sum)
    (lengthBound : counts.length ≤ envelope.length) (totalBound : counts.sum ≤ envelope.sum)
    (precision : Nat) (positive : 0 < precision) :
    let r := descriptionRepetitions envelope precision
    let rate := recordedRate (counts.map (r * ·))
    let entropy := (ProbabilityVector.ofCounts counts counts.sum live rfl).entropy
    LE rate entropy ∧ LE entropy (add rate (ofSignedRatio ⟨1, precision, positive⟩)) := by
  let r := descriptionRepetitions envelope precision
  let repeated := counts.map (r * ·)
  let n := repeated.sum
  have nEq : n = r * counts.sum := repeated_sum counts r
  have rLive : 0 < r := Nat.pow_pos (by decide)
  have nLive : 0 < n := by rw [nEq]; exact Nat.mul_pos rLive live
  have total : n ≤ r * envelope.sum := by rw [nEq]; exact Nat.mul_le_mul_left _ totalBound
  have width :
      precision * (1 + counts.length * ((n + 1).log2 + 1)) ≤ n := by
    have logBound : (n + 1).log2 ≤ (r * envelope.sum + 1).log2 :=
      (Nat.le_log2 (Nat.succ_ne_zero _)).mpr
        (Nat.le_trans (Nat.log2_self_le (Nat.succ_ne_zero _)) (Nat.succ_le_succ total))
    have shape := Nat.add_le_add_left
      (Nat.mul_le_mul lengthBound (Nat.succ_le_succ logBound)) 1
    calc
      _ ≤ precision * (1 + envelope.length * ((r * envelope.sum + 1).log2 + 1)) :=
        Nat.mul_le_mul_left _ shape
      _ ≤ r := repetition_width envelope precision
      _ ≤ n := by rw [nEq]; simpa only [Nat.mul_one] using Nat.mul_le_mul_left r live
  let rate := recordedRate repeated
  let entropy := (ProbabilityVector.ofCounts repeated n nLive rfl).entropy
  let lower := (histogramMultiplicity repeated).log2
  let error := 1 + counts.length * ((n + 1).log2 + 1)
  have wallis := (finite_wallis repeated nLive).1
  change LE zero (sub entropy (divideNat (recordedInformation repeated) repeated.sum nLive)) at wallis
  rw [← recordedRate_of_live repeated nLive] at wallis
  have low : LE rate entropy := (zero_le_sub_iff _ _).mp wallis
  have approx := (recordDescription_entropy_bounds repeated nLive).2
  have high : LE entropy (bits (lower + error) n nLive) := by
    simpa only [lower, error, n, repeated, List.length_map, Nat.add_assoc] using approx
  have split : Equiv (bits (lower + error) n nLive) (add (bits lower n nLive) (bits error n nLive)) := by
    apply equiv_symm
    refine equiv_trans (ofSignedRatio_add _ _) (ofSignedRatio_congr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.add, Int.natCast_add, Int.natCast_mul, Int.add_mul]
    ac_rfl
  have narrow : LE (bits error n nLive) (bits 1 precision positive) := by
    apply (ofSignedRatio_le_iff _ _).mpr
    change (↑error : Int) * ↑precision ≤ 1 * ↑n
    rw [Int.one_mul, Int.mul_comm, ← Int.natCast_mul]
    exact Int.ofNat_le.mpr width
  have close := le_trans ((le_congr (equiv_refl _) split).mp high)
    (add_le_add (recordedRate_binary_bracket repeated nLive).1 narrow)
  have same := repeated_entropy counts live r nLive
  exact ⟨(le_congr (equiv_refl _) same).mp low, (le_congr same (equiv_refl _)).mp close⟩

/-- Every positive reciprocal error has a finite rational enclosure for
the original law, obtained solely by counting a longer record with the
same proportions. The integer width inequality is `width / n ≤ 1 / precision`. -/
theorem recordDescription_refine (counts : List Nat) (live : 0 < counts.sum) (precision : Nat) :
    let r := descriptionRepetitions counts precision
    let repeated := counts.map (r * ·)
    let n := repeated.sum
    ∃ nLive : 0 < n,
      let lower := (histogramMultiplicity repeated).log2
      let width := 1 + counts.length * ((n + 1).log2 + 1)
      let entropy := (ProbabilityVector.ofCounts counts counts.sum live rfl).entropy
      LE (bits lower n nLive) entropy ∧ LE entropy (bits (lower + width) n nLive) ∧
        precision * width ≤ n := by
  let r := descriptionRepetitions counts precision
  let repeated := counts.map (r * ·)
  have total : repeated.sum = r * counts.sum := repeated_sum counts r
  have liveR : 0 < r := Nat.pow_pos (by decide)
  have liveN : 0 < repeated.sum := total.symm ▸ Nat.mul_pos liveR live
  have same := repeated_entropy counts live r liveN
  obtain ⟨low, high⟩ := recordDescription_entropy_bounds repeated liveN
  refine ⟨liveN, (le_congr (equiv_refl _) same).mp low, ?_, ?_⟩
  · have size : repeated.length = counts.length := List.length_map _
    simpa only [size, Nat.add_assoc] using (le_congr same (equiv_refl _)).mp high
  · rw [total]
    exact Nat.le_trans (repetition_width counts precision)
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left r live)

end Thesis.Probability.Distros
