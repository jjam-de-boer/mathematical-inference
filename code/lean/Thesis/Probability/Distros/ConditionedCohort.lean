import Thesis.Probability.Distros.FiniteWallis
import Thesis.Probability.Distros.DepletingConsistency
import Thesis.Probability.Distros.DepletingWord

/-!
# Predicting part of a cohort after learning its histogram

The reference draws independently. Conditional on the exact histogram,
all words with those counts have equal weight, even for a nonuniform
reference. An ordered prefix therefore uses the depleting urn with the
empirical stocks. These results concern draws within the observed cohort.
-/

namespace Thesis.Probability.Distros

open Combinatorics FiniteProbRecord

/-- This report reveals the whole histogram and no order information. -/
def hasHistogram (counts : List Nat) : Event (List Nat) :=
  fun word => singletonEvent counts (colourCounts counts.length word)

private theorem stock_sum (counts stocks : List Nat) (within : depletingCountsWithin counts stocks) :
    counts.sum ≤ stocks.sum ∧ (counts.sum = stocks.sum → counts = stocks) := by
  induction counts generalizing stocks with
  | nil =>
      cases stocks with
      | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
      | cons stock stocks => exact False.elim within
  | cons count counts ih =>
      cases stocks with
      | nil => exact False.elim within
      | cons stock stocks =>
          obtain ⟨head, tail⟩ := within
          obtain ⟨order, same⟩ := ih stocks tail
          refine ⟨Nat.add_le_add head order, fun equal => ?_⟩
          simp only [List.sum_cons] at equal
          have headEq : count = stock := by omega
          have tailEq : counts.sum = stocks.sum := by omega
          rw [headEq, same tailEq]

private theorem weighted_mass_constant {A : Type u} (atoms : List (A × Nat))
    (event : Event A) (weight : A → Nat) (factor : Nat)
    (constant : ∀ atom ∈ atoms, event atom.1 = true → weight atom.1 = factor) :
    eventMass (atoms.map (fun atom => (atom.1, atom.2 * weight atom.1))) event =
      eventMass atoms event * factor := by
  rw [eventMass_reweight, ← natIntegral_indicator, ← natIntegral_mul]
  apply natIntegral_congr_on_support
  intro atom listed
  cases selected : event atom.1 with
  | false => simp only [Bool.false_eq_true, if_false, Nat.zero_mul]
  | true => simp only [if_true, Nat.one_mul, constant atom listed selected]

private theorem iid_histogram_mass (counts weights : List Nat) (positive : 0 < weights.sum)
    (shape : counts.length = weights.length) (event : Event (List Nat)) :
    eventMass (categoricalWordDistro weights positive counts.sum).record.atoms
      (fun word => hasHistogram counts word && event word) =
    eventMass (unitWordAtoms counts.length counts.sum) (fun word => hasHistogram counts word && event word) *
      natMonomial weights counts := by
  rw [← reinforcedUrn_zero]
  change eventMass (reinforcedUrnAtoms counts.sum weights 0) _ = _
  rw [reinforcedUrnAtoms_word_weights]
  simp only [shape]
  refine weighted_mass_constant _ _ (fun word => stepKernel 0 weights (colourCounts weights.length word)) _ ?_
  intro atom _ selected
  have sameCounts : colourCounts counts.length atom.1 = counts :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp selected).1
  change stepKernel 0 weights (colourCounts weights.length atom.1) = _
  rw [← shape, sameCounts, stepKernel_zero]

private theorem depleting_full_mass (counts : List Nat) (positive : 0 < counts.sum) (event : Event (List Nat)) :
    eventMass (multicolourDepletingAtoms counts.sum counts) event =
    eventMass (unitWordAtoms counts.length counts.sum) (fun word => hasHistogram counts word && event word) *
      orderFactorial counts := by
  rw [multicolourDepletingAtoms_word_weights, eventMass_reweight _
    (fun word => jointFalling (colourCounts counts.length word) counts) event,
    ← natIntegral_indicator, ← natIntegral_mul]
  apply natIntegral_congr_on_support
  intro atom listed
  let observed := colourCounts counts.length atom.1
  by_cases same : observed = counts
  · have hit : hasHistogram counts atom.1 = true := decide_eq_true same
    have exactWeight : jointFalling observed counts = orderFactorial counts := by rw [same, jointFalling_self]
    change (if event atom.1 then jointFalling observed counts else 0) = _
    rw [hit, Bool.true_and, exactWeight]
    cases event atom.1 <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.zero_mul, Nat.one_mul]
  · have miss : hasHistogram counts atom.1 = false := decide_eq_false same
    have zeroWeight : jointFalling observed counts = 0 := by
      by_cases live : 0 < jointFalling observed counts
      · have shape := unitWordAtoms_count_sum counts.sum counts.length (list_length_positive_of_sum counts positive)
          atom listed
        exact False.elim (same ((stock_sum observed counts (jointFalling_positive_within _ _ live)).2 shape))
      · exact Nat.eq_zero_of_not_pos live
    change (if event atom.1 then jointFalling observed counts else 0) = _
    rw [miss, Bool.false_and, zeroWeight]
    cases event atom.1 <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.zero_mul]

/-- Conditioning independent draws on a supported exact histogram gives
the entire ordered law of sampling without replacement from that histogram. -/
theorem condition_exact_histogram (counts weights : List Nat) (countsPositive : 0 < counts.sum)
    (weightsPositive : 0 < weights.sum) (shape : counts.length = weights.length)
    (live : (categoricalWordDistro weights weightsPositive counts.sum).record.EventPositive (hasHistogram counts)) :
    ((categoricalWordDistro weights weightsPositive counts.sum).conditionOn (hasHistogram counts) live).SameLaw
      (multicolourDepletingDistro counts.sum counts (Nat.le_refl _)) := by
  intro event
  let iid := categoricalWordDistro weights weightsPositive counts.sum
  have wordFull : eventMass iid.record.atoms (hasHistogram counts) =
      eventMass (unitWordAtoms counts.length counts.sum) (hasHistogram counts) * natMonomial weights counts := by
    simpa only [topEvent, Bool.and_true] using iid_histogram_mass counts weights weightsPositive shape topEvent
  have depletingFull : fallingFactorial counts.sum counts.sum =
      eventMass (unitWordAtoms counts.length counts.sum) (hasHistogram counts) * orderFactorial counts := by
    simpa only [topEvent, Bool.and_true, eventMass_top, multicolourDepletingAtoms_totalMass] using
      depleting_full_mass counts countsPositive topEvent
  change eventMass (iid.record.atoms.filter fun atom => hasHistogram counts atom.1) event *
      (multicolourDepletingDistro counts.sum counts (Nat.le_refl _)).record.den =
    eventMass (multicolourDepletingAtoms counts.sum counts) event * eventMass iid.record.atoms (hasHistogram counts)
  rw [eventMass_filter_event, multicolourDepleting_den, depletingFull, wordFull,
    iid_histogram_mass counts weights weightsPositive shape, depleting_full_mass counts countsPositive]
  ac_rfl

/-- Once an admissible histogram is learned, the first block follows
exactly its depleting law at the requested horizon. -/
theorem condition_exact_histogram_prefix (counts weights : List Nat) (countsPositive : 0 < counts.sum)
    (weightsPositive : 0 < weights.sum) (shape : counts.length = weights.length)
    (live : (categoricalWordDistro weights weightsPositive counts.sum).record.EventPositive (hasHistogram counts))
    (draws : Nat) (within : draws ≤ counts.sum) :
    (((categoricalWordDistro weights weightsPositive counts.sum).conditionOn (hasHistogram counts) live).map
      (List.take draws)).SameLaw (multicolourDepletingDistro draws counts within) := by
  refine ((condition_exact_histogram counts weights countsPositive weightsPositive shape live).map (List.take draws)).trans ?_
  have split : draws + (counts.sum - draws) = counts.sum := by omega
  have sumWithin : draws + (counts.sum - draws) ≤ counts.sum := Nat.le_of_eq split
  have replay := multicolourDepleting_prefix_consistent draws (counts.sum - draws) counts sumWithin
  have same := congrArg (fun size : {n // n ≤ counts.sum} =>
    multicolourDepletingDistro size.val counts size.property)
    (Subtype.ext split : (⟨draws + (counts.sum - draws), sumWithin⟩ : {n // n ≤ counts.sum}) = ⟨counts.sum, Nat.le_refl _⟩)
  change multicolourDepletingDistro (draws + (counts.sum - draws)) counts sumWithin =
    multicolourDepletingDistro counts.sum counts (Nat.le_refl _) at same
  rw [same] at replay
  exact replay


private theorem falling_le_power (stock draws : Nat) :
    fallingFactorial stock draws ≤ stock ^ draws := by
  induction draws generalizing stock with
  | zero => exact Nat.le_refl _
  | succ draws ih =>
      rw [fallingFactorial, Nat.pow_succ]
      calc
        _ ≤ stock * (stock - 1) ^ draws := Nat.mul_le_mul_left _ (ih _)
        _ ≤ stock * stock ^ draws := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le ..) _)
        _ = _ := Nat.mul_comm ..

private theorem falling_kernel_le_monomial (counts stocks : List Nat) (shape : counts.length = stocks.length) :
    jointFalling counts stocks ≤ natMonomial stocks counts := by
  induction counts generalizing stocks with
  | nil => cases stocks with
      | nil => exact Nat.le_refl _
      | cons stock stocks => cases shape
  | cons count counts ih =>
      cases stocks with
      | nil => cases shape
      | cons stock stocks =>
          exact Nat.mul_le_mul (falling_le_power stock count) (ih stocks (Nat.succ.inj shape))

private theorem natIntegral_order {A : Type u} (atoms : List (A × Nat))
    (small large : A → Nat) (order : ∀ a, small a ≤ large a) :
    natIntegral atoms small ≤ natIntegral atoms large := by
  induction atoms with
  | nil => exact Nat.le_refl _
  | cons atom atoms ih =>
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (order atom.1)) ih

private theorem depleting_event_mass_le_iid (draws : Nat) (stocks : List Nat) (positive : 0 < stocks.sum)
    (event : Event (List Nat)) :
    eventMass (multicolourDepletingAtoms draws stocks) event ≤
      eventMass (categoricalWordDistro stocks positive draws).record.atoms event := by
  rw [← reinforcedUrn_zero, multicolourDepletingAtoms_word_weights]
  change eventMass _ _ ≤ eventMass (reinforcedUrnAtoms draws stocks 0) _
  rw [reinforcedUrnAtoms_word_weights,
    eventMass_reweight _ (fun word => jointFalling (colourCounts stocks.length word) stocks) event,
    eventMass_reweight _ (fun word => stepKernel 0 stocks (colourCounts stocks.length word)) event]
  apply natIntegral_order
  intro word
  cases event word with
  | false => simp only [Bool.false_eq_true, if_false, Nat.le_refl]
  | true =>
      simp only [if_true, stepKernel_zero]
      exact falling_kernel_le_monomial _ _ (colourCounts_length _ _)

/-- The probability of a labelled repeat in the with-replacement
experiment. The count of distinct labelled words is the falling factorial. -/
def cohortRepeatBound (draws total : Nat) (positive : 0 < total) : QProb :=
  ⟨total ^ draws - fallingFactorial total draws, total ^ draws, Nat.pow_pos positive⟩

/-- On every prefix event, the depleting prediction and independent
sampling from its stock proportions differ by at most the labelled repeat
probability. The proof compares unnormalized word masses and their
complements, so it remains valid on alphabets with null colours. -/
theorem depleting_iid_event_error (draws : Nat) (stocks : List Nat) (positive : 0 < stocks.sum)
    (within : draws ≤ stocks.sum) (event : Event (List Nat)) :
    let without := (multicolourDepletingDistro draws stocks within).record.probVal event
    let withReplacement := (categoricalWordDistro stocks positive draws).record.probVal event
    let error := cohortRepeatBound draws stocks.sum positive
    QProb.LE without (QProb.add withReplacement error) ∧
      QProb.LE withReplacement (QProb.add without error) := by
  let depleting := (multicolourDepletingDistro draws stocks within).record
  let iid := (categoricalWordDistro stocks positive draws).record
  let excess := iid.den - depleting.den
  let error : QProb := ⟨excess, iid.den, iid.den_pos⟩
  have denOrder : depleting.den ≤ iid.den := by
    change (multicolourDepletingDistro draws stocks within).record.den ≤
      (categoricalWordDistro stocks positive draws).record.den
    rw [multicolourDepleting_den, categoricalWord_den]
    exact falling_le_power _ _
  have denSplit : iid.den = depleting.den + excess := (Nat.add_sub_of_le denOrder).symm
  have errorEq : QProb.Equiv error (cohortRepeatBound draws stocks.sum positive) := by
    change (iid.den - depleting.den) * stocks.sum ^ draws =
      (stocks.sum ^ draws - fallingFactorial stocks.sum draws) * iid.den
    dsimp only [iid, depleting]
    rw [multicolourDepleting_den, categoricalWord_den]
  have direct (test : Event (List Nat)) :
      (depleting.probVal test).num * iid.den ≤ ((iid.probVal test).num + excess) * depleting.den := by
    let a := (depleting.probVal test).num
    let b := (iid.probVal test).num
    have order : a ≤ b := depleting_event_mass_le_iid draws stocks positive test
    have cap : a ≤ depleting.den := by
      rw [← depleting.total_mass]
      exact eventMass_le_totalMass _ _
    calc
      a * iid.den = a * depleting.den + a * excess := by rw [denSplit, Nat.mul_add]
      _ ≤ b * depleting.den + depleting.den * excess :=
        Nat.add_le_add (Nat.mul_le_mul_right _ order) (Nat.mul_le_mul_right _ cap)
      _ = (b + excess) * depleting.den := by rw [Nat.add_mul, Nat.mul_comm depleting.den excess]
  have reverse : (iid.probVal event).num * depleting.den ≤
      (depleting.probVal event).num * iid.den + excess * depleting.den := by
    have opposite := direct (fun word => !event word)
    rw [Nat.add_mul] at opposite
    have depSum : (depleting.probVal event).num + (depleting.probVal (fun word => !event word)).num =
        depleting.den := (eventMass_add_complement _ _).trans depleting.total_mass
    have iidSum : (iid.probVal event).num + (iid.probVal (fun word => !event word)).num =
        iid.den := (eventMass_add_complement _ _).trans iid.total_mass
    have d := congrArg (· * iid.den) depSum
    have i := congrArg (· * depleting.den) iidSum
    simp only [Nat.add_mul] at d i
    rw [Nat.mul_comm iid.den depleting.den] at i
    omega
  have sumI : QProb.Equiv (QProb.add (iid.probVal event) error)
      ⟨(iid.probVal event).num + excess, iid.den, iid.den_pos⟩ := by
    simp only [QProb.add, QProb.Equiv, error, FiniteProbRecord.probVal, Nat.add_mul, Nat.mul_assoc]
  have first : QProb.LE (depleting.probVal event) (QProb.add (iid.probVal event) error) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm sumI) (direct event)
  have second : QProb.LE (iid.probVal event) (QProb.add (depleting.probVal event) error) := by
    change _ * (depleting.den * iid.den) ≤
      ((depleting.probVal event).num * iid.den + excess * depleting.den) * iid.den
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right iid.den reverse
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _) errorEq) first,
    QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _) errorEq) second⟩

/-- After learning the exact histogram of a cohort, a fixed number of
its draws can be predicted by the empirical independent law with the
stated finite eventwise error. -/
theorem conditioned_prefix_iid_error (counts weights : List Nat) (countsPositive : 0 < counts.sum)
    (weightsPositive : 0 < weights.sum) (shape : counts.length = weights.length)
    (live : (categoricalWordDistro weights weightsPositive counts.sum).record.EventPositive (hasHistogram counts))
    (draws : Nat) (within : draws ≤ counts.sum) (event : Event (List Nat)) :
    let actual := ((categoricalWordDistro weights weightsPositive counts.sum).conditionOn
      (hasHistogram counts) live).record.probVal (fun word => event (word.take draws))
    let selected := (categoricalWordDistro counts countsPositive draws).record.probVal event
    let error := cohortRepeatBound draws counts.sum countsPositive
    QProb.LE actual (QProb.add selected error) ∧ QProb.LE selected (QProb.add actual error) := by
  let cohort := (categoricalWordDistro weights weightsPositive counts.sum).conditionOn (hasHistogram counts) live
  have comparable := QProb.equiv_trans (QProb.equiv_symm (cohort.map_probVal (List.take draws) event))
    ((condition_exact_histogram_prefix counts weights countsPositive weightsPositive shape live draws within) event)
  have estimate := depleting_iid_event_error draws counts countsPositive within event
  exact ⟨QProb.le_congr (QProb.equiv_symm comparable) (QProb.equiv_refl _) estimate.1,
    QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_symm comparable) (QProb.equiv_refl _)) estimate.2⟩

end Thesis.Probability.Distros
