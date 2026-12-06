import Thesis.Probability.Distros.SharedSeedBinaryEntropy
import Thesis.Probability.FiniteProductSupportLaw

/-!
A single bit flip changes the Hamming count by one. This simple geometry
is what forces each always-accepted product component to be deterministic.
A swap, in contrast, stays on the slice and lets the zero-cost theorem
compare the odds of any two coordinates.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord

local instance sliceWordDecEq (n : Nat) : DecidableEq (Word n) :=
  FiniteProduct.assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

def flipAt (chosen : Fin n) (word : Word n) : Word n :=
  fun i => if i = chosen then !word i else word i

@[simp] theorem flipAt_here (chosen : Fin n) (word : Word n) :
    flipAt chosen word chosen = !word chosen := by simp [flipAt]

theorem flipAt_else (chosen i : Fin n) (word : Word n) (different : i ≠ chosen) :
    flipAt chosen word i = word i := by simp [flipAt, different]

def bitTally (bit : Bool) : Nat := if bit then 1 else 0

/-- Count a flip by removing the old bit and adding the new one. The
identity uses only addition on naturals, including for all-zero words. -/
theorem trueCount_flip (n : Nat) (chosen : Fin n) (word : Word n) :
    trueCount n (flipAt chosen word) + bitTally (word chosen) =
      trueCount n word + bitTally (!word chosen) := by
  induction n with
  | zero => exact Fin.elim0 chosen
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) chosen
    · have unchanged : (fun i : Fin n => flipAt (Fin.last n) word i.castSucc) =
          fun i : Fin n => word i.castSucc := by
        funext i
        exact flipAt_else _ _ _ (Fin.ne_of_lt (Fin.castSucc_lt_last i))
      change trueCount n (fun i : Fin n => flipAt (Fin.last n) word i.castSucc) +
          bitTally (flipAt (Fin.last n) word (Fin.last n)) + bitTally (word (Fin.last n)) =
        trueCount n (fun i : Fin n => word i.castSucc) +
          bitTally (word (Fin.last n)) + bitTally (!word (Fin.last n))
      rw [unchanged, flipAt_here]
      omega
    · let initialWord := fun j : Fin n => word j.castSucc
      have inside : (fun j : Fin n => flipAt i.castSucc word j.castSucc) = flipAt i initialWord := by
        funext j
        simp only [flipAt, Fin.castSucc_inj, initialWord]
      have last : flipAt i.castSucc word (Fin.last n) = word (Fin.last n) :=
        flipAt_else _ _ _ (Ne.symm (Fin.ne_of_lt (Fin.castSucc_lt_last i)))
      change trueCount n (fun j : Fin n => flipAt i.castSucc word j.castSucc) +
          bitTally (flipAt i.castSucc word (Fin.last n)) + bitTally (word i.castSucc) =
        trueCount n initialWord + bitTally (word (Fin.last n)) + bitTally (!word i.castSucc)
      rw [inside, last]
      have changed := ih i initialWord
      change trueCount n (flipAt i initialWord) + bitTally (word i.castSucc) =
        trueCount n initialWord + bitTally (!word i.castSucc) at changed
      omega

theorem flipAt_excluded (chosen : Fin n) (word : Word n) (k : Fin (n + 1))
    (inside : sliceEvent n k word = true) : sliceEvent n k (flipAt chosen word) = false := by
  apply Bool.eq_false_iff.mpr
  intro included
  have first : trueCount n word = k.val := congrArg Fin.val (of_decide_eq_true inside)
  have second : trueCount n (flipAt chosen word) = k.val := congrArg Fin.val (of_decide_eq_true included)
  have countChange := trueCount_flip n chosen word
  rw [first, second] at countChange
  cases bit : word chosen <;>
    simp only [bitTally, bit, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      if_false, if_true] at countChange <;> omega

/-- A swap may be implemented by two flips when its bits differ. -/
def swapAt (i j : Fin n) (word : Word n) : Word n :=
  if word i = word j then word else flipAt j (flipAt i word)

theorem swapAt_first (i j : Fin n) (word : Word n) (different : i ≠ j) :
    swapAt i j word i = word j := by
  by_cases same : word i = word j
  · simpa only [swapAt, if_pos same] using same
  · rw [swapAt, if_neg same, flipAt_else _ _ _ different, flipAt_here]
    cases a : word i <;> cases b : word j <;> simp_all

theorem swapAt_second (i j : Fin n) (word : Word n) (different : i ≠ j) :
    swapAt i j word j = word i := by
  by_cases same : word i = word j
  · simpa only [swapAt, if_pos same] using same.symm
  · rw [swapAt, if_neg same, flipAt_here, flipAt_else _ _ _ (Ne.symm different)]
    cases a : word i <;> cases b : word j <;> simp_all

theorem swapAt_else (i j t : Fin n) (word : Word n) (first : t ≠ i) (second : t ≠ j) :
    swapAt i j word t = word t := by
  by_cases same : word i = word j
  · simp only [swapAt, if_pos same]
  · rw [swapAt, if_neg same, flipAt_else _ _ _ second, flipAt_else _ _ _ first]

theorem trueCount_swap (i j : Fin n) (word : Word n) :
    trueCount n (swapAt i j word) = trueCount n word := by
  by_cases same : word i = word j
  · simp only [swapAt, if_pos same]
  · have different : i ≠ j := fun equal => same (congrArg word equal)
    have first := trueCount_flip n i word
    have second := trueCount_flip n j (flipAt i word)
    rw [flipAt_else _ _ _ (Ne.symm different)] at second
    rw [swapAt, if_neg same]
    cases a : word i <;> cases b : word j
    · exact False.elim (same (a.trans b.symm))
    · simp [bitTally, a, b] at first second
      omega
    · simp [bitTally, a, b] at first second
      omega
    · exact False.elim (same (a.trans b.symm))

theorem swapAt_preserves_slice (i j : Fin n) (word : Word n) (k : Fin (n + 1)) :
    sliceEvent n k (swapAt i j word) = sliceEvent n k word := by
  have count : ExchangeableCountEntropy.count n (swapAt i j word) =
      ExchangeableCountEntropy.count n word := Fin.ext (trueCount_swap i j word)
  simp only [sliceEvent, count]

private theorem trueCount_const (word : Word n) (bit : Bool) (constant : ∀ i, word i = bit) :
    trueCount n word = if bit then n else 0 := by
  induction n with
  | zero => cases bit <;> rfl
  | succ n ih =>
    have prev := ih (fun i : Fin n => word i.castSucc) (fun i => constant i.castSucc)
    change trueCount n (fun i : Fin n => word i.castSucc) + bitTally (word (Fin.last n)) = _
    rw [prev, constant]
    cases bit <;> rfl

/-- Every pair of positions can be placed in opposite states on an
interior slice. Start with any word on the slice and use at most two
swaps. This avoids a choice principle for filling the other bits. -/
theorem slice_has_pair (k : Fin (n + 1)) (positive : 0 < k.val) (interior : k.val < n)
    (i j : Fin n) (different : i ≠ j) :
    ∃ word : Word n, word ∈ (sliceGrid n k).cells ∧ word i = true ∧ word j = false := by
  have active (word : Word n) (included : word ∈ (sliceGrid n k).cells) :
      ∃ source : Fin n, word source = true := by
    have count : trueCount n word = k.val :=
      congrArg Fin.val (of_decide_eq_true ((mem_sliceGrid word k).mp included))
    by_cases found : ∃ source : Fin n, word source = true
    · exact found
    · have zero := trueCount_const word false (fun t => Bool.eq_false_iff.mpr
        (fun yes => found ⟨t, yes⟩))
      simp only [Bool.false_eq_true, if_false] at zero
      omega
  have inactive (word : Word n) (included : word ∈ (sliceGrid n k).cells) :
      ∃ source : Fin n, word source = false := by
    have count : trueCount n word = k.val :=
      congrArg Fin.val (of_decide_eq_true ((mem_sliceGrid word k).mp included))
    by_cases found : ∃ source : Fin n, word source = false
    · exact found
    · have full := trueCount_const word true (fun t => by
        cases value : word t
        · exact False.elim (found ⟨t, value⟩)
        · rfl)
      simp only [if_true] at full
      omega
  let original := (sliceGrid n k).cells.head (List.ne_nil_of_length_pos (sliceGrid_positive n k))
  have contains : original ∈ (sliceGrid n k).cells := List.head_mem _
  obtain ⟨one, bit⟩ := active original contains
  let withOne := swapAt i one original
  have withOneListed : withOne ∈ (sliceGrid n k).cells := by
    apply (mem_sliceGrid _ k).mpr
    change sliceEvent n k (swapAt i one original) = true
    rw [swapAt_preserves_slice]
    exact (mem_sliceGrid _ k).mp contains
  have yes : withOne i = true := by
    by_cases same : i = one
    · subst one
      simpa only [withOne, swapAt, if_pos rfl] using bit
    · exact (swapAt_first i one original same).trans bit
  obtain ⟨zero, off⟩ := inactive withOne withOneListed
  have away : i ≠ zero := by
    intro same
    have impossible := yes.symm.trans (same ▸ off)
    cases impossible
  let result := swapAt j zero withOne
  refine ⟨result, (mem_sliceGrid _ k).mpr ?_, (swapAt_else j zero i withOne different away).trans yes, ?_⟩
  · change sliceEvent n k (swapAt j zero withOne) = true
    rw [swapAt_preserves_slice]
    exact (mem_sliceGrid _ k).mp withOneListed
  · by_cases same : j = zero
    · subst zero
      simpa only [result, swapAt, if_pos rfl] using off
    · exact (swapAt_first j zero withOne same).trans off

/-- A conditional product word has positive mass exactly when each of
its local bits does. This remains true for empty products. -/
theorem Protocol.component_word_positive [DecidableEq Z] (model : Protocol Z n)
    (z : Z) (word : Word n) :
    (model.component z).EventPositive (singletonEvent word) ↔
      ∀ i, 0 < ((bitLaw (model.chance z i) (model.bounded z i)).pmf (word i)).num :=
  (QProb.equiv_num_pos_iff (model.component_word z word)).trans
    (FiniteProduct.qProduct_num_pos_iff n _)

end Thesis.Probability.Distros.SharedSeedAcceptance
