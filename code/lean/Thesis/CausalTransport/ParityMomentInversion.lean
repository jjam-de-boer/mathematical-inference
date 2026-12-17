import Thesis.CausalTransport.CliqueParityMoments

namespace Thesis.Causality.CliqueParityMoments

open Probability FiniteProbRecord

variable {count : Nat}

/-!
# Parity moments determine the complete finite Boolean law

Summing the product of two Boolean characters over the full mask
rectangle gives (2^n) on the diagonal and zero off it. Integrating
this finite identity isolates each singleton, including null ones.
-/

private theorem characterInner (point sample : Word count) :
    letI := FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)
    ((masks count).map fun mask =>
      characterSign (selectedParity mask point) * characterSign (selectedParity mask sample)).sum =
      if sample = point then (2 : Int) ^ count else 0 := by
  letI := FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)
  let term (i : Fin count) (bit : Bool) :=
    characterSign (bit && point i) * characterSign (bit && sample i)
  have grouped :
      ((masks count).map fun mask =>
        characterSign (selectedParity mask point) * characterSign (selectedParity mask sample)).sum =
      FiniteProduct.iProduct count (fun i => ([false, true].map (term i)).sum) := by
    rw [FiniteProduct.iProduct_finite_sum count (fun _ => Bool) (fun _ => [false, true]) term]
    apply congrArg List.sum
    apply List.map_congr_left
    intro mask _
    unfold selectedParity
    rw [sign_xorOn, sign_xorOn, ← FiniteProduct.iProduct_mul]
  change _ = if sample = point then (2 : Int) ^ count else 0
  rw [grouped]
  have localSum (i : Fin count) :
      ([false, true].map (term i)).sum = if sample i = point i then 2 else 0 := by
    unfold term
    cases sample i <;> cases point i <;> rfl
  by_cases same : sample = point
  · rw [if_pos same]
    have constant (n : Nat) : FiniteProduct.iProduct n (fun _ => (2 : Int)) = 2 ^ n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [FiniteProduct.iProduct, ih, Int.pow_succ, Int.mul_comm]
    refine (FiniteProduct.iProduct_congr count _ _ (fun i => ?_)).trans (constant count)
    rw [localSum, same, if_pos rfl]
  · rw [if_neg same]
    cases found : (List.finRange count).find? (fun i => sample i != point i) with
    | none =>
      apply False.elim (same ?_)
      funext i
      have excluded := List.find?_eq_none.mp found i (List.mem_finRange i)
      cases s : sample i <;> cases p : point i <;> simp_all
    | some i =>
      have hit := List.find?_some found
      have different : sample i ≠ point i := by
        intro equal
        rw [equal] at hit
        simp at hit
      exact FiniteProduct.iProduct_eq_zero count _ i (by rw [localSum, if_neg different])

private theorem scaledIndicator (atoms : List (A × Nat)) (test : Event A) (scale : Int) :
    signedAtomMass atoms (fun value => if test value then scale else 0) =
      scale * (eventMass atoms test : Int) := by
  induction atoms with
  | nil => simp only [signedAtomMass, eventMass, List.map_nil, List.sum_nil, Int.natCast_zero, Int.mul_zero]
  | cons atom rest ih =>
    obtain ⟨value, weight⟩ := atom
    cases selected : test value <;>
      simp only [signedAtomMass, List.map_cons, List.sum_cons, eventMass, selected,
        Bool.false_eq_true, if_false, if_true, Int.mul_zero, Int.zero_add, Int.natCast_add, Int.mul_add]
    · exact ih
    · change (weight : Int) * scale + signedAtomMass rest (fun value => if test value then scale else 0) = _
      rw [ih, Int.mul_comm (weight : Int) scale]

private theorem weightedSum (law : FiniteProbRecord (Word count)) (point : Word count) :
    letI := FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)
    ((masks count).map fun mask => characterSign (selectedParity mask point) * (moment law mask).num).sum =
      (2 : Int)^count * ((law.probVal (singletonEvent point)).num : Int) := by
  letI := FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)
  let term := fun (mask sample : Word count) =>
    characterSign (selectedParity mask point) * characterSign (selectedParity mask sample)
  have linear := signedMass_listSum law (masks count) term
  change _ = _
  calc
    _ = (law.signedMass (fun sample => ((masks count).map fun mask => term mask sample).sum)) := by
      rw [linear]
      apply congrArg List.sum
      apply List.map_congr_left
      intro mask _
      exact (signedMass_mul_left law (characterSign (selectedParity mask point))
        (fun sample => characterSign (selectedParity mask sample))).symm
    _ = _ := by
      have kernel : (fun sample => ((masks count).map fun mask => term mask sample).sum) =
          fun sample => if singletonEvent point sample then (2 : Int)^count else 0 := by
        funext sample
        have inner := characterInner point sample
        change ((masks count).map fun mask => term mask sample).sum = _ at inner
        rw [inner]
        simp only [singletonEvent, decide_eq_true_eq]
      rw [kernel]
      exact scaledIndicator law.atoms (singletonEvent point) _

/-- Agreement of every parity moment forces agreement of every event. -/
theorem probVal_eq_of_moments (left right : FiniteProbRecord (Word count))
    (same : ∀ mask, SignedRatio.Equiv (moment left mask) (moment right mask))
    (event : Event (Word count)) : QProb.Equiv (left.probVal event) (right.probVal event) := by
  letI := FiniteProduct.assignmentDecidableEq count (fun _ => Bool) (fun _ => inferInstance)
  let labels := deduplicate (masks count)
  apply FiniteProbRecord.probVal_extensional_of_singletons left right labels
    (deduplicate_nodup _) (fun point => (mem_deduplicate ..).mpr (mem_masks point))
    (fun point => ?_) event
  have multiplied :
      ((masks count).map fun mask =>
        characterSign (selectedParity mask point) * (moment left mask).num).sum * (right.den : Int) =
      ((masks count).map fun mask =>
        characterSign (selectedParity mask point) * (moment right mask).num).sum * (left.den : Int) := by
    induction (masks count) with
    | nil => simp only [List.map_nil, List.sum_nil, Int.zero_mul]
    | cons mask rest ih =>
      simp only [List.map_cons, List.sum_cons, Int.add_mul, Int.mul_assoc, ih]
      rw [show (moment left mask).num * (right.den : Int) =
        (moment right mask).num * (left.den : Int) from same mask]
  rw [weightedSum left point, weightedSum right point, Int.mul_assoc, Int.mul_assoc] at multiplied
  have cancelled := Int.eq_of_mul_eq_mul_left
    (a := (2 : Int)^count) (Int.ne_of_gt (Int.pow_pos (by decide))) multiplied
  unfold QProb.Equiv
  exact Int.ofNat_inj.mp (by simpa only [Int.natCast_mul] using cancelled)

/-- Event-law preservation also preserves every signed parity moment. -/
theorem moment_congr (left right : FiniteProbRecord (Word count))
    (same : ∀ event, QProb.Equiv (left.probVal event) (right.probVal event))
    (mask : Word count) : SignedRatio.Equiv (moment left mask) (moment right mask) := by
  let test := selectedParity mask
  have positive := congrArg (fun value : Nat => (value : Int)) (same test)
  have negative := congrArg (fun value : Nat => (value : Int)) (same (fun sample => !test sample))
  change SignedRatio.Equiv
    ⟨left.signedMass (fun sample => characterSign (test sample)), left.den, left.den_pos⟩
    ⟨right.signedMass (fun sample => characterSign (test sample)), right.den, right.den_pos⟩
  simp only [SignedRatio.Equiv, signedMass_character, Int.sub_mul]
  simp only [probVal, Int.natCast_mul] at positive negative
  rw [negative, positive]

end Thesis.Causality.CliqueParityMoments
