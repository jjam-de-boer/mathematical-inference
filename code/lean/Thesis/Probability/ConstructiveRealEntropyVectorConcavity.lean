import Thesis.Probability.ConstructiveRealEntropyStrongConcavityClosed

/-!
# Summing the quantitative entropy gap over a finite vector

Finite-list order and linearity lemmas collect the scalar midpoint bounds
into one entropy inequality with the sum of squared coordinate differences.
Every coordinate lies in [0,1], including its zero boundary, but the list
need not be normalized. Applications to feasible probability laws must
separately retain their normalization and original constraint rows.
List membership also bounds one nonnegative summand by the full sum,
without deciding equality between analytic values or selecting an occurrence.
-/

namespace Thesis.Probability.ConstructiveReal

/-- Finite sums respect pointwise closed order. -/
theorem listSum_map_mono (values : List A) (first second : A → ConstructiveReal)
    (compared : ∀ value ∈ values, LE (first value) (second value)) :
    LE (listSum (values.map first)) (listSum (values.map second)) := by
  induction values with
  | nil => exact le_refl zero
  | cons value rest ih =>
      exact add_le_add (compared value (List.mem_cons_self ..))
        (ih (fun other member => compared other (List.mem_cons_of_mem _ member)))

theorem listSum_map_add (values : List A) (first second : A → ConstructiveReal) :
    Equiv (listSum (values.map (fun value => add (first value) (second value))))
      (add (listSum (values.map first)) (listSum (values.map second))) := by
  induction values with
  | nil => exact equiv_symm (zero_add zero)
  | cons value rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (add_four _ _ _ _)

/-- An individual nonnegative summand is bounded by the full finite sum.
Membership is in the declared list, so repeated values do not require a
choice of occurrence or a comparison of analytic values. -/
theorem le_listSum_of_mem (values : List ConstructiveReal) (nonnegative : ∀ value ∈ values, LE zero value)
    (value : ConstructiveReal) (member : value ∈ values) : LE value (listSum values) := by
  induction values with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest ih =>
      have restPositive := listSum_nonnegative rest (fun other listed => nonnegative other (List.mem_cons_of_mem _ listed))
      rcases List.mem_cons.mp member with rfl | later
      · exact (le_congr (add_zero value) (equiv_refl _)).mp (add_le_add (le_refl value) restPositive)
      · exact (le_congr (zero_add value) (equiv_refl _)).mp
          (add_le_add (nonnegative first (List.mem_cons_self ..))
            (ih (fun other listed => nonnegative other (List.mem_cons_of_mem _ listed)) later))

/-- The scalar quantitative entropy gap adds over every finite vector,
including zero coordinates. Normalization is unnecessary for this analytic
inequality; feasible-law applications separately supply their original rows. -/
theorem realEntropySum_strong_midpoint (values : List A) (first second : A → UnitIntervalValue) :
    LE (add (mul (add (realEntropySum (values.map first)) (realEntropySum (values.map second)))
        (ofSignedRatio ⟨1, 2, by decide⟩))
      (mul (listSum (values.map (fun value => mul (sub (first value).value (second value).value)
        (sub (first value).value (second value).value)))) (ofSignedRatio ⟨1, 8, by decide⟩)))
      (realEntropySum (values.map (fun value => (first value).midpoint (second value)))) := by
  simp only [realEntropySum, List.map_map]
  let half := ofSignedRatio (⟨1, 2, by decide⟩ : SignedRatio)
  let eighth := ofSignedRatio (⟨1, 8, by decide⟩ : SignedRatio)
  let average := fun value => mul (add (first value).entropy (second value).entropy) half
  let gap := fun value => mul (sub (first value).value (second value).value) (sub (first value).value (second value).value)
  have terms := listSum_map_mono values (fun value => add (average value) (mul (gap value) eighth))
    (fun value => ((first value).midpoint (second value)).entropy)
    (fun value _ => (first value).entropy_strong_midpoint (second value))
  have collectAverage : Equiv (listSum (values.map average))
      (mul (add (realEntropySum (values.map first)) (realEntropySum (values.map second))) half) := by
    simp only [realEntropySum, List.map_map]
    have distributed := listSum_mul (values.map (fun value => add (first value).entropy (second value).entropy)) half
    simp only [List.map_map] at distributed
    exact equiv_trans (equiv_symm distributed)
      (mul_congr (listSum_map_add values _ _) (equiv_refl _))
  have collectGap : Equiv (listSum (values.map (fun value => mul (gap value) eighth)))
      (mul (listSum (values.map gap)) eighth) :=
    equiv_symm (by simpa only [List.map_map] using listSum_mul (values.map gap) eighth)
  have collected := equiv_trans
    (listSum_map_add values average (fun value => mul (gap value) eighth))
    (add_congr collectAverage collectGap)
  simpa only [realEntropySum, List.map_map] using (le_congr collected (equiv_refl _)).mp terms

private theorem listSum_constant (xs : List A) (v : ConstructiveReal) :
    Equiv (listSum (xs.map (fun _ => v))) (scaleNat xs.length v) := by
  induction xs with
  | nil => exact equiv_refl _
  | cons _ rest ih => exact equiv_trans (add_congr (equiv_refl v) ih) (add_comm _ _)

private theorem listSum_weighted (xs : List A) (weight : A → ConstructiveReal) (a : ConstructiveReal) :
    Equiv (listSum (xs.map (fun x => mul (weight x) a))) (mul (listSum (xs.map weight)) a) := by
  have sum := listSum_mul (xs.map weight) a
  simpa only [List.map_map,Function.comp_def] using equiv_symm sum

private theorem weighted_entropy_chord_sum (xs : List A) (weight : A → ConstructiveReal)
    (hx hy : ConstructiveReal) (normalized : Equiv (listSum (xs.map weight)) one)
    (nonempty : 0 < xs.length) :
    Equiv (listSum (xs.map (fun z => add (mul (sub one (weight z)) hx) (mul (weight z) hy))))
      (add (scaleNat (xs.length-1) hx) hy) := by
  let linear := sub hy hx
  have point (t : ConstructiveReal) : Equiv (add (mul (sub one t) hx) (mul t hy)) (add hx (mul t linear)) := by
    let Expr := RationalPolynomial.Expression 3
    let X : Expr := .coordinate 0
    let Y : Expr := .coordinate 1
    let T : Expr := .coordinate 2
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.mul (.sub (.constant ⟨1,1,by decide⟩) T) X) (.mul T Y)) (.add X (.mul T (.sub Y X)))
      (by decide +kernel) (fun i => match i.val with | 0 => hx | 1 => hy | _ => t)
  have terms := listSum_map_congr xs _ (fun z => add hx (mul (weight z) linear)) (fun z _ => point (weight z))
  refine equiv_trans terms (equiv_trans (listSum_map_add xs _ _) ?_)
  refine equiv_trans (add_congr (listSum_constant xs hx)
    (equiv_trans (listSum_weighted xs weight linear)
      (equiv_trans (mul_congr normalized (equiv_refl _)) (one_mul _)))) ?_
  have step : xs.length = xs.length-1+1 := by omega
  have unfolded : Equiv (scaleNat xs.length hx) (add (scaleNat (xs.length-1) hx) hx) := by
    conv => lhs; rw [step]
    exact equiv_refl _
  have cancel : Equiv (add hx (sub hy hx)) hy := by
    change Equiv (add hx (add hy (neg hx))) hy
    refine equiv_trans (equiv_symm (add_assoc _ _ _)) ?_
    refine equiv_trans (add_congr (add_comm _ _) (equiv_refl _)) ?_
    refine equiv_trans (add_assoc _ _ _) ?_
    exact equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _)
  exact equiv_trans (add_congr unfolded (equiv_refl _))
    (equiv_trans (add_assoc _ _ _) (add_congr (equiv_refl _) cancel))

/-- If rejection is apportioned by normalized shares across equal
accepted cells, their entropy exceeds the entropy of concentrating
the whole rejection at a single cell. The explicit residual is
`(y-x)^2 (1 - ∑ tᵢ²)/2` bits, retained here as a sum of the
nonnegative chord gaps. This compares exact entropies, so it remains
useful for transfer terms of degree higher than three. -/
theorem entropy_uniform_rejection_concentration (xs : List A) (nonempty : 0 < xs.length)
    (weight : A → UnitIntervalValue) (x y : ConstructiveReal) (lower : PositiveRatio)
    (insideX : entropyPositiveDomain lower x) (insideY : entropyPositiveDomain lower y)
    (normalized : Equiv (listSum (xs.map (fun z => (weight z).value))) one)
    (above : ∀ z, LE x (entropyChordPoint x y (weight z).value))
    (below : ∀ z, LE (entropyChordPoint x y (weight z).value) y) :
    let hx := x.realEntropyTerm (entropyPositiveNonnegative lower x insideX) insideX.2
    let hy := y.realEntropyTerm (entropyPositiveNonnegative lower y insideY) insideY.2
    let m := fun z => entropyChordPoint x y (weight z).value
    let inside := fun z => (show entropyPositiveDomain lower (m z) from
      ⟨le_trans insideX.1 (above z),le_trans (below z) insideY.2⟩)
    let gap := fun z => mul (mul (sub one (weight z).value) (weight z).value)
      (mul (mul (sub y x) (sub y x)) (ofSignedRatio ⟨1,2,by decide⟩))
    LE (add (add (scaleNat (xs.length-1) hx) hy) (listSum (xs.map gap)))
      (listSum (xs.map (fun z => (m z).realEntropyTerm (entropyPositiveNonnegative lower (m z) (inside z)) (inside z).2))) := by
  intro hx hy m inside gap
  let interpolation := fun z => add (mul (sub one (weight z).value) hx) (mul (weight z).value hy)
  have compared := listSum_map_mono xs (fun z => add (interpolation z) (gap z)) _
    (fun z _ => realEntropyTerm_strong_chord x y (weight z).value lower insideX insideY
      (weight z).nonnegative (weight z).bounded (above z) (below z))
  have split := listSum_map_add xs interpolation gap
  have concentrated := weighted_entropy_chord_sum xs (fun z => (weight z).value) hx hy normalized nonempty
  exact (le_congr (equiv_trans split (add_congr concentrated (equiv_refl _))) (equiv_refl _)).mp compared

end Thesis.Probability.ConstructiveReal
