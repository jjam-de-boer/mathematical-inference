import Thesis.Probability.Distros.RationalUniformImage
import Thesis.Probability.Distros.RationalLinearFibres
import Thesis.Probability.Distros.RationalSimplex

/-!
# A finite original-law test set for a closed joint relation

One maximizer of the old part of each row suffices. Target coordinates
are fixed while these witnesses are selected. Thus a single list works
for all candidate targets and can be compressed by finite Helly.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio

def LinearlyBounded (baseline : List (Inequality n)) : Prop :=
  ∀ c : Fin n → Int, ∃ limit, ∀ point, Satisfies baseline point → LE (dot n c point) limit

private theorem le_maximum (values : List Int) (value : Int) (listed : value ∈ values) :
    value ≤ values.foldr max 0 := by
  induction values with
  | nil => exact False.elim (List.not_mem_nil listed)
  | cons first later ih =>
    rcases List.mem_cons.mp listed with rfl | inTail
    · change value ≤ max value (List.foldr max 0 later)
      omega
    · have inner := ih inTail
      change value ≤ max first (List.foldr max 0 later)
      omega

private theorem dot_le_coefficients (n : Nat) (c d : Fin n → Int) (x : Fin n → SignedRatio)
    (le : ∀ i, c i ≤ d i) (nonnegative : ∀ i, Nonnegative (x i)) :
    LE (dot n c x) (dot n d x) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih =>
    apply add_le_add _ (ih _ _ _ (fun i => le i.castSucc) (fun i => nonnegative i.castSucc))
    let i := Fin.last n
    have base : LE (⟨c i, 1, by decide⟩ : SignedRatio) ⟨d i, 1, by decide⟩ :=
      (le_iff_cross _ _).mpr (by simpa only [Int.natCast_one, Int.mul_one] using le i)
    exact (le_congr (mul_comm _ _) (mul_comm _ _)).mpr (mul_le_mul_nonnegative (nonnegative i) base)

/-- Every closed subset of a probability simplex is bounded for each
linear response, including responses with negative coefficients. -/
theorem linearlyBounded_of_simplex (rows : List (Inequality n))
    (simplex : ∀ point, Satisfies rows point → Simplex point) : LinearlyBounded rows := by
  intro coefficients
  let cap := ((List.finRange n).map coefficients).foldr max 0
  refine ⟨scaleInt cap one, fun point fits => ?_⟩
  have bounded : ∀ i, coefficients i ≤ cap := fun i =>
    le_maximum _ _ (List.mem_map_of_mem (List.mem_finRange i))
  have scaled := dot_scale_coefficients n cap (fun _ => 1) point
  have capEquals : Equiv (dot n (fun _ => cap) point) (scaleInt cap one) :=
    equiv_trans (by simpa only [Int.mul_one] using scaled) (scaleInt_congr cap (simplex point fits).2)
  exact (le_congr (equiv_refl _) capEquals).mp
    (dot_le_coefficients n coefficients (fun _ => cap) point bounded (simplex point fits).1)

abbrev FittedPoint (rows : List (Inequality n)) := {point : Fin n → SignedRatio // Satisfies rows point}

structure UniformWitnesses (baseline : List (Inequality old))
    (jointRows : List (Inequality (old + targetCount))) where
  points : List (FittedPoint baseline)
  covers : ∀ target : Fin targetCount → SignedRatio,
    (∀ point ∈ points, Satisfies jointRows (Fin.addCases point.val target)) →
    ∀ point, Satisfies baseline point → Satisfies jointRows (Fin.addCases point target)

private theorem guard_monotone (row : Inequality (old + targetCount))
    (first last : Fin old → SignedRatio) (target : Fin targetCount → SignedRatio)
    (order : LE (dot old row.originalCoefficients first) (dot old row.originalCoefficients last))
    (fits : row.Holds (Fin.addCases last target)) :
    row.Holds (Fin.addCases first target) := by
  apply (row.fibre_iff first target).mp
  have guard := (row.fibre_iff last target).mpr fits
  unfold Inequality.Holds Inequality.fibre at guard ⊢
  apply (add_le_iff_le_sub _ _ _).mp
  apply le_trans (add_le_add (le_refl _) order)
  exact (add_le_iff_le_sub _ _ _).mpr guard

def uniformWitnesses (baseline : List (Inequality old)) (seed : FittedPoint baseline)
    (bounded : LinearlyBounded baseline) :
    (jointRows : List (Inequality (old + targetCount))) → UniformWitnesses baseline jointRows
  | [] => ⟨[], fun _ _ _ _ _ listed => False.elim (List.not_mem_nil listed)⟩
  | row :: rest =>
    match maximizeDot baseline row.originalCoefficients seed.val seed.property with
    | .unbounded beyond => False.elim (by
      obtain ⟨limit, all⟩ := bounded row.originalCoefficients
      let counter := beyond limit
      exact counter.property.2 (all counter.val counter.property.1))
    | .attained maximum point fits equal upper =>
      let later := uniformWitnesses baseline seed bounded rest
      ⟨⟨point, fits⟩ :: later.points, fun target known p valid requirement listed => by
        rcases List.mem_cons.mp listed with rfl | inTail
        · refine guard_monotone requirement p point target ?_
            (known _ (List.mem_cons_self ..) requirement (List.mem_cons_self ..))
          exact (le_congr (equiv_refl _) equal).mpr (upper p valid)
        · exact later.covers target (fun sample present bound member =>
            known sample (List.mem_cons_of_mem _ present) bound (List.mem_cons_of_mem _ member))
            p valid requirement inTail⟩

end Thesis.Probability.Distros.RationalLinear
