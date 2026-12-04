import Thesis.Probability.RationalNorm
import Thesis.Probability.FiniteLinearResponse
import Thesis.Probability.Distros.ConditionalInformation

/-!
# Error in evidence-normalized rational weights

The probability of evidence can be arbitrarily small. Relative product
weights divide out the weight of a supported pivot before computing
any conditional probability. The resulting evidence sum has the pivot
coefficient as a positive lower bound. This section propagates an
absolute error in the relative weights through the probability ratio.
-/

namespace Thesis.Probability.RelativeWeightNormalization

open QProb

private theorem mul_le_mul_left_iff (factor left right : QProb) (positive : 0 < factor.num) :
    LE (mul factor left) (mul factor right) ↔ LE left right := by
  change (factor.num * left.num) * (factor.den * right.den) ≤
    (factor.num * right.num) * (factor.den * left.den) ↔ left.num * right.den ≤ right.num * left.den
  have restrictLeft : (factor.num * left.num) * (factor.den * right.den) =
      (factor.num * factor.den) * (left.num * right.den) := by ac_rfl
  have restrictRight : (factor.num * right.num) * (factor.den * left.den) =
      (factor.num * factor.den) * (right.num * left.den) := by ac_rfl
  rw [restrictLeft, restrictRight]
  exact Nat.mul_le_mul_left_iff (Nat.mul_pos positive factor.den_pos)

/-- A perturbation bounded by `error` in both the numerator and
denominator gives the displayed one-sided bound. The proof uses
`c/d ≤ 1` to control the effect of replacing `d` by `b`. -/
theorem div_le_add_of_close (a b c d floor error : QProb)
    (bPositive : 0 < b.num) (dPositive : 0 < d.num) (floorPositive : 0 < floor.num)
    (floorBound : LE floor b) (numeratorBound : LE c d)
    (numeratorClose : LE a (add c error)) (denominatorClose : LE d (add b error)) :
    LE (div a b bPositive) (add (div c d dPositive) (div (add error error) floor floorPositive)) := by
  let conditional := div c d dPositive
  let bound := div (add error error) floor floorPositive
  have bounded : LE conditional one := div_le_one_of_le c d dPositive numeratorBound
  have contribution : LE c (add (mul b conditional) error) := by
    have product := mul_le_mul denominatorClose (le_refl conditional)
    have distrib := add_mul_distrib b error conditional
    have smaller : LE (mul error conditional) error :=
      le_congr (equiv_refl _) (mul_one _) (mul_le_mul (le_refl error) bounded)
    exact le_trans (le_congr (mul_div_cancel c d dPositive) distrib product)
      (add_le_add (le_refl _) smaller)
  have both : LE a (add (mul b conditional) (add error error)) :=
    le_congr (equiv_refl _) (add_assoc _ _ _)
      (le_trans numeratorClose (add_le_add contribution (le_refl _)))
  have scaledBound : LE (add error error) (mul b bound) :=
    le_congr (mul_div_cancel _ _ floorPositive) (equiv_refl _)
      (mul_le_mul floorBound (le_refl bound))
  have expanded : LE a (add (mul b conditional) (mul b bound)) :=
    le_trans both (add_le_add (le_refl _) scaledBound)
  apply (mul_le_mul_left_iff b _ _ bPositive).mp
  exact le_congr (equiv_symm (mul_div_cancel a b bPositive))
    (equiv_symm (mul_add_distrib _ _ _)) expanded

def weightedSum (tuples : List A) (weights coefficient : A → QProb) : QProb :=
  listSum (tuples.map fun s => mul (weights s) (coefficient s))

/-- The pivot's weight is one after rescaling, so its evidence
coefficient survives as a floor on the rescaled evidence mass. -/
theorem coefficient_le_weightedSum (tuples : List A) (weights coefficient : A → QProb)
    (pivot : A) (listed : pivot ∈ tuples) (pivotWeight : Equiv (weights pivot) one) :
    LE (coefficient pivot) (weightedSum tuples weights coefficient) := by
  have inSum := le_listSum_of_mem (tuples.map fun s => mul (weights s) (coefficient s))
    (List.mem_map.mpr ⟨pivot, listed, rfl⟩)
  have unscaled := equiv_trans (mul_congr pivotWeight (equiv_refl _)) (one_mul (coefficient pivot))
  exact le_congr unscaled (equiv_refl _) inSum

theorem weightedSum_mono_coefficient (tuples : List A) (weights left right : A → QProb)
    (ordered : ∀ s ∈ tuples, LE (left s) (right s)) :
    LE (weightedSum tuples weights left) (weightedSum tuples weights right) :=
  listSum_map_mono _ _ _ (fun s present => mul_le_mul (le_refl _) (ordered s present))

/-- Coordinatewise error in relative weights incurs at most
`delta * ∑ e_s` in either an evidence or a joint readout sum. Here each
joint coefficient is bounded above by its evidence coefficient. -/
theorem weightedSum_le_add_of_close (tuples : List A) (left right coefficient evidence : A → QProb)
    (delta : QProb) (bounded : ∀ s ∈ tuples, LE (coefficient s) (evidence s))
    (close : ∀ s ∈ tuples, LE (left s) (add (right s) delta)) :
    LE (weightedSum tuples left coefficient)
      (add (weightedSum tuples right coefficient) (mul delta (listSum (tuples.map evidence)))) := by
  have compared := listSum_map_mono tuples
    (fun s => mul (left s) (coefficient s))
    (fun s => add (mul (right s) (coefficient s)) (mul delta (evidence s)))
    (fun s present => by
      have distributed := le_congr (equiv_refl _) (add_mul_distrib _ _ _)
        (mul_le_mul (close s present) (le_refl (coefficient s)))
      exact le_trans distributed (add_le_add (le_refl _) (mul_le_mul (le_refl _) (bounded s present))))
  exact le_congr (equiv_refl _)
    (equiv_trans (listSum_map_add _ _ _)
      (add_congr (equiv_refl _) (equiv_symm (by
        simpa only [List.map_map, Function.comp_def] using mul_listSum delta (tuples.map evidence))))) compared

/-- Multiplication by a common positive scale cancels from a ratio.
The caller can compare two unreduced presentations of each sum. -/
theorem div_equiv_of_scale (factor a b c d : QProb)
    (bPositive : 0 < b.num) (dPositive : 0 < d.num)
    (numerator : Equiv (mul factor a) c) (denominator : Equiv (mul factor b) d) :
    Equiv (div a b bPositive) (div c d dPositive) := by
  apply div_equiv_of_cross bPositive dPositive
  refine equiv_trans (mul_congr (equiv_refl _) (equiv_symm denominator)) ?_
  refine equiv_trans ?_ (mul_congr numerator (equiv_refl _))
  simp only [Equiv, mul]
  ac_rfl

/-- The factor cancels even if some individual terms vanish on
account of zero evidence. Supply the scaling identity at each
summand, rather than asking all raw weights to scale pointwise. -/
theorem scale_weightedSum (tuples : List A) (first second coefficient : A → QProb) (factor : QProb)
    (scaled : ∀ t, Equiv (mul factor (mul (first t) (coefficient t))) (mul (second t) (coefficient t))) :
    Equiv (mul factor (weightedSum tuples first coefficient)) (weightedSum tuples second coefficient) := by
  unfold weightedSum
  refine equiv_trans (mul_listSum _ _) ?_
  rw [List.map_map]
  exact listSum_map_congr _ _ _ scaled


end Thesis.Probability.RelativeWeightNormalization
