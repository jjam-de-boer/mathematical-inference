import Thesis.Probability.SeparableProductUpdate
import Thesis.Probability.ConstructiveRealLogMultiplication
import Thesis.Probability.ConstructiveRealEntropyUniformDerivative
import Thesis.Probability.ConstructivePotentialUniqueness

/-!
The centered KL generator is determined by the logarithmic derivative.
A positive interval is rescaled into the domain of the library's
uniformly differentiable entropy term. Undoing this scaling only adds a
linear correction. The comparison uses the constructive interval
potential-uniqueness theorem.
-/

namespace Thesis.Probability.ProductUpdateVariation
open ConstructiveReal

private def embed (r : PositiveRatio) : ConstructiveReal := ofSignedRatio r.toSignedRatio

private def boundedInterval (floor upper : PositiveRatio) (x : ConstructiveReal) : Prop :=
  LE (embed floor) x ∧ LE x (embed upper)

private theorem scale_inverse (upper : PositiveRatio) :
    Equiv (mul (embed upper.inv) (embed upper)) one :=
  equiv_trans (mul_comm _ _)
    (equiv_trans (ofPositiveRatio_mul upper upper.inv)
      ((ofSignedRatio_equiv_iff _ _).mpr (PositiveRatio.signed_mul_inv upper)))

private def scaled (upper : PositiveRatio) (x : ConstructiveReal) : ConstructiveReal :=
  add (mul x (embed upper.inv)) zero

private theorem scale_restore (upper : PositiveRatio) (x : ConstructiveReal) :
    Equiv (mul (scaled upper x) (embed upper)) x :=
  equiv_trans (mul_congr (add_zero _) (equiv_refl _))
    (equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) (scale_inverse upper)) (mul_one _)))

private theorem scaled_admitted (floor upper : PositiveRatio) (x : ConstructiveReal)
    (inside : boundedInterval floor upper x) :
    entropyPositiveDomain (floor.mul upper.inv) (scaled upper x) := by
  have invNonnegative := (ofSignedRatio_le_iff _ _).mpr
    ((SignedRatio.zero_le_iff_nonnegative _).mpr upper.inv.signed_nonnegative)
  have lowerBound := mul_positive_lower x (embed upper.inv) floor upper.inv inside.1 (le_refl _)
  have upperBound := mul_le_mul_nonnegative_right invNonnegative inside.2
  exact ⟨(le_congr (equiv_refl _) (add_zero _)).mpr lowerBound,
    (le_congr (add_zero (mul x (embed upper.inv))) (equiv_refl one)).mpr
      ((le_congr (equiv_refl _) (equiv_trans (mul_comm _ _) (scale_inverse upper))).mp upperBound)⟩

private theorem log_scaled (floor upper : PositiveRatio) (x : ConstructiveReal)
    (inside : boundedInterval floor upper x) :
    Equiv (add ((scaled upper x).positiveLog2 (floor.mul upper.inv) (scaled_admitted floor upper x inside).1)
        (rationalLog2 upper)) (x.positiveLog2 floor inside.1) := by
  let small := scaled upper x
  let smallFloor := floor.mul upper.inv
  have bounded := (scaled_admitted floor upper x inside).1
  let productBound := mul_positive_lower small (embed upper) smallFloor upper bounded (le_refl _)
  refine equiv_trans (add_congr (equiv_refl _) (equiv_symm (positiveLog2_ofPositiveRatio upper upper (le_refl _)))) ?_
  exact equiv_trans (equiv_symm (positiveLog2_mul small (embed upper) smallFloor upper bounded (le_refl _)))
    (positiveLog2_congr (scale_restore upper x) _ _ productBound inside.1)

private def linear_uniform (domain : ConstructiveReal → Prop) (slope : ConstructiveReal) :
    UniformDerivativeWithin domain (fun x _ => mul x slope) (fun _ _ => slope) := by
  let identity : UniformDerivativeWithin domain (fun x _ => x) (fun _ _ => one) := {
    congr := fun _ _ _ _ same => same
    modulus := fun _ => PositiveRatio.one
    remainder := fun epsilon radius small x _ y _ close =>
      (HasDerivativeAt.identity x).remainder epsilon radius small y close
  }
  exact (identity.mul_constant slope).slope_congr (fun _ _ => one_mul slope)

/-- Centering subtracts the common slope at unit ratio. The term
proportional to the total mass then drops out of probability fitting. -/
def centeredKLGenerator (floor : PositiveRatio) (x : ConstructiveReal)
    (positive : LE (embed floor) x) : ConstructiveReal :=
  sub (mul x (x.positiveLog2 floor positive)) (mul x RationalLogSecant.limit)

def centeredKL_uniform (floor upper : PositiveRatio) :
    UniformDerivativeWithin (boundedInterval floor upper)
      (fun x inside => centeredKLGenerator floor x inside.1)
      (fun x inside => x.positiveLog2 floor inside.1) := by
  let domain := boundedInterval floor upper
  let smaller := floor.mul upper.inv
  let constant := sub (rationalLog2 upper) RationalLogSecant.limit
  let entropy := (realEntropyTerm_uniformDerivative smaller).neg
  let normalized := (entropy.affine_pullback (embed upper.inv) zero (scaled_admitted floor upper)).mul_constant (embed upper)
  let made := normalized.add (linear_uniform domain constant)
  have unscale (y : ConstructiveReal) : Equiv (mul (mul (embed upper.inv) y) (embed upper)) y :=
    equiv_trans (mul_congr (mul_comm _ _) (equiv_refl _))
      (equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) (scale_inverse upper)) (mul_one _)))
  have shift (x y : ConstructiveReal) :
      Equiv (add (add x RationalLogSecant.limit) (sub y RationalLogSecant.limit)) (add x y) :=
    equiv_trans (add_four x RationalLogSecant.limit y (neg RationalLogSecant.limit))
      (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _))
  have slopes x (inside : domain x) :
      Equiv (add (mul (mul (embed upper.inv)
        (neg (neg (add ((scaled upper x).positiveLog2 smaller (scaled_admitted floor upper x inside).1)
          RationalLogSecant.limit)))) (embed upper)) constant) (x.positiveLog2 floor inside.1) :=
    equiv_trans (add_congr (equiv_trans (unscale _) (neg_neg _)) (equiv_refl _))
      (equiv_trans (shift _ _) (log_scaled floor upper x inside))
  have values x (inside : domain x) :
      Equiv (add (mul (neg ((scaled upper x).realEntropyTerm
        (entropyPositiveNonnegative smaller _ (scaled_admitted floor upper x inside))
        (scaled_admitted floor upper x inside).2)) (embed upper)) (mul x constant))
        (centeredKLGenerator floor x inside.1) := by
    let admitted := scaled_admitted floor upper x inside
    let y := scaled upper x
    let log := y.positiveLog2 smaller admitted.1
    have formula := realEntropyTerm_formula y (entropyPositiveNonnegative smaller _ admitted)
      admitted.2 smaller admitted.1
    have main : Equiv (mul (neg (y.realEntropyTerm (entropyPositiveNonnegative smaller _ admitted) admitted.2)) (embed upper))
        (mul x log) :=
      equiv_trans (mul_congr (equiv_trans (neg_congr formula) (neg_neg _)) (equiv_refl _))
        (equiv_trans (mul_congr (mul_comm _ _) (equiv_refl _))
          (equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) (scale_restore upper x))
            (mul_comm _ _))))
    refine equiv_trans (add_congr main (equiv_refl _)) (equiv_trans (equiv_symm (mul_add _ _ _)) ?_)
    refine equiv_trans (mul_congr (equiv_refl _) (equiv_trans (equiv_symm (add_assoc _ _ _))
      (add_congr (log_scaled floor upper x inside) (equiv_refl _)))) ?_
    exact mul_sub _ _ _
  exact (made.function_congr values).slope_congr slopes

/-- On every positive interval the normalized generator differs from
the centered KL generator by a constant. Positive scaling of the whole
objective and the affine normalization of a generator leave minimizers
on probability tables unchanged. -/
theorem SmoothPenalty.KL_difference_constant (penalty : SmoothPenalty)
    (productFits : LocalProductOptimum penalty) (floor upper : PositiveRatio)
    (ordered : PositiveRatio.LE floor upper) :
    Equiv (sub (penalty.value (embed upper)) (centeredKLGenerator floor (embed upper) ((ofSignedRatio_le_iff _ _).mpr
      ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered))))
      (sub (penalty.value (embed floor)) (centeredKLGenerator floor (embed floor) (le_refl _))) := by
  let domain := boundedInterval floor upper
  let p := (penalty.uniform floor).restrict domain (fun _ inside => inside.1)
  let kl := centeredKL_uniform floor upper
  apply p.difference_constant_on_interval kl
    (fun x inside => penalty.real_slope_is_log productFits floor x inside.1)
  · exact (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered)
  · exact fun _ above below => ⟨above, below⟩

private theorem generator_at_rational (floor value : PositiveRatio) (inside : LE (embed floor) (embed value)) :
    Equiv (centeredKLGenerator floor (embed value) inside)
      (sub (mul (embed value) (rationalLog2 value)) (mul (embed value) RationalLogSecant.limit)) :=
  add_congr (mul_congr (equiv_refl _) (positiveLog2_ofPositiveRatio value floor inside)) (equiv_refl _)

/-- The same additive constant works at all positive rational ratios,
including ratios on opposite sides of one. -/
theorem SmoothPenalty.KL_on_positive_ratios (penalty : SmoothPenalty) (productFits : LocalProductOptimum penalty)
    (value : PositiveRatio) :
    Equiv (sub (penalty.value (embed value))
      (sub (mul (embed value) (rationalLog2 value)) (mul (embed value) RationalLogSecant.limit)))
      (add (penalty.value one) RationalLogSecant.limit) := by
  let c := RationalLogSecant.limit
  have oneTerm : Equiv (sub (mul one (rationalLog2 PositiveRatio.one)) (mul one c)) (neg c) := by
    refine equiv_trans (add_congr ?_ (neg_congr (one_mul c))) (zero_add _)
    exact equiv_trans (one_mul _) (ExactLog.interpret_ofSignedRatio SignedRatio.zero)
  have changeAt (floor r : PositiveRatio) (inside : LE (embed floor) (embed r)) :=
    add_congr (equiv_refl (penalty.value (embed r))) (neg_congr (generator_at_rational floor r inside))
  have same :
      Equiv (sub (penalty.value (embed value))
        (sub (mul (embed value) (rationalLog2 value)) (mul (embed value) c)))
        (sub (penalty.value one) (sub (mul one (rationalLog2 PositiveRatio.one)) (mul one c))) := by
    rcases PositiveRatio.le_total PositiveRatio.one value with above | below
    · exact equiv_trans (equiv_symm (changeAt PositiveRatio.one value ((ofSignedRatio_le_iff _ _).mpr
        ((SignedRatio.toSignedRatio_le_iff _ _).mpr above))))
        (equiv_trans (penalty.KL_difference_constant productFits PositiveRatio.one value above)
          (changeAt PositiveRatio.one PositiveRatio.one (le_refl _)))
    · exact equiv_trans (equiv_symm (changeAt value value (le_refl _)))
        (equiv_trans (equiv_symm (penalty.KL_difference_constant productFits value PositiveRatio.one below))
          (changeAt value PositiveRatio.one ((ofSignedRatio_le_iff _ _).mpr
            ((SignedRatio.toSignedRatio_le_iff _ _).mpr below))))
  exact equiv_trans same (add_congr (equiv_refl _) (equiv_trans (neg_congr oneTerm) (neg_neg _)))

/-- The selected separable objective is measured on positive masses,
with the reference column supplying both weights and ratios. -/
def SmoothPenalty.finiteObjective (penalty : SmoothPenalty) (masses : List (PositiveRatio × PositiveRatio)) :
    ConstructiveReal :=
  listSum (masses.map fun (p, q) => mul (embed q) (penalty.value (embed (p.mul q.inv))))

private theorem ratio_restore (p q : PositiveRatio) :
    Equiv (mul (embed q) (embed (p.mul q.inv))) (embed p) :=
  equiv_trans (mul_congr (equiv_refl _) (equiv_symm (ofPositiveRatio_mul p q.inv)))
    (equiv_trans (mul_comm _ _) (equiv_trans (mul_assoc _ _ _)
      (equiv_trans (mul_congr (equiv_refl _) (scale_inverse q)) (mul_one _))))

private theorem multiply_generator (penalty : SmoothPenalty) (productFits : LocalProductOptimum penalty)
    (p q : PositiveRatio) :
    Equiv (mul (embed q) (penalty.value (embed (p.mul q.inv))))
      (add (mul (embed p) (rationalLog2 (p.mul q.inv)))
        (add (neg (mul (embed p) RationalLogSecant.limit))
          (mul (embed q) (add (penalty.value one) RationalLogSecant.limit)))) := by
  let r := p.mul q.inv
  let c := RationalLogSecant.limit
  let shape := sub (mul (embed r) (rationalLog2 r)) (mul (embed r) c)
  let fixed := add (penalty.value one) c
  have removeSub : Equiv (add (sub (penalty.value (embed r)) shape) shape) (penalty.value (embed r)) := by
    refine equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) ?_) (add_zero _))
    exact equiv_trans (add_comm _ _) (add_neg _)
  have scalar : Equiv (penalty.value (embed r)) (add shape fixed) :=
    equiv_trans (equiv_symm removeSub)
      (equiv_trans (add_congr (penalty.KL_on_positive_ratios productFits r) (equiv_refl _)) (add_comm _ _))
  have reduce (x : ConstructiveReal) : Equiv (mul (embed q) (mul (embed r) x)) (mul (embed p) x) :=
    equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr (ratio_restore p q) (equiv_refl _))
  refine equiv_trans (mul_congr (equiv_refl _) scalar) (equiv_trans (mul_add _ _ _) ?_)
  refine equiv_trans (add_congr (mul_sub _ _ _) (equiv_refl _)) (equiv_trans (add_assoc _ _ _) ?_)
  exact add_congr (reduce _) (add_congr (neg_congr (reduce _)) (equiv_refl _))

/-- For normalized probability tables the affine term cancels, leaving
exactly the existing finite KL objective plus the common value at unit
ratio. This is separate from selecting the reference itself. -/
theorem SmoothPenalty.finiteObjective_eq_KL (penalty : SmoothPenalty) (productFits : LocalProductOptimum penalty)
    (masses : List (PositiveRatio × PositiveRatio))
    (pTotal : Equiv (listSum (masses.map (fun cell => embed cell.1))) one)
    (qTotal : Equiv (listSum (masses.map (fun cell => embed cell.2))) one) :
    Equiv (penalty.finiteObjective masses)
      (add (Distros.finiteKLSum (masses.map fun (p, q) => (p.toQProb, q.toQProb))).interpret (penalty.value one)) := by
  let ks := fun cell : PositiveRatio × PositiveRatio => mul (embed cell.1) (rationalLog2 (cell.1.mul cell.2.inv))
  let c := RationalLogSecant.limit
  let fixed := add (penalty.value one) c
  let correction := fun cell : PositiveRatio × PositiveRatio =>
    add (mul (embed cell.1) (neg c)) (mul (embed cell.2) fixed)
  have cells := listSum_map_congr masses _ (fun cell => add (ks cell) (correction cell))
    (fun cell _ => equiv_trans (multiply_generator penalty productFits cell.1 cell.2)
      (add_congr (equiv_refl _) (add_congr (equiv_symm (mul_neg _ _)) (equiv_refl _))))
  have sumConstant (factor : ConstructiveReal) (mass : PositiveRatio × PositiveRatio → PositiveRatio)
      (total : Equiv (listSum (masses.map fun cell => embed (mass cell))) one) :
      Equiv (listSum (masses.map fun cell => mul (embed (mass cell)) factor)) factor := by
    change Equiv (listSum (masses.map ((fun w => mul w factor) ∘ (fun cell => embed (mass cell))))) factor
    rw [← List.map_map]
    exact equiv_trans (equiv_symm (listSum_mul _ _))
      (equiv_trans (mul_congr total (equiv_refl _)) (one_mul _))
  have remaining : Equiv (listSum (masses.map correction)) (penalty.value one) :=
    equiv_trans (listSum_map_add masses _ _) (equiv_trans
      (add_congr (sumConstant (neg c) Prod.fst pTotal) (sumConstant fixed Prod.snd qTotal))
      (equiv_trans (add_comm _ _) (equiv_trans (add_assoc _ _ _)
        (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _)))))
  have interpreted :
      Equiv (Distros.finiteKLSum (masses.map fun (p, q) => (p.toQProb, q.toQProb))).interpret
        (listSum (masses.map ks)) := by
    unfold Distros.finiteKLSum
    refine equiv_trans (ExactLog.interpret_listSum _) ?_
    simp only [List.map_map, Function.comp_def]
    apply listSum_map_congr
    intro cell _
    rcases cell with ⟨p, q⟩
    have readout : Distros.finiteKLTerm p.toQProb q.toQProb =
        ExactLog.scaleRatio p.toQProb (ExactLog.log (p.mul q.inv)) := by
      unfold Distros.finiteKLTerm Probability.relativeEntropyTerm
      have qlive : 0 < q.toQProb.num := q.num_pos
      have plive : 0 < p.toQProb.num := p.num_pos
      rw [dif_pos qlive, dif_pos plive]
      cases p
      cases q
      rfl
    rw [readout]
    exact equiv_trans (ExactLog.interpret_scaleRatio _ _) (scaleRatio_mul _ _)
  exact equiv_trans cells (equiv_trans (listSum_map_add masses ks correction)
    (add_congr (equiv_symm interpreted) remaining))

end Thesis.Probability.ProductUpdateVariation
