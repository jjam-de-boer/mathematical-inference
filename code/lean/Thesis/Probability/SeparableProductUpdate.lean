import Thesis.Probability.ProductUpdateVariation
import Thesis.Probability.ProductRectangle
import Thesis.Probability.ConstructiveRealAffineSimplex
import Thesis.Probability.ConstructiveDerivativeExtremum
import Thesis.Probability.ConstructiveUniformAffine
import Thesis.Probability.ConstructiveRealUniformLogarithm

/-!
Product preservation is tested on two genuinely separate marginal
reports. The product reference and the candidate have strictly positive
cells. The active four cells have a two-sided feasible direction with
both marginal vectors held fixed. No independence premise is imposed on
alternative joint fits or inferred merely from separate observations.
-/

namespace Thesis.Probability.ProductUpdateVariation
open ConstructiveReal

/-- A positive-domain separable generator, with uniform derivative data
on each certified positive floor. The code names its rational-point
slope as an exact logarithmic value without requiring the code to be the
logarithm of its input. The order and normalization apply to slopes. -/
structure SmoothPenalty where
  value : ConstructiveReal → ConstructiveReal
  derivative : ConstructiveReal → ConstructiveReal
  slope_congr : ∀ a b, Equiv a b → Equiv (derivative a) (derivative b)
  slopeModulus : PositiveRatio → PositiveRatio → PositiveRatio
  slopeContinuous : ∀ floor epsilon x y,
    LE (ofSignedRatio floor.toSignedRatio) x → LE (ofSignedRatio floor.toSignedRatio) y →
    Within (slopeModulus floor epsilon).toQProb x y →
    Within epsilon.toQProb (derivative x) (derivative y)
  uniform : ∀ floor : PositiveRatio,
    UniformDerivativeWithin (fun x => LE (ofSignedRatio floor.toSignedRatio) x)
      (fun x _ => value x) (fun x _ => derivative x)
  rationalSlope : PositiveRatio → ExactLog
  coded : ∀ x, Equiv (derivative (ofSignedRatio x.toSignedRatio)) (rationalSlope x).interpret
  ordered : ∀ a b, ExactLog.LE (rationalSlope a) (rationalSlope b) ↔ PositiveRatio.LE a b
  centered : ExactLog.Equiv (rationalSlope PositiveRatio.one) ExactLog.zero
  units : ExactLog.Equiv (rationalSlope two) (ExactLog.log two)

/-- The four active cells of the three-by-three balanced rectangle. -/
abbrev Corner := Fin 2 × Fin 2

def corners : List Corner := [(0, 0), (0, 1), (1, 0), (1, 1)]

theorem corner_listed (cell : Corner) : cell ∈ corners := by
  have twoCases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  obtain ⟨i, j⟩ := cell
  rcases twoCases i with rfl | rfl <;> rcases twoCases j with rfl | rfl <;> decide +kernel

abbrev startRatio (a b : PositiveRatio) (cell : Corner) :=
  productRatio a b cell.1.castSucc cell.2.castSucc

def offset (a b : PositiveRatio) (cell : Corner) : ConstructiveReal :=
  ofSignedRatio (startRatio a b cell).toSignedRatio

def stepFactor (a b : PositiveRatio) (cell : Corner) : ConstructiveReal :=
  let r := startRatio a b cell
  ofSignedRatio ⟨direction cell.1.castSucc cell.2.castSucc, r.den, r.den_pos⟩

def weight (a b : PositiveRatio) (cell : Corner) : ConstructiveReal :=
  ofSignedRatio ⟨(startRatio a b cell).den, 1, Nat.zero_lt_one⟩

def ratioPath (a b : PositiveRatio) (cell : Corner) (t : ConstructiveReal) : ConstructiveReal :=
  affineCoordinate (offset a b cell) (stepFactor a b cell) t

def pathDomain (a b : PositiveRatio) (t : ConstructiveReal) : Prop :=
  ∀ corner : Corner, LE (ofSignedRatio (startRatio a b corner).half.toSignedRatio) (ratioPath a b corner t)

/-- A computed positive neighborhood for the complete four-cell variation. -/
def pathRadius (a b : PositiveRatio) : PositiveRatio :=
  finitePositiveRadius (corners.map fun corner =>
    (HasDerivativeAt.affine zero (stepFactor a b corner) (offset a b corner)).positiveRadius (startRatio a b corner))

theorem inside_path (a b : PositiveRatio) (t : ConstructiveReal)
    (close : Within (pathRadius a b).toQProb zero t) : pathDomain a b t := by
  intro corner
  let affine := HasDerivativeAt.affine zero (stepFactor a b corner) (offset a b corner)
  have member : affine.positiveRadius (startRatio a b corner) ∈
      corners.map (fun cell => (HasDerivativeAt.affine zero (stepFactor a b cell)
        (offset a b cell)).positiveRadius (startRatio a b cell)) :=
    List.mem_map.mpr ⟨corner, corner_listed corner, rfl⟩
  have radiusBound := finitePositiveRadius_le _ _ member
  have baseBound := (le_congr (equiv_refl _) (affineCoordinate_zero (offset a b corner) (stepFactor a b corner))).mpr
    (le_refl (offset a b corner))
  exact affine.positive_near (startRatio a b corner) baseBound t (within_mono close radiusBound)

/-- The raw separable cost along the cycle. The other five cells are
unchanged, so adding their costs has no effect on its minimizers. -/
def pathCost (penalty : SmoothPenalty) (a b : PositiveRatio) (t : ConstructiveReal) : ConstructiveReal :=
  listSum (corners.map fun cell => mul (penalty.value (ratioPath a b cell t)) (weight a b cell))

/-- Taking the product for the two reported marginals entails these
local tests, which perturb the joint while keeping the marginals fixed. -/
def LocalProductOptimum (penalty : SmoothPenalty) : Prop :=
  ∀ a b t, (∃ h : SignedRatio, Equiv t (ofSignedRatio h)) →
    Within (pathRadius a b).toQProb zero t → LE (pathCost penalty a b zero) (pathCost penalty a b t)

theorem weighted_step (a b : PositiveRatio) (cell : Corner) :
    Equiv (mul (stepFactor a b cell) (weight a b cell))
      (ofSignedRatio ⟨direction cell.1.castSucc cell.2.castSucc, 1, Nat.zero_lt_one⟩) := by
  let num := direction cell.1.castSucc cell.2.castSucc
  let den := (startRatio a b cell).den
  let first : SignedRatio := ⟨num, den, (startRatio a b cell).den_pos⟩
  let second : SignedRatio := ⟨den, 1, Nat.zero_lt_one⟩
  let result : SignedRatio := ⟨num, 1, Nat.zero_lt_one⟩
  change Equiv (mul (ofSignedRatio first) (ofSignedRatio second)) (ofSignedRatio result)
  have cancels : SignedRatio.Equiv (SignedRatio.mul first second) result := by
    change num * (den : Int) * 1 = num * ((den * 1 : Nat) : Int)
    simp
  exact equiv_trans (ofSignedRatio_mul first second) ((ofSignedRatio_equiv_iff _ _).mpr cancels)

private def cellSlope (penalty : SmoothPenalty) (a b : PositiveRatio) (cell : Corner) : ConstructiveReal :=
  mul (ofSignedRatio ⟨direction cell.1.castSucc cell.2.castSucc, 1, Nat.zero_lt_one⟩)
    (penalty.derivative (offset a b cell))

def pathCost_derivative (penalty : SmoothPenalty) (a b : PositiveRatio) (base : pathDomain a b zero) :
    HasDerivativeWithinAt (pathDomain a b) (fun t _ => pathCost penalty a b t)
      zero base (listSum (corners.map (cellSlope penalty a b))) := by
  have cellwise (cell : Corner) :
      HasDerivativeWithinAt (pathDomain a b)
        (fun t _ => mul (penalty.value (ratioPath a b cell t)) (weight a b cell))
        zero base (cellSlope penalty a b cell) := by
    let included (t : ConstructiveReal) (admitted : pathDomain a b t) := admitted cell
    let withInput := (penalty.uniform (startRatio a b cell).half).affine_pullback (stepFactor a b cell) (offset a b cell) included
    let weighted := withInput.mul_constant (weight a b cell)
    apply (weighted.atPoint zero base).slope_congr
    have derivativeSame : Equiv (penalty.derivative (ratioPath a b cell zero)) (penalty.derivative (offset a b cell)) :=
      penalty.slope_congr _ _ (affineCoordinate_zero _ _)
    exact equiv_trans (mul_congr (mul_congr (equiv_refl _) derivativeSame) (equiv_refl _))
      (equiv_trans (mul_assoc _ _ _) (equiv_trans (mul_congr (equiv_refl _) (mul_comm _ _))
        (equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr (weighted_step _ _ _) (equiv_refl _)))))
  exact HasDerivativeWithinAt.listSum corners _ _ zero base cellwise

private theorem sameSlope (penalty : SmoothPenalty) {a b : PositiveRatio}
    (same : PositiveRatio.Equiv a b) :
    Equiv (penalty.derivative (ofSignedRatio a.toSignedRatio)) (penalty.rationalSlope b).interpret := by
  apply equiv_trans (penalty.coded a)
  apply (ExactLog.interpret_equiv_iff _ _).mpr
  change a.num * b.den = b.num * a.den at same
  exact (ExactLog.equiv_iff_le _ _).mpr
    ⟨(penalty.ordered _ _).mpr (Nat.le_of_eq same), (penalty.ordered _ _).mpr (Nat.le_of_eq same.symm)⟩

private theorem cellSlope_positive (penalty : SmoothPenalty) (a b : PositiveRatio) (cell : Corner)
    (sign : direction cell.1.castSucc cell.2.castSucc = 1) {r : PositiveRatio}
    (ratio : PositiveRatio.Equiv (startRatio a b cell) r) :
    Equiv (cellSlope penalty a b cell) (penalty.rationalSlope r).interpret := by
  unfold cellSlope
  rw [sign]
  exact equiv_trans (one_mul _) (sameSlope penalty ratio)

private theorem cellSlope_negative (penalty : SmoothPenalty) (a b : PositiveRatio) (cell : Corner)
    (sign : direction cell.1.castSucc cell.2.castSucc = -1) {r : PositiveRatio}
    (ratio : PositiveRatio.Equiv (startRatio a b cell) r) :
    Equiv (cellSlope penalty a b cell) (neg (penalty.rationalSlope r).interpret) := by
  unfold cellSlope
  rw [sign]
  let d := penalty.derivative (offset a b cell)
  have negative : Equiv (ofSignedRatio (SignedRatio.neg SignedRatio.one)) (neg one) :=
    ofSignedRatio_neg SignedRatio.one
  exact equiv_trans (mul_congr negative (equiv_refl d))
    (equiv_trans (neg_mul one d) (neg_congr (equiv_trans (one_mul d) (sameSlope penalty ratio))))

private theorem fourCellSlope (penalty : SmoothPenalty) (a b : PositiveRatio) :
    let score := penalty.rationalSlope
    Equiv (listSum (corners.map (cellSlope penalty a b)))
      (ExactLog.sub (ExactLog.add (score (a.mul b)) (score PositiveRatio.one))
        (ExactLog.add (score a) (score b))).interpret := by
  let ab := (penalty.rationalSlope (a.mul b)).interpret
  let u := (penalty.rationalSlope PositiveRatio.one).interpret
  let loneA := (penalty.rationalSlope a).interpret
  let loneB := (penalty.rationalSlope b).interpret
  obtain ⟨r00, r01, r10, r11⟩ := four_ratios a b
  have corner00 : Equiv (cellSlope penalty a b (0, 0)) ab :=
    cellSlope_positive penalty a b (0, 0) (by decide +kernel) r00
  have corner01 : Equiv (cellSlope penalty a b (0, 1)) (neg loneA) :=
    cellSlope_negative penalty a b (0, 1) (by decide +kernel) r01
  have corner10 : Equiv (cellSlope penalty a b (1, 0)) (neg loneB) :=
    cellSlope_negative penalty a b (1, 0) (by decide +kernel) r10
  have corner11 : Equiv (cellSlope penalty a b (1, 1)) u :=
    cellSlope_positive penalty a b (1, 1) (by decide +kernel) r11
  let score := penalty.rationalSlope
  change Equiv
    (add (cellSlope penalty a b (0, 0))
      (add (cellSlope penalty a b (0, 1)) (add (cellSlope penalty a b (1, 0))
        (add (cellSlope penalty a b (1, 1)) zero))))
    (ExactLog.sub (ExactLog.add (score (a.mul b)) (score PositiveRatio.one))
      (ExactLog.add (score a) (score b))).interpret
  have replaced := add_congr corner00 (add_congr corner01 (add_congr corner10
    (equiv_trans (add_congr corner11 (equiv_refl zero)) (add_zero u))))
  refine equiv_trans replaced ?_
  have rearrange : Equiv (add ab (add (neg loneA) (add (neg loneB) u)))
      (add (add ab u) (neg (add loneA loneB))) :=
    equiv_trans (add_congr (equiv_refl _) (equiv_symm (add_assoc _ _ _)))
      (equiv_trans (add_congr (equiv_refl _) (add_comm _ _))
        (equiv_trans (equiv_symm (add_assoc _ _ _))
          (add_congr (equiv_refl _) (equiv_symm (neg_add _ _)))))
  refine equiv_trans rearrange (equiv_symm ?_)
  exact equiv_trans (ExactLog.interpret_add _ _) (add_congr (ExactLog.interpret_add _ _)
    (equiv_trans (ExactLog.interpret_neg _) (neg_congr (ExactLog.interpret_add _ _))))

/-- The actual weighted objective differentiates along an admissible
product-marginal cycle. The product test therefore forces its normalized
slope to be logarithmic at every positive rational likelihood ratio. -/
theorem SmoothPenalty.slope_is_log (penalty : SmoothPenalty) (productFits : LocalProductOptimum penalty)
    (ratio : PositiveRatio) :
    ExactLog.Equiv (penalty.rationalSlope ratio) (ExactLog.log ratio) := by
  apply normalized_slope_is_log penalty.rationalSlope
    (fun a b => (penalty.ordered a b).mpr) penalty.centered penalty.units _ ratio
  intro a b
  let base := inside_path a b zero (within_refl _ _)
  let variation := (pathCost_derivative penalty a b base).neg
  have isRational (step : PositiveRatio) (negative : Bool) :
      ∃ h : SignedRatio, Equiv (HasDerivativeWithinAt.rationalStep zero step negative) (ofSignedRatio h) := by
    cases negative with
    | false => exact ⟨step.toSignedRatio, zero_add _⟩
    | true => exact ⟨SignedRatio.neg step.toSignedRatio, equiv_trans (zero_add _)
        (equiv_symm (ofSignedRatio_neg _))⟩
  have stopped := variation.slope_zero_on_rational_steps (pathRadius a b) (inside_path a b)
    (fun step negative _ close => (neg_le_neg_iff _ _).mpr
      (productFits a b _ (isRational step negative) close))
  have realZero := equiv_trans (equiv_symm (neg_neg _))
    (equiv_trans (neg_congr stopped) (equiv_symm (ofSignedRatio_neg SignedRatio.zero)))
  have contrast := equiv_trans (equiv_symm (fourCellSlope penalty a b)) realZero
  have exactZero := (ExactLog.interpret_equiv_iff _ _).mp
    (equiv_trans contrast (equiv_symm (ExactLog.interpret_ofSignedRatio SignedRatio.zero)))
  exact (ExactLog.sub_equiv_zero_iff _ _).mp exactZero

/-- The uniform slope modulus and effective rational approximation
extend the conclusion from rational centers to every admitted real
point, without deciding its equality to a rational. -/
theorem SmoothPenalty.real_slope_is_log (penalty : SmoothPenalty) (productFits : LocalProductOptimum penalty)
    (floor : PositiveRatio) (x : ConstructiveReal) (inside : LE (ofSignedRatio floor.toSignedRatio) x) :
    Equiv (penalty.derivative x) (x.positiveLog2 floor inside) := by
  apply equiv_of_within_all
  intro epsilon
  let derivativeRadius := penalty.slopeModulus floor epsilon.half
  let logRadius := (floor.logInputPrecision epsilon.half).half
  let radius := finitePositiveRadius [derivativeRadius, logRadius]
  let center := x.positiveCenter floor radius
  let rational := ofSignedRatio center.toSignedRatio
  have centerBound : LE (ofSignedRatio floor.toSignedRatio) rational :=
    (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (x.positiveCenter_lower floor radius))
  have nearby := x.positiveCenter_within floor inside radius
  have dclose := penalty.slopeContinuous floor epsilon.half x rational inside centerBound
    (within_mono nearby (finitePositiveRadius_le _ derivativeRadius (by simp)))
  have lclose := positiveLog2_within x rational floor inside centerBound epsilon.half
    (within_mono nearby (finitePositiveRadius_le _ logRadius (by simp)))
  have atCenter := equiv_trans (penalty.coded center)
    (equiv_trans ((ExactLog.interpret_equiv_iff _ _).mpr (penalty.slope_is_log productFits center))
      (equiv_symm (positiveLog2_ofPositiveRatio center floor centerBound)))
  exact within_mono (within_triangle dclose ((within_congr (equiv_symm atCenter) (equiv_refl _)).mp (within_symm lclose)))
    (QProb.le_congr (QProb.equiv_refl _) epsilon.half_sum (QProb.le_refl _))

end Thesis.Probability.ProductUpdateVariation
