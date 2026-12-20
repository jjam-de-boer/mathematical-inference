import Thesis.Probability.ConstructiveRealGibbsTiltOptimality

/-!
# Complexity penalties and tilted reference laws

An offset records the log of a positive baseline weight. At strength
`lambda` in bits, multiplying an original weight by `2^(-lambda * L)`
is the existing Gibbs tilt at natural parameter `lambda * ln 2` and energy
`L`. The comparison below works for arbitrary normalized constructive
finite laws, including laws with zero observed cells. Thus a real-valued
penalty can select an ideal prior independently of rational ticket
representation.
-/

namespace Thesis.Probability.FiniteGibbsTilt

open ConstructiveReal
open Distros.RationalLinear

variable {states : Nat}

/-- KL in bits between a normalized finite law and the indicated tilt. -/
def tiltDivergence (family : FiniteGibbsTilt states) (parameter : ConstructiveReal)
    (observed : Fin states → UnitIntervalValue) : ConstructiveReal :=
  sub (realCrossEntropySum observed (family.probability parameter)
      (family.massLower parameter) (family.mass_positive parameter))
    (realEntropySum ((List.finRange states).map observed))

def complexityMean (family : FiniteGibbsTilt states) (observed : Fin states → UnitIntervalValue) : ConstructiveReal :=
  FiniteLinear.pair states family.energy (fun i => (observed i).value)

private theorem subtract_congr {a a' b b' : ConstructiveReal} (first : Equiv a a') (second : Equiv b b') :
    Equiv (sub a b) (sub a' b') := add_congr first (neg_congr second)

private theorem divergence_in_nats (family : FiniteGibbsTilt states) (parameter : ConstructiveReal)
    (observed : Fin states → UnitIntervalValue)
    (normalized : Equiv (realDot states (fun _ => 1) (fun i => (observed i).value)) one) :
    Equiv (mul (family.tiltDivergence parameter observed) lnTwo)
      (sub (sub (add (family.logPartition parameter) (mul parameter (family.complexityMean observed)))
        (FiniteLinear.pair states family.offset (fun i => (observed i).value)))
        (mul (realEntropySum ((List.finRange states).map observed)) lnTwo)) := by
  refine equiv_trans (mul_comm _ _) (equiv_trans (mul_sub _ _ _) (subtract_congr ?_ (mul_comm _ _)))
  exact equiv_trans (mul_comm _ _) (family.crossEntropy_natural parameter observed normalized)

/-- Tilting changes the objective by the linear complexity penalty and a
partition offset common to every candidate. In bits, use natural parameter
`lambda * lnTwo` for penalty strength `lambda`. -/
theorem divergence_penalty (family : FiniteGibbsTilt states) (parameter : ConstructiveReal)
    (observed : Fin states → UnitIntervalValue)
    (normalized : Equiv (realDot states (fun _ => 1) (fun i => (observed i).value)) one) :
    Equiv (mul (family.tiltDivergence parameter observed) lnTwo)
      (add (add (mul (family.tiltDivergence zero observed) lnTwo)
          (mul parameter (family.complexityMean observed)))
        (sub (family.logPartition parameter) (family.logPartition zero))) := by
  let offset := FiniteLinear.pair states family.offset (fun i => (observed i).value)
  let entropy := mul (realEntropySum ((List.finRange states).map observed)) lnTwo
  let penalty := mul parameter (family.complexityMean observed)
  have cleared : Equiv (mul (family.tiltDivergence zero observed) lnTwo)
      (sub (sub (family.logPartition zero) offset) entropy) :=
    equiv_trans (family.divergence_in_nats zero observed normalized)
      (subtract_congr (subtract_congr (equiv_trans (add_congr (equiv_refl _) (zero_mul _)) (add_zero _))
        (equiv_refl _)) (equiv_refl _))
  have rearranged : Equiv (sub (sub (add (family.logPartition parameter) penalty) offset) entropy)
      (add (add (sub (sub (family.logPartition zero) offset) entropy) penalty)
        (sub (family.logPartition parameter) (family.logPartition zero))) := by
    let a : RationalPolynomial.Expression 5 := .coordinate 0
    let b : RationalPolynomial.Expression 5 := .coordinate 1
    let c : RationalPolynomial.Expression 5 := .coordinate 2
    let d : RationalPolynomial.Expression 5 := .coordinate 3
    let e : RationalPolynomial.Expression 5 := .coordinate 4
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub (.sub (.add a c) d) e) (.add (.add (.sub (.sub b d) e) c) (.sub a b))
      (by decide +kernel) (fun i => if i = 0 then family.logPartition parameter else
        if i = 1 then family.logPartition zero else if i = 2 then penalty else if i = 3 then offset else entropy)
  exact equiv_trans (family.divergence_in_nats parameter observed normalized)
    (equiv_trans rearranged (add_congr (add_congr (equiv_symm cleared) (equiv_refl _)) (equiv_refl _)))

/-- The two objectives rank every pair of normalized candidates in the
same order. Consequently any minimizer on a declared feasible family
minimizes both objectives on that family. -/
theorem penalty_order_iff (family : FiniteGibbsTilt states) (parameter : ConstructiveReal)
    (left right : Fin states → UnitIntervalValue)
    (leftNorm : Equiv (realDot states (fun _ => 1) (fun i => (left i).value)) one)
    (rightNorm : Equiv (realDot states (fun _ => 1) (fun i => (right i).value)) one) :
    LE (family.tiltDivergence parameter left) (family.tiltDivergence parameter right) ↔
      LE (add (mul (family.tiltDivergence zero left) lnTwo) (mul parameter (family.complexityMean left)))
        (add (mul (family.tiltDivergence zero right) lnTwo) (mul parameter (family.complexityMean right))) := by
  have scaled :=
    (mul_le_mul_positive_iff lnTwo RationalLogSecant.limit.positiveInverseLower lnTwo_lower
      (family.tiltDivergence parameter left) (family.tiltDivergence parameter right)).symm
  exact scaled.trans ((le_congr (mul_comm _ _) (mul_comm _ _)).trans
    ((le_congr (family.divergence_penalty parameter left leftNorm)
      (family.divergence_penalty parameter right rightNorm)).trans (add_le_add_right_iff _ _ _)))

/-- At strength `lambda` in bits, relative-entropy minimization against
the tilt orders feasible laws exactly by baseline KL plus
`lambda` times the expected description length. -/
theorem penalty_order_bits (family : FiniteGibbsTilt states) (lambda : ConstructiveReal)
    (left right : Fin states → UnitIntervalValue)
    (leftNorm : Equiv (realDot states (fun _ => 1) (fun i => (left i).value)) one)
    (rightNorm : Equiv (realDot states (fun _ => 1) (fun i => (right i).value)) one) :
    LE (family.tiltDivergence (mul lambda lnTwo) left) (family.tiltDivergence (mul lambda lnTwo) right) ↔
      LE (add (family.tiltDivergence zero left) (mul lambda (family.complexityMean left)))
        (add (family.tiltDivergence zero right) (mul lambda (family.complexityMean right))) := by
  have rescale (law : Fin states → UnitIntervalValue) : Equiv
      (add (mul (family.tiltDivergence zero law) lnTwo) (mul (mul lambda lnTwo) (family.complexityMean law)))
      (mul lnTwo (add (family.tiltDivergence zero law) (mul lambda (family.complexityMean law)))) := by
    refine equiv_trans (add_congr (mul_comm _ _) ?_) (equiv_symm (mul_add _ _ _))
    exact equiv_trans (mul_congr (mul_comm _ _) (equiv_refl _)) (mul_assoc _ _ _)
  exact (family.penalty_order_iff (mul lambda lnTwo) left right leftNorm rightNorm).trans
    ((le_congr (rescale left) (rescale right)).trans
      (mul_le_mul_positive_iff lnTwo RationalLogSecant.limit.positiveInverseLower lnTwo_lower _ _))

end Thesis.Probability.FiniteGibbsTilt
