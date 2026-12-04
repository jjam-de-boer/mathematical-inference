import Thesis.Probability.ExactLogInterpretation
import Thesis.Probability.ConstructiveRealLinear
import Thesis.Probability.ConstructiveRealReciprocal
import Thesis.Probability.ConstructiveRealRationalScaling

/-!
# Monomials on positive rational coordinates

The language here describes only the positive part of a support
pattern. It multiplies local weights and takes a ratio by a positive
pivot. Its logarithm gives an integer linear form, hence the existing
rational feasibility solver can work over an unconstrained vector of
logarithmic coordinates. Logical coverage uses real interpretations
of the true logarithms and does not decide equality of reals.
-/

namespace Thesis.Probability

inductive PositiveMonomial (variables : Nat) where
  | one
  | coordinate (index : Fin variables)
  | times (first second : PositiveMonomial variables)
  | inverse (value : PositiveMonomial variables)

namespace PositiveMonomial

open ConstructiveReal Distros.RationalLinear

def evaluate (weights : Fin variables → PositiveRatio) :
    PositiveMonomial variables → PositiveRatio
  | .one => PositiveRatio.one
  | .coordinate i => weights i
  | .times first second => PositiveRatio.mul (evaluate weights first) (evaluate weights second)
  | .inverse value => (evaluate weights value).inv

def coefficients : PositiveMonomial variables → Fin variables → Int
  | .one => fun _ => 0
  | .coordinate i => fun j => if j = i then 1 else 0
  | .times first second => fun j => first.coefficients j + second.coefficients j
  | .inverse value => fun j => -value.coefficients j

private theorem dot_neg (coefficients : Fin variables → Int) (values : Fin variables → ConstructiveReal) :
    Equiv (realDot variables (fun i => -coefficients i) values) (neg (realDot variables coefficients values)) := by
  have rewritten : (fun i => -coefficients i) = (fun i => (-1) * coefficients i) := by
    funext i
    simp
  rw [rewritten]
  refine equiv_trans (realDot_scale_coefficients _ _ _ _) ?_
  have negative : Equiv (realInteger (-1)) (neg ConstructiveReal.one) := by
    exact ofSignedRatio_neg SignedRatio.one
  exact equiv_trans (mul_congr negative (equiv_refl _))
    (equiv_trans (neg_mul _ _) (neg_congr (one_mul _)))

/-- The basis is evaluation in strictly positive rationals. The
identity is exact, including inversion in the pivot ratio. -/
theorem realDot_log (monomial : PositiveMonomial variables) (weights : Fin variables → PositiveRatio) :
    Equiv (realDot variables monomial.coefficients (fun i => (ExactLog.log (weights i)).interpret))
      (ExactLog.log (monomial.evaluate weights)).interpret := by
  induction monomial with
  | one =>
    exact equiv_trans (realDot_zero _ _) (equiv_symm (ExactLog.interpret_ofSignedRatio SignedRatio.zero))
  | coordinate index => exact realDot_unit _ _ _
  | times first second firstLog secondLog =>
    refine equiv_trans (realDot_add_coefficients _ _ _ _) (equiv_trans (add_congr firstLog secondLog) ?_)
    rw [evaluate, ← ExactLog.log_mul]
    exact equiv_symm (ExactLog.interpret_add _ _)
  | inverse value valueLog =>
    refine equiv_trans (dot_neg _ _) (equiv_trans (neg_congr valueLog) ?_)
    rw [evaluate, ExactLog.log_inv]
    exact equiv_symm (ExactLog.interpret_neg _)

private theorem dot_scaled_values (scale : ConstructiveReal) (coefficients : Fin variables → Int)
    (values : Fin variables → ConstructiveReal) :
    Equiv (realDot variables coefficients (fun i => mul scale (values i)))
      (mul scale (realDot variables coefficients values)) := by
  induction variables with
  | zero => exact equiv_symm (mul_zero _)
  | succ variables ih =>
    let coefficient := realInteger (coefficients (Fin.last variables))
    let value := values (Fin.last variables)
    have reorder : Equiv (mul coefficient (mul scale value)) (mul scale (mul coefficient value)) :=
      equiv_trans (equiv_symm (mul_assoc _ _ _))
        (equiv_trans (mul_congr (mul_comm _ _) (equiv_refl _)) (mul_assoc _ _ _))
    exact equiv_trans (add_congr reorder (ih (fun i => coefficients i.castSucc) (fun i => values i.castSucc)))
      (equiv_symm (mul_add _ _ _))

private theorem dot_congr_values (coefficients : Fin variables → Int) (first second : Fin variables → ConstructiveReal)
    (same : ∀ i, Equiv (first i) (second i)) :
    Equiv (realDot variables coefficients first) (realDot variables coefficients second) := by
  induction variables with
  | zero => exact equiv_refl _
  | succ variables ih =>
    exact add_congr (mul_congr (equiv_refl _) (same (Fin.last variables)))
      (ih (fun i => coefficients i.castSucc) (fun i => first i.castSucc) (fun i => second i.castSucc)
        (fun i => same i.castSucc))

/-- If every local logarithm equals its coordinate times a common
scale, the same statement holds of the monomial logarithm and the
associated linear form. -/
theorem scaled_realDot_log (monomial : PositiveMonomial variables) (weights : Fin variables → PositiveRatio)
    (scale : ConstructiveReal) (coordinates : Fin variables → ConstructiveReal)
    (scaled : ∀ i, Equiv (ExactLog.log (weights i)).interpret (mul scale (coordinates i))) :
    Equiv (ExactLog.log (monomial.evaluate weights)).interpret
      (mul scale (realDot variables monomial.coefficients coordinates)) :=
  equiv_trans (equiv_symm (realDot_log monomial weights))
    (equiv_trans (dot_congr_values _ _ _ scaled) (dot_scaled_values _ _ _))

/-- Turn an input's actual log weights into score coordinates.
One common positive rational lower bound on the scale supplies the
constructive reciprocal used only in the coverage proof. -/
def logCoordinates (weights : Fin variables → PositiveRatio) (scale : ConstructiveReal)
    (lower : PositiveRatio) (positive : LE (ofSignedRatio lower.toSignedRatio) scale) :
    Fin variables → ConstructiveReal :=
  fun i => mul (positiveInverse scale lower positive) (ExactLog.log (weights i)).interpret

theorem logCoordinates_scaled (weights : Fin variables → PositiveRatio) (scale : ConstructiveReal)
    (lower : PositiveRatio) (positive : LE (ofSignedRatio lower.toSignedRatio) scale) (i : Fin variables) :
    Equiv (ExactLog.log (weights i)).interpret (mul scale (logCoordinates weights scale lower positive i)) := by
  apply equiv_symm
  exact equiv_trans (equiv_symm (mul_assoc _ _ _))
    (equiv_trans (mul_congr (mul_positiveInverse scale lower positive) (equiv_refl _)) (one_mul _))

end PositiveMonomial
end Thesis.Probability
