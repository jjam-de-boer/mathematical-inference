import Thesis.Probability.ConstructiveUniformDerivative
import Thesis.Probability.ConstructiveRealPolynomialExpression
import Thesis.Probability.ConstructiveRealDistanceAlgebra
import Thesis.Probability.ConstructiveRealDifferenceLimits

/-!
# Uniform differentiation through a reflection

The map (x mapsto c-x) preserves the rational distance bound and
negates increments. A uniform derivative therefore passes through
this map with the same modulus and the negated slope. The application
to the probability complement (1-x) supplies one common schedule
for both logarithms in a binary cross-entropy calculation.
-/

namespace Thesis.Probability.ConstructiveReal

private theorem reflected_increment (center x y : ConstructiveReal) :
    Equiv (sub (sub center y) (sub center x)) (neg (sub y x)) := by
  let c : RationalPolynomial.Expression 3 := .coordinate 0
  let initial : RationalPolynomial.Expression 3 := .coordinate 1
  let final : RationalPolynomial.Expression 3 := .coordinate 2
  refine equiv_trans (RationalPolynomial.Expression.equalityCheck_sound_real
    (.sub (.sub c final) (.sub c initial)) (.sub (.constant SignedRatio.zero) (.sub final initial)) (by decide +kernel)
    (fun i => match i.val with | 0 => center | 1 => x | _ => y)) ?_
  exact zero_add _

namespace UniformDerivativeWithin

/-- Compose with a reflection, retaining the original derivative modulus. -/
def reflect {domain : ConstructiveReal → Prop} {f slope : ∀ x, domain x → ConstructiveReal}
    (derivative : UniformDerivativeWithin domain f slope) (center : ConstructiveReal) :
    UniformDerivativeWithin (fun x => domain (sub center x))
      (fun x admitted => f (sub center x) admitted)
      (fun x admitted => ConstructiveReal.neg (slope (sub center x) admitted)) where
  congr x y hx hy same :=
    derivative.congr _ _ hx hy (add_congr (equiv_refl center) (neg_congr same))
  modulus := derivative.modulus
  remainder epsilon radius small x hx y hy close := by
    have reflected := (within_add_left_iff radius.toQProb center (ConstructiveReal.neg x)
      (ConstructiveReal.neg y)).mpr (within_neg close)
    have initial := derivative.remainder epsilon radius small (sub center x) hx (sub center y) hy reflected
    have slopeTerm : Equiv
        (mul (sub (sub center y) (sub center x)) (slope (sub center x) hx))
        (mul (sub y x) (ConstructiveReal.neg (slope (sub center x) hx))) :=
      equiv_trans (mul_congr (reflected_increment center x y) (equiv_refl _))
        (equiv_trans (neg_mul _ _) (equiv_symm (mul_neg _ _)))
    exact (within_congr (equiv_refl _) (add_congr (equiv_refl _) slopeTerm)).mp initial

end UniformDerivativeWithin
end Thesis.Probability.ConstructiveReal
