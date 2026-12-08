import Thesis.Probability.ConstructiveUniformDerivative
import Thesis.Probability.ConstructiveUniformDerivativeReflection
import Thesis.Probability.ConstructiveRealDifferenceLimits

/-!
# Estimates from a bounded second derivative

The existing constructive partition estimate bounds a secant using a
uniform derivative. Applying it twice bounds a function that vanishes
along with its first derivative at the base point. The endpoint remains
an admitted real and the proof does not select a mean-value point.
-/

namespace Thesis.Probability.ConstructiveReal.UniformDerivativeWithin

open ConstructiveReal

/-- If `f(a)=f'(a)=0` and `0≤f''≤M` on `[a,b]`, then
`0≤f(b)≤(b-a)^2 M`. This deliberately uses the coarser rectangle bound.
For a Taylor remainder the curvature bound itself shrinks with the
interval, so this is enough to get the required power of its width. -/
theorem second_derivative_bound
    {domain : ConstructiveReal → Prop} {f derivative curvature : ∀ x, domain x → ConstructiveReal}
    (first : UniformDerivativeWithin domain f derivative)
    (second : UniformDerivativeWithin domain derivative curvature)
    (a b bound : ConstructiveReal) (ordered : LE a b) (width : LE (sub b a) one)
    (admitted : ∀ x, LE a x → LE x b → domain x)
    (vanishes : Equiv (f a (admitted a (le_refl a) ordered)) zero)
    (stationary : Equiv (derivative a (admitted a (le_refl a) ordered)) zero)
    (curved : ∀ x hx, LE a x → LE x b → LE zero (curvature x hx) ∧ LE (curvature x hx) bound) :
    let delta := sub b a
    let result := f b (admitted b ordered (le_refl b))
    LE zero result ∧ LE result (mul delta (mul delta bound)) := by
  let ha := admitted a (le_refl a) ordered
  let delta := sub b a
  have boundPositive := le_trans (curved a ha (le_refl a) ordered).1 (curved a ha (le_refl a) ordered).2
  have contracting : ∀ x hx, LE a x → LE x b →
      LE zero (derivative x hx) ∧ LE (derivative x hx) (mul delta bound) := by
    intro x hx above below
    have interval (y) (ay : LE a y) (yx : LE y x) : domain y := admitted y ay (le_trans yx below)
    have smaller : LE (sub x a) delta := add_le_add below (le_refl (ConstructiveReal.neg a))
    have widthX := le_trans smaller width
    have fromBelow := second.lower_bound a x zero above widthX interval
      (fun y hy ay yx => (curved y hy ay (le_trans yx below)).1)
    have fromAbove := second.upper_bound a x bound above widthX interval
      (fun y hy ay yx => (curved y hy ay (le_trans yx below)).2)
    have lowerZero := equiv_trans (add_congr stationary (mul_zero (sub x a))) (add_zero zero)
    have upperStart := equiv_trans (add_congr stationary (equiv_refl (mul (sub x a) bound))) (zero_add _)
    exact ⟨(le_congr lowerZero (equiv_refl _)).mp fromBelow,
      le_trans ((le_congr (equiv_refl _) upperStart).mp fromAbove)
        (mul_le_mul_nonnegative_right boundPositive smaller)⟩
  have fromBelow := first.lower_bound a b zero ordered width admitted
    (fun x hx above below => (contracting x hx above below).1)
  have fromAbove := first.upper_bound a b (mul delta bound) ordered width admitted
    (fun x hx above below => (contracting x hx above below).2)
  exact ⟨(le_congr (equiv_trans (add_congr vanishes (mul_zero _)) (add_zero zero)) (equiv_refl _)).mp fromBelow,
    (le_congr (equiv_refl _) (equiv_trans (add_congr vanishes (equiv_refl _)) (zero_add _))).mp fromAbove⟩

/-- The same estimate when the stationary point is the upper endpoint.
Reflection reverses the first derivative and preserves the second. -/
theorem second_derivative_bound_left
    {domain : ConstructiveReal → Prop} {f derivative curvature : ∀ x, domain x → ConstructiveReal}
    (first : UniformDerivativeWithin domain f derivative)
    (second : UniformDerivativeWithin domain derivative curvature)
    (a b bound : ConstructiveReal) (ordered : LE a b) (width : LE (sub b a) one)
    (admitted : ∀ x, LE a x → LE x b → domain x)
    (vanishes : Equiv (f b (admitted b ordered (le_refl b))) zero)
    (stationary : Equiv (derivative b (admitted b ordered (le_refl b))) zero)
    (curved : ∀ x hx, LE a x → LE x b → LE zero (curvature x hx) ∧ LE (curvature x hx) bound) :
    let delta := sub b a
    let result := f a (admitted a (le_refl a) ordered)
    LE zero result ∧ LE result (mul delta (mul delta bound)) := by
  let center := ConstructiveReal.add a b
  let mirror := fun x => sub center x
  have atLeft : Equiv (mirror a) b := add_sub_cancel a b
  have atRight : Equiv (mirror b) a :=
    equiv_trans (add_congr (add_comm a b) (equiv_refl (ConstructiveReal.neg b))) (add_sub_cancel b a)
  have reverse {x y : ConstructiveReal} (compare : LE x y) : LE (mirror y) (mirror x) :=
    add_le_add (le_refl center) ((neg_le_neg_iff x y).mpr compare)
  have lower (x : ConstructiveReal) (_above : LE a x) (below : LE x b) : LE a (mirror x) :=
    (le_congr atRight (equiv_refl _)).mp (reverse below)
  have upper (x : ConstructiveReal) (above : LE a x) (_below : LE x b) : LE (mirror x) b :=
    (le_congr (equiv_refl _) atLeft).mp (reverse above)
  have reflectedDomain (x : ConstructiveReal) (above : LE a x) (below : LE x b) : domain (mirror x) :=
    admitted _ (lower x above below) (upper x above below)
  let firstMirror := first.reflect center
  let secondMirror := ((second.reflect center).neg).slope_congr (fun _ _ => neg_neg _)
  have valueZero : Equiv (f (mirror a) (reflectedDomain a (le_refl a) ordered)) zero :=
    equiv_trans (first.congr _ _ _ _ atLeft) vanishes
  have slopeZero : Equiv (ConstructiveReal.neg (derivative (mirror a)
      (reflectedDomain a (le_refl a) ordered))) zero :=
    equiv_trans (neg_congr (equiv_trans (second.congr _ _ _ _ atLeft) stationary))
      (equiv_symm (ofSignedRatio_neg SignedRatio.zero))
  have result := firstMirror.second_derivative_bound secondMirror a b bound ordered width reflectedDomain
    valueZero slopeZero (fun x hx above below => curved (mirror x) hx (lower x above below) (upper x above below))
  have reflected : Equiv (f (mirror b) (reflectedDomain b ordered (le_refl b)))
      (f a (admitted a (le_refl a) ordered)) := first.congr _ _ _ _ atRight
  exact ⟨(le_congr (equiv_refl _) reflected).mp result.1,
    (le_congr reflected (equiv_refl _)).mp result.2⟩

end Thesis.Probability.ConstructiveReal.UniformDerivativeWithin
