import Thesis.Probability.ConstructiveRealPolynomialExpression
import Thesis.Probability.ConstructiveRealOrderedRing

/-!
The acceptance condition supplies a rejection upper bound. These
inequalities compare a quadratic-plus-cubic polynomial evaluated at
actual rejection with its value at that upper bound, even if the
cubic coefficient is negative.
-/

namespace Thesis.Probability.ConstructiveReal

private def rat (num : Int) : ConstructiveReal := ofSignedRatio ⟨num,1,by decide⟩

private abbrev Expr := RationalPolynomial.Expression
private def c (n : Nat) (num : Int) : Expr n := .constant ⟨num,1,by decide⟩
private def sq {n : Nat} (x : Expr n) : Expr n := .mul x x
private def cb {n : Nat} (x : Expr n) : Expr n := .mul x (sq x)

private def square (x : ConstructiveReal) := mul x x
private def cube (x : ConstructiveReal) := mul x (square x)

/-- A polynomial of the relevant form without any sign assumption
on its cubic coefficient. -/
def quadraticCubic (A B d : ConstructiveReal) : ConstructiveReal :=
  add (mul A (square d)) (mul B (cube d))

private theorem difference_bounds (x y : ConstructiveReal) (positive : LE zero x) (ordered : LE x y) :
    let d₂ := sub (square y) (square x)
    let d₃ := sub (cube y) (cube x)
    LE zero d₂ ∧ LE zero d₃ ∧ LE d₃ (mul (mul (rat 3) y) d₂) ∧
      LE d₂ (mul (mul (rat 2) y) (sub y x)) := by
  let d₂ := sub (square y) (square x)
  let d₃ := sub (cube y) (cube x)
  let increment := sub y x
  let sum := add (add (square y) (mul y x)) (square x)
  have increase : LE zero increment := (zero_le_sub_iff _ _).mpr ordered
  have yPos := le_trans positive ordered
  have squares := square_le_square positive ordered
  have nonneg₂ : LE zero d₂ := (zero_le_sub_iff _ _).mpr squares
  have nonneg₃ : LE zero d₃ := (zero_le_sub_iff _ _).mpr
    (mul_le_mul ordered squares positive (square_nonnegative y))
  let a : Expr 2 := .coordinate 0
  let b : Expr 2 := .coordinate 1
  let sums := RationalPolynomial.Expression.add (.add (sq b) (.mul b a)) (sq a)
  let reads := fun i : Fin 2 => if i.val = 0 then x else y
  have cast₃ : Equiv d₃ (mul increment sum) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.sub (cb b) (cb a))
      (.mul (.sub b a) sums) (by decide +kernel) reads
  have convert : Equiv (mul (mul (rat 3) y) d₂) (mul increment (mul (mul (rat 3) y) (add y x))) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.mul (.mul (c 2 3) b) (.sub (sq b) (sq a)))
      (.mul (.sub b a) (.mul (.mul (c 2 3) b) (.add b a))) (by decide +kernel) reads
  have merge : Equiv (add (add (square y) (square y)) (square y)) (mul (mul (rat 3) y) y) :=
    RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.add (sq b) (sq b)) (sq b)) (.mul (.mul (c 2 3) b) b) (by decide +kernel) reads
  have triple : LE sum (mul (mul (rat 3) y) y) :=
    (le_congr (equiv_refl _) merge).mp (add_le_add (add_le_add (le_refl _) (mul_le_mul_nonnegative yPos ordered)) squares)
  have factor : LE zero (mul (rat 3) y) := mul_nonnegative
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) yPos
  have yGrow : LE y (add y x) :=
    (le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl _) positive)
  have multiple : LE d₃ (mul (mul (rat 3) y) d₂) :=
    (le_congr (equiv_symm cast₃) (equiv_symm convert)).mp
      (mul_le_mul_nonnegative increase (le_trans triple (mul_le_mul_nonnegative factor yGrow)))
  have collect₂ : Equiv d₂ (mul (add y x) increment) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.sub (sq b) (sq a))
      (.mul (.add b a) (.sub b a)) (by decide +kernel) reads
  have twice : Equiv (add y y) (mul (rat 2) y) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.add b b)
      (.mul (c 2 2) b) (by decide +kernel) reads
  have sharp₂ := (le_congr (equiv_symm collect₂) (equiv_refl _)).mp (mul_le_mul_nonnegative_right increase
    ((le_congr (equiv_refl _) twice).mp (add_le_add (le_refl y) ordered)))
  exact ⟨nonneg₂,nonneg₃,multiple,sharp₂⟩

/-- This lower bound on the derivative-free differences suffices for
monotonicity even when `B` is negative. -/
theorem quadraticCubic_mono_of_bound (A B bound x y : ConstructiveReal)
    (positive : LE zero x) (ordered : LE x y)
    (lowerCubic : LE (neg bound) B) (boundNonneg : LE zero bound)
    (small : LE (mul bound (mul (rat 3) y)) A) :
    LE (quadraticCubic A B x) (quadraticCubic A B y) := by
  let d₂ := sub (square y) (square x)
  let d₃ := sub (cube y) (cube x)
  obtain ⟨d2Pos,d3Pos,third,_⟩ := difference_bounds x y positive ordered
  have left := mul_le_mul_nonnegative_right d2Pos small
  have right := mul_le_mul_nonnegative boundNonneg third
  have compare : LE (mul bound d₃) (mul A d₂) :=
    le_trans ((le_congr (equiv_refl _) (equiv_symm (mul_assoc _ _ _))).mp right) left
  have compensate : LE (neg (mul A d₂)) (mul B d₃) :=
    le_trans ((neg_le_neg_iff _ _).mpr compare)
      ((le_congr (neg_mul _ _) (equiv_refl _)).mp (mul_le_mul_nonnegative_right d3Pos lowerCubic))
  have gap := add_le_add (le_refl (mul A d₂)) compensate
  have form : Equiv (sub (quadraticCubic A B y) (quadraticCubic A B x))
      (add (mul A d₂) (mul B d₃)) := by
    let a : Expr 4 := .coordinate 0
    let b : Expr 4 := .coordinate 1
    let u : Expr 4 := .coordinate 2
    let v : Expr 4 := .coordinate 3
    let polynomial := fun (t : Expr 4) => RationalPolynomial.Expression.add (.mul a (sq t)) (.mul b (cb t))
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub (polynomial v) (polynomial u))
      (.add (.mul a (.sub (sq v) (sq u))) (.mul b (.sub (cb v) (cb u)))) (by decide +kernel)
      (fun i => if i.val = 0 then A else if i.val = 1 then B else if i.val = 2 then x else y)
  exact (zero_le_sub_iff _ _).mp ((le_congr (add_neg _) (equiv_symm form)).mp gap)

/-- A cubic polynomial evaluated within `y³` of the budget loses at
most a stated fourth-order error. Only an upper bound on the cubic
coefficient is needed in this direction. -/
theorem quadraticCubic_interpolate (A B bound x y : ConstructiveReal)
    (positive : LE zero x) (ordered : LE x y) (unit : LE y one)
    (near : LE (sub y x) (cube y)) (aPos : LE zero A) (bPos : LE zero bound) (upperCubic : LE B bound) :
    LE (quadraticCubic A B y)
      (add (quadraticCubic A B x) (mul (add (mul (rat 2) A) (mul (rat 6) bound)) (square (square y)))) := by
  let d₂ := sub (square y) (square x)
  let d₃ := sub (cube y) (cube x)
  let q := square (square y)
  let err := mul (add (mul (rat 2) A) (mul (rat 6) bound)) q
  have yPos := le_trans positive ordered
  obtain ⟨squarePos,cubePos,cubeBound,squareBound⟩ := difference_bounds x y positive ordered
  let v : Expr 1 := .coordinate 0
  have twoyPos : LE zero (mul (rat 2) y) := mul_nonnegative
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) yPos
  have squareFactor : Equiv (mul (mul (rat 2) y) (cube y)) (mul (rat 2) q) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.mul (.mul (c 1 2) v) (cb v))
      (.mul (c 1 2) (sq (sq v))) (by decide +kernel) (fun _ => y)
  have second := le_trans squareBound ((le_congr (equiv_refl _) squareFactor).mp (mul_le_mul_nonnegative twoyPos near))
  have threePos : LE zero (mul (rat 3) y) := mul_nonnegative
    ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) yPos
  have threeLe : LE (mul (rat 3) y) (rat 3) :=
    (le_congr (equiv_refl _) (mul_one _)).mp (mul_le_mul_nonnegative
      ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) unit)
  have cubeFactor : Equiv (mul (rat 3) (mul (rat 2) q)) (mul (rat 6) q) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.mul (c 1 3) (.mul (c 1 2) v))
      (.mul (c 1 6) v) (by decide +kernel) (fun _ => q)
  have third : LE d₃ (mul (rat 6) q) := le_trans cubeBound
    (le_trans (mul_le_mul_nonnegative threePos second) ((le_congr (equiv_refl _) cubeFactor).mp
      (mul_le_mul_nonnegative_right (mul_nonnegative
        ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) (square_nonnegative (square y))) threeLe)))
  have raw := add_le_add (mul_le_mul_nonnegative aPos second)
    (le_trans (mul_le_mul_nonnegative_right cubePos upperCubic) (mul_le_mul_nonnegative bPos third))
  let a : Expr 4 := .coordinate 0
  let b : Expr 4 := .coordinate 1
  let u : Expr 4 := .coordinate 2
  let v : Expr 4 := .coordinate 3
  let polynomial := fun (t : Expr 4) => RationalPolynomial.Expression.add (.mul a (sq t)) (.mul b (cb t))
  have left : Equiv (sub (quadraticCubic A B y) (quadraticCubic A B x)) (add (mul A d₂) (mul B d₃)) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.sub (polynomial v) (polynomial u))
      (.add (.mul a (.sub (sq v) (sq u))) (.mul b (.sub (cb v) (cb u)))) (by decide +kernel)
      (fun i => if i.val = 0 then A else if i.val = 1 then B else if i.val = 2 then x else y)
  have right : Equiv (add (mul A (mul (rat 2) q)) (mul bound (mul (rat 6) q))) err :=
    RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.mul (.coordinate 0) (.mul (c 3 2) (.coordinate 2)))
        (.mul (.coordinate 1) (.mul (c 3 6) (.coordinate 2))))
      (.mul (.add (.mul (c 3 2) (.coordinate 0)) (.mul (c 3 6) (.coordinate 1))) (.coordinate 2))
      (by decide +kernel) (fun i => if i.val = 0 then A else if i.val = 1 then bound else q)
  have gap := (le_congr (equiv_symm left) right).mp raw
  have moved := add_le_add gap (le_refl (quadraticCubic A B x))
  have rearranged : Equiv (add (sub (quadraticCubic A B y) (quadraticCubic A B x)) (quadraticCubic A B x))
      (quadraticCubic A B y) :=
    equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (equiv_trans (add_comm _ _) (add_neg _)))
      (add_zero _))
  exact (le_congr rearranged (add_comm _ _)).mp moved

end Thesis.Probability.ConstructiveReal
