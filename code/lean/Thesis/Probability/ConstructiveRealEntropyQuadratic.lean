import Thesis.Probability.ConstructiveRealEntropyTaylor

/-!
Quadratic error bounds for normalized finite Shannon entropy. The
cubic correction is controlled cell by cell, and averaging keeps the
error independent of the number of cells. Natural entropy units are
used throughout these calculations.
-/

namespace Thesis.Probability.ConstructiveReal.EntropyTaylor

open ConstructiveReal Distros

private def rational (num : Int) (den : Nat := 1) (positive : 0 < den := by decide) : ConstructiveReal :=
  ofSignedRatio ⟨num, den, positive⟩

private def half := rational 1 2
private def square (x : ConstructiveReal) := mul x x
private def cube (x : ConstructiveReal) := mul x (square x)

private abbrev Expr := RationalPolynomial.Expression
private def c (n : Nat) (num : Int) (den : Nat := 1) (positive : 0 < den := by decide) : Expr n :=
  .constant ⟨num, den, positive⟩
private def sq {n : Nat} (x : Expr n) : Expr n := .mul x x

/-- Count-weighted average of a quantity over a nonempty finite list. -/
def average (cells : List A) (nonempty : 0 < cells.length) (term : A → ConstructiveReal) : ConstructiveReal :=
  mul (rational 1 cells.length nonempty) (listSum (cells.map term))

/-- The second-order term in the entropy deficit in natural units.
In unscaled probability units it is `N/2` times the sum of squared
differences from uniform. -/
def uniformQuadratic [DecidableEq A] (grid : EntropyGrid A) (nonempty : 0 < grid.cells.length)
    (law : Distro A) : ConstructiveReal :=
  average grid.cells nonempty (fun cell =>
    mul (square (normalizedDeviation grid.cells.length (law.pmf cell))) half)

private theorem average_upper (cells : List A) (nonempty : 0 < cells.length)
    (term : A → ConstructiveReal) (bound : ConstructiveReal) (bounded : ∀ cell ∈ cells, LE (term cell) bound) :
    LE (average cells nonempty term) bound := by
  let inverse := rational 1 cells.length nonempty
  let size := rational (Int.ofNat cells.length)
  have nonneg : LE zero inverse := (ofSignedRatio_le_iff _ _).mpr
    ((SignedRatio.zero_le_iff_nonnegative _).mpr (show (0 : Int) ≤ 1 from by decide))
  have inverseNorm : Equiv (mul inverse size) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    simp only [SignedRatio.Equiv, SignedRatio.mul, SignedRatio.one, Nat.mul_one, Int.natCast_one,
      Int.one_mul, Int.mul_one]
    rfl
  have monotone := mul_le_mul_nonnegative nonneg (listSum_map_mono cells term (fun _ => bound) bounded)
  exact (le_congr (equiv_refl _) (equiv_trans (mul_congr (equiv_refl _) (listSum_const cells bound))
    (equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans (mul_congr inverseNorm (equiv_refl _)) (one_mul _))))).mp monotone

private theorem average_add (cells : List A) (nonempty : 0 < cells.length) (left right : A → ConstructiveReal) :
    Equiv (average cells nonempty (fun cell => add (left cell) (right cell)))
      (add (average cells nonempty left) (average cells nonempty right)) :=
  equiv_trans (mul_congr (equiv_refl _) (listSum_map_add cells left right)) (mul_add _ _ _)

private def cubicAllowance (radius : ConstructiveReal) := mul (rational 2) (cube radius)

/-- The signed cubic term has absolute size at most `2 r³` at each
cell. This bound uses only rational constants and a two-sided enclosure. -/
private theorem cubic_bounded (size : Nat) (mass : QProb) (radius : ConstructiveReal)
    (nonnegative : LE zero radius) (lower : LE (sub half radius) (scaledCell size mass))
    (upper : LE (scaledCell size mass) (add half radius)) :
    let third := mul (cube (normalizedDeviation size mass)) (rational 1 6)
    LE third (cubicAllowance radius) ∧ LE (neg third) (cubicAllowance radius) := by
  let t := normalizedDeviation size mass
  let width := mul radius (rational 2)
  have twoNonnegative : LE zero (rational 2) := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have wpos := mul_nonnegative nonnegative twoNonnegative
  have sixth : LE zero (rational 1 6) := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have enlarge : LE (rational 1 6) (rational 1 4) := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have doubled := normalizedDeviation_bounds size mass radius lower upper
  have twice := square_le_of_two_sided doubled.1 doubled.2
  have bound (z : ConstructiveReal) (order : LE z width) :
      LE (mul (mul z (square t)) (rational 1 6)) (cubicAllowance radius) := by
    have product := le_trans (mul_le_mul_nonnegative_right (square_nonnegative t) order)
      (mul_le_mul_nonnegative wpos twice)
    have order := le_trans (mul_le_mul_nonnegative_right sixth product)
      (mul_le_mul_nonnegative (mul_nonnegative wpos (square_nonnegative width)) enlarge)
    have collapse : Equiv (mul (cube width) (rational 1 4)) (cubicAllowance radius) := by
      let v : Expr 1 := .coordinate 0
      let w := RationalPolynomial.Expression.mul v (c 1 2)
      exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul (.mul w (sq w)) (c 1 1 4))
        (.mul (c 1 2) (.mul v (sq v))) (by decide +kernel) (fun _ => radius)
    exact (le_congr (equiv_refl _) collapse).mp order
  refine ⟨bound t doubled.1, ?_⟩
  have rotate := equiv_trans (equiv_symm (neg_mul (cube t) (rational 1 6)))
    (mul_congr (equiv_symm (neg_mul t (square t))) (equiv_refl _))
  exact (le_congr (equiv_symm rotate) (equiv_refl _)).mp (bound (neg t) doubled.2)

/-- With rescaled cell radius `r ≤ 1/4`, the natural entropy deficit
differs from its quadratic term by at most `2 r³` below and `10 r³`
above. The asymmetric constants retain the sign of the fourth-order
remainder and are uniform in the number of cells. -/
theorem uniformQuadratic_bounds [DecidableEq A] (grid : EntropyGrid A) (nonempty : 0 < grid.cells.length)
    (law : Distro A) (support : law.AlmostSurely (fun cell => cell ∈ grid.cells))
    (radius : ConstructiveReal) (nonnegative : LE zero radius) (small : LE radius (rational 1 4))
    (close : ∀ cell ∈ grid.cells, 0 < (law.pmf cell).num ∧
      LE (sub half radius) (scaledCell grid.cells.length (law.pmf cell)) ∧
      LE (scaledCell grid.cells.length (law.pmf cell)) (add half radius)) :
    let deficit := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty))
      (law.entropy grid support)).interpret lnTwo
    let approx := uniformQuadratic grid nonempty law
    LE (sub approx (cubicAllowance radius)) deficit ∧
      LE deficit (add approx (mul (rational 10) (cube radius))) := by
  let t := fun cell => normalizedDeviation grid.cells.length (law.pmf cell)
  let quadratic := fun cell => mul (square (t cell)) half
  let cubic := fun cell => mul (cube (t cell)) (rational 1 6)
  let qa := uniformQuadratic grid nonempty law
  let low := cubicAllowance radius
  let top := mul (rational 10) (cube radius)
  let rest := mul radius (mul radius (mul (rational 32) (square radius)))
  let bump := average grid.cells nonempty (fun cell => neg (cubic cell))
  have expansion : Equiv (uniformTaylor grid nonempty law) (add qa bump) :=
    average_add grid.cells nonempty quadratic (fun cell => neg (cubic cell))
  have cellBounds (cell : A) (listed : cell ∈ grid.cells) :=
    cubic_bounded grid.cells.length (law.pmf cell) radius nonnegative
      (close cell listed).2.1 (close cell listed).2.2
  have bumpHigh : LE bump low := average_upper grid.cells nonempty _ _ (fun cell listed => (cellBounds cell listed).2)
  have bumpLow : LE (neg low) bump := by
    have upper := average_upper grid.cells nonempty cubic low (fun cell listed => (cellBounds cell listed).1)
    have negSum (cells : List A) :
        Equiv (neg (listSum (cells.map cubic))) (listSum (cells.map fun cell => neg (cubic cell))) := by
      induction cells with
      | nil => exact equiv_symm (neg_unique zero zero (add_zero zero))
      | cons head tail ih =>
        exact equiv_trans (neg_add _ _) (add_congr (equiv_refl _) ih)
    have matched : Equiv (neg (average grid.cells nonempty cubic)) bump :=
      equiv_trans (equiv_symm (mul_neg _ _)) (mul_congr (equiv_refl _) (negSum grid.cells))
    exact (le_congr (equiv_refl _) matched).mp ((neg_le_neg_iff _ _).mpr upper)
  have remainderHigh : LE rest (mul (rational 8) (cube radius)) := by
    let v : Expr 1 := .coordinate 0
    have left : Equiv rest (mul (mul (rational 32) (cube radius)) radius) :=
      RationalPolynomial.Expression.equalityCheck_sound_real (.mul v (.mul v (.mul (c 1 32) (sq v))))
        (.mul (.mul (c 1 32) (.mul v (sq v))) v) (by decide +kernel) (fun _ => radius)
    have right : Equiv (mul (mul (rational 32) (cube radius)) (rational 1 4)) (mul (rational 8) (cube radius)) :=
      RationalPolynomial.Expression.equalityCheck_sound_real (.mul (.mul (c 1 32) (.mul v (sq v))) (c 1 1 4))
        (.mul (c 1 8) (.mul v (sq v))) (by decide +kernel) (fun _ => radius)
    have coefficient : LE zero (mul (rational 32) (cube radius)) :=
      mul_nonnegative ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel))
        (mul_nonnegative nonnegative (square_nonnegative radius))
    exact (le_congr (equiv_symm left) right).mp (mul_le_mul_nonnegative coefficient small)
  have allowance : Equiv (add low (mul (rational 8) (cube radius))) top := by
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.mul (c 1 2) (.mul v (sq v))) (.mul (c 1 8) (.mul v (sq v))))
      (.mul (c 1 10) (.mul v (sq v))) (by decide +kernel) (fun _ => radius)
  have original := uniformTaylor_bounds grid nonempty law support radius nonnegative small close
  have lowOrder := (le_congr (equiv_refl _) (equiv_symm expansion)).mp (add_le_add (le_refl qa) bumpLow)
  have upperOrder := (le_congr (add_congr (equiv_symm expansion) (equiv_refl _))
      (equiv_trans (add_assoc _ _ _) (add_congr (equiv_refl _) allowance))).mp
      (add_le_add (add_le_add (le_refl qa) bumpHigh) remainderHigh)
  exact ⟨le_trans lowOrder original.1, le_trans original.2 upperOrder⟩

/-- A coarse bound on the quadratic term itself, uniform over the cells.
Combined with the preceding Taylor enclosure this is the initial
control on the entropy lost by reading only the modal word. -/
theorem uniformQuadratic_le_radius [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A) (radius : ConstructiveReal)
    (close : ∀ cell ∈ grid.cells,
      LE (sub half radius) (scaledCell grid.cells.length (law.pmf cell)) ∧
      LE (scaledCell grid.cells.length (law.pmf cell)) (add half radius)) :
    LE (uniformQuadratic grid nonempty law) (mul (rational 2) (square radius)) := by
  apply average_upper
  intro cell listed
  have both := normalizedDeviation_bounds grid.cells.length (law.pmf cell) radius (close cell listed).1 (close cell listed).2
  have half_le : LE zero half := (ofSignedRatio_le_iff _ _).mpr (by decide +kernel)
  have coarse := mul_le_mul_nonnegative_right half_le
    (square_le_of_two_sided both.1 both.2)
  have collapse : Equiv (mul (square (mul radius (rational 2))) half) (mul (rational 2) (square radius)) := by
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul (sq (.mul v (c 1 2))) (c 1 1 2))
      (.mul (c 1 2) (sq v)) (by decide +kernel) (fun _ => radius)
  exact (le_congr (equiv_refl _) collapse).mp coarse

/-- A direct quadratic bound, used before any information about the
distribution of rejected mass among modal cells is available. -/
theorem uniformDeficit_le_radius_square [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ grid.cells))
    (error : QProb) (small : QProb.LE (QProb.mul ⟨grid.cells.length, 2, by decide⟩ error) ⟨1, 4, by decide⟩)
    (close : ∀ cell ∈ grid.cells,
      QProb.LE (law.pmf cell) (QProb.add ⟨1, grid.cells.length, nonempty⟩ error) ∧
      QProb.LE ⟨1, grid.cells.length, nonempty⟩ (QProb.add (law.pmf cell) error)) :
    let radius := scaledCell grid.cells.length error
    let deficit := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty))
      (law.entropy grid support)).interpret lnTwo
    LE deficit (mul (rational 5) (square radius)) := by
  let radius := scaledCell grid.cells.length error
  obtain ⟨nonnegative, narrow, geometry⟩ := scaledCell_bounds_of_mass_error grid nonempty law error small close
  have original := (uniformQuadratic_bounds grid nonempty law support radius nonnegative narrow geometry).2
  have variance := uniformQuadratic_le_radius grid nonempty law radius (fun cell listed => (geometry cell listed).2)
  have cubic : LE (mul (rational 10) (cube radius)) (mul (rational 3) (square radius)) := by
    have threshold : LE radius (rational 3 10) :=
      le_trans narrow ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel))
    have nonneg : LE zero (mul (rational 10) (square radius)) :=
      mul_nonnegative ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel)) (square_nonnegative radius)
    let v : Expr 1 := .coordinate 0
    have first : Equiv (mul (rational 10) (cube radius)) (mul (mul (rational 10) (square radius)) radius) :=
      RationalPolynomial.Expression.equalityCheck_sound_real (.mul (c 1 10) (.mul v (sq v)))
        (.mul (.mul (c 1 10) (sq v)) v) (by decide +kernel) (fun _ => radius)
    have last : Equiv (mul (mul (rational 10) (square radius)) (rational 3 10))
        (mul (rational 3) (square radius)) :=
      RationalPolynomial.Expression.equalityCheck_sound_real (.mul (.mul (c 1 10) (sq v)) (c 1 3 10))
        (.mul (c 1 3) (sq v)) (by decide +kernel) (fun _ => radius)
    exact (le_congr (equiv_symm first) last).mp (mul_le_mul_nonnegative nonneg threshold)
  have merge : Equiv (add (mul (rational 2) (square radius))
      (mul (rational 3) (square radius))) (mul (rational 5) (square radius)) := by
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.mul (c 1 2) (sq v)) (.mul (c 1 3) (sq v))) (.mul (c 1 5) (sq v)) (by decide +kernel) (fun _ => radius)
  exact le_trans original ((le_congr (equiv_refl _) merge).mp (add_le_add variance cubic))

/-- Exact rational cell comparisons also give the quadratic enclosure
with an explicit cubic error. -/
theorem uniformQuadratic_bounds_of_mass_error [DecidableEq A] (grid : EntropyGrid A)
    (nonempty : 0 < grid.cells.length) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ grid.cells))
    (error : QProb) (small : QProb.LE (QProb.mul ⟨grid.cells.length, 2, by decide⟩ error) ⟨1, 4, by decide⟩)
    (close : ∀ cell ∈ grid.cells,
      QProb.LE (law.pmf cell) (QProb.add ⟨1, grid.cells.length, nonempty⟩ error) ∧
      QProb.LE ⟨1, grid.cells.length, nonempty⟩ (QProb.add (law.pmf cell) error)) :
    let radius := scaledCell grid.cells.length error
    let deficit := mul (ExactLog.sub (ExactLog.log (PositiveRatio.ofNat grid.cells.length nonempty))
      (law.entropy grid support)).interpret lnTwo
    let approx := uniformQuadratic grid nonempty law
    LE (sub approx (cubicAllowance radius)) deficit ∧
      LE deficit (add approx (mul (rational 10) (cube radius))) := by
  obtain ⟨nonnegative, narrow, geometry⟩ := scaledCell_bounds_of_mass_error grid nonempty law error small close
  exact uniformQuadratic_bounds grid nonempty law support (scaledCell grid.cells.length error) nonnegative narrow geometry

/-- A common rational displacement bound controls the effect on the
quadratic entropy term. Each difference of squares is bounded by the
error times the sum of the two displacement bounds. The same constant
then bounds their average. -/
theorem average_quadratic_le_of_perturbation (cells : List A) (nonempty : 0 < cells.length)
    (actual nominal : A → SignedRatio) (maxActual maxNominal error : QProb)
    (actualBound : ∀ cell ∈ cells, QProb.LE (actual cell).magnitude maxActual)
    (nominalBound : ∀ cell ∈ cells, QProb.LE (nominal cell).magnitude maxNominal)
    (close : ∀ cell ∈ cells, QProb.LE (SignedRatio.sub (actual cell) (nominal cell)).magnitude error) :
    let term := fun (t : SignedRatio) => mul (square (ofSignedRatio t)) half
    let factor := ofSignedRatio (QProb.mul error (QProb.add maxActual maxNominal)).toSignedRatio
    LE (average cells nonempty (fun cell => term (actual cell)))
      (add (average cells nonempty (fun cell => term (nominal cell))) (mul factor half)) := by
  let factor := QProb.mul error (QProb.add maxActual maxNominal)
  let allowance := mul (ofSignedRatio factor.toSignedRatio) half
  let term := fun (t : SignedRatio) => mul (square (ofSignedRatio t)) half
  have point (cell : A) (listed : cell ∈ cells) :
      LE (term (actual cell)) (add (term (nominal cell)) allowance) := by
    let a := actual cell
    let b := nominal cell
    have estimate := SignedRatio.product_error_bound a a b b error error maxNominal maxActual
      (close cell listed) (close cell listed) (nominalBound cell listed) (actualBound cell listed)
    have factorEq : QProb.Equiv (QProb.add (QProb.mul error maxActual) (QProb.mul maxNominal error)) factor :=
      QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.mul_comm _ _))
        (QProb.equiv_symm (QProb.mul_add_distrib _ _ _))
    have errorBound := QProb.le_congr (QProb.equiv_refl _) factorEq estimate
    have squared := ((SignedRatio.magnitude_sub_le_iff _ _ _).mp errorBound).1
    have realOrder := (ofSignedRatio_le_iff _ _).mpr squared
    have rewritten : LE (square (ofSignedRatio a))
        (add (square (ofSignedRatio b)) (ofSignedRatio factor.toSignedRatio)) :=
      (le_congr (equiv_symm (ofSignedRatio_mul _ _))
        (equiv_trans (equiv_symm (ofSignedRatio_add _ _))
          (add_congr (equiv_symm (ofSignedRatio_mul _ _)) (equiv_refl _)))).mp realOrder
    exact (le_congr (equiv_refl _) (add_mul _ _ _)).mp
      (mul_le_mul_nonnegative_right ((ofSignedRatio_le_iff _ _).mpr (by decide +kernel : SignedRatio.LE SignedRatio.zero ⟨1,2,by decide⟩))
        rewritten)
  let invSize := rational 1 cells.length nonempty
  have positive : LE zero invSize := (ofSignedRatio_le_iff _ _).mpr
    ((SignedRatio.zero_le_iff_nonnegative _).mpr (show (0 : Int) ≤ 1 from by decide))
  have compared := mul_le_mul_nonnegative positive (listSum_map_mono cells (fun cell => term (actual cell))
    (fun cell => add (term (nominal cell)) allowance) point)
  have flattened := (le_congr (equiv_refl _) (average_add cells nonempty _ _)).mp compared
  exact le_trans flattened (add_le_add (le_refl _) (average_upper cells nonempty _ _ (fun _ _ => le_refl _)))

end Thesis.Probability.ConstructiveReal.EntropyTaylor
