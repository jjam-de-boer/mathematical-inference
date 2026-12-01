import Thesis.Probability.ConstructiveUniformDerivativeReflection
import Thesis.Probability.ConstructiveRealNaturalLog
import Thesis.Probability.ConstructiveRealEntropyUniformDerivative

/-!
# Binary cross-entropy and its sharp quadratic correction

With the observed Bernoulli parameter `p` fixed, view cross-entropy as
a function of the positive reference parameter `x`. The derivative
after subtracting `2(x-p)^2` is `(x-p)(1/x + 1/(1-x) - 4)` in natural
units. The second factor is nonnegative because `4 x (1-x) ≤ 1`.
Uniform finite partitions integrate this slope comparison on either
side of `p`, without a real-order decision or a mean-value point.
-/

namespace Thesis.Probability.ConstructiveReal

private def binaryInterior (floor : PositiveRatio) (x : ConstructiveReal) : Prop :=
  LE (ofSignedRatio floor.toSignedRatio) x ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one x)

private def two : ConstructiveReal := ofSignedRatio ⟨2, 1, by decide⟩
private def four : ConstructiveReal := ofSignedRatio ⟨4, 1, by decide⟩

private theorem complement_antitone {x y : ConstructiveReal} (ordered : LE x y) :
    LE (sub one y) (sub one x) :=
  add_le_add (le_refl one) ((neg_le_neg_iff x y).mpr ordered)

private theorem floor_nonnegative (floor : PositiveRatio) : LE zero (ofSignedRatio floor.toSignedRatio) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr floor.signed_nonnegative)

private theorem binary_le_one (floor : PositiveRatio) (x : ConstructiveReal) (inside : binaryInterior floor x) :
    LE x one := (zero_le_sub_iff one x).mp (le_trans (floor_nonnegative floor) inside.2)

private def positiveLn_uniformDerivative (floor : PositiveRatio) :
    UniformDerivativeWithin (fun x => LE (ofSignedRatio floor.toSignedRatio) x)
      (fun x admitted => x.positiveLn floor admitted)
      (fun x admitted => x.positiveInverse floor admitted) :=
  ((positiveLog2_uniformDerivative floor).mul_constant lnTwo).slope_congr (fun x hx =>
    let inverse := x.positiveInverse floor hx
    equiv_trans (mul_congr (mul_comm RationalLogSecant.limit inverse) (equiv_refl lnTwo))
      (equiv_trans (mul_assoc inverse RationalLogSecant.limit lnTwo)
        (equiv_trans (mul_congr (equiv_refl inverse) coefficient_mul_lnTwo) (mul_one inverse))))

/-- The interior cross-entropy in natural units with the squared
deviation subtracted. Reflected squaring makes the derivative schedule
independent of the choice of observed parameter. -/
def binaryCorrectedCrossEntropy (p : ConstructiveReal) (floor : PositiveRatio) (x : ConstructiveReal)
    (inside : LE (ofSignedRatio floor.toSignedRatio) x ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one x)) :
    ConstructiveReal :=
  add (add (mul (x.positiveLn floor inside.1) (neg p))
      (mul ((sub one x).positiveLn floor inside.2) (neg (sub one p))))
    (mul (mul (sub p x) (sub p x)) (neg two))

private theorem binary_product_bound (x : ConstructiveReal) :
    LE (mul (mul x (sub one x)) four) one := by
  have square : Equiv (sub one (mul (mul x (sub one x)) four))
      (mul (sub (mul two x) one) (sub (mul two x) one)) := by
    let coordinate : RationalPolynomial.Expression 1 := .coordinate 0
    let unit : RationalPolynomial.Expression 1 := .constant SignedRatio.one
    let doubled : RationalPolynomial.Expression 1 := .mul (.constant ⟨2, 1, by decide⟩) coordinate
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub unit (.mul (.mul coordinate (.sub unit coordinate)) (.constant ⟨4, 1, by decide⟩)))
      (.mul (.sub doubled unit) (.sub doubled unit)) (by decide +kernel) (fun _ => x)
  exact (zero_le_sub_iff _ _).mp
    ((le_congr (equiv_refl _) square).mpr (square_nonnegative (sub (mul two x) one)))

private theorem reciprocal_sum_bound (floor : PositiveRatio) (x : ConstructiveReal)
    (inside : binaryInterior floor x) :
    LE four (add (x.positiveInverse floor inside.1) ((sub one x).positiveInverse floor inside.2)) := by
  let y := sub one x
  let i := x.positiveInverse floor inside.1
  let j := y.positiveInverse floor inside.2
  let product := mul x y
  apply (mul_le_mul_positive_iff product (floor.mul floor)
    (mul_positive_lower x y floor floor inside.1 inside.2) four (add i j)).mp
  have expand : Equiv (mul product (add i j)) (add (mul y (mul x i)) (mul x (mul y j))) := by
    let a : RationalPolynomial.Expression 4 := .coordinate 0
    let b : RationalPolynomial.Expression 4 := .coordinate 1
    let c : RationalPolynomial.Expression 4 := .coordinate 2
    let d : RationalPolynomial.Expression 4 := .coordinate 3
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.mul (.mul a b) (.add c d)) (.add (.mul b (.mul a c)) (.mul a (.mul b d))) (by decide +kernel)
      (fun k => match k.val with | 0 => x | 1 => y | 2 => i | _ => j)
  have cancel : Equiv (add y x) one := by
    let a : RationalPolynomial.Expression 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.sub (.constant SignedRatio.one) a) a) (.constant SignedRatio.one) (by decide +kernel) (fun _ => x)
  have productCancel := equiv_trans expand (equiv_trans
    (add_congr
      (equiv_trans (mul_congr (equiv_refl _) (mul_positiveInverse x floor inside.1)) (mul_one _))
      (equiv_trans (mul_congr (equiv_refl _) (mul_positiveInverse y floor inside.2)) (mul_one _))) cancel)
  exact (le_congr (equiv_refl _) productCancel).mpr (binary_product_bound x)

private def binaryCorrected_uniformDerivative (p : ConstructiveReal) (floor : PositiveRatio) :
    UniformDerivativeWithin (binaryInterior floor) (binaryCorrectedCrossEntropy p floor)
      (fun x h => mul (sub x p) (sub (add (x.positiveInverse floor h.1)
        ((sub one x).positiveInverse floor h.2)) four)) := by
  let left := ((positiveLn_uniformDerivative floor).restrict (binaryInterior floor) (fun _ h => h.1)).mul_constant (neg p)
  let right := (((positiveLn_uniformDerivative floor).reflect one).restrict (binaryInterior floor)
    (fun _ h => h.2)).mul_constant (neg (sub one p))
  let correction := (((square_uniformDerivative (fun _ => True)).reflect p).restrict (binaryInterior floor)
    (fun _ _ => True.intro)).mul_constant (neg two)
  refine ((left.add right).add correction).slope_congr ?_
  intro x h
  let i := x.positiveInverse floor h.1
  let j := (sub one x).positiveInverse floor h.2
  let a : RationalPolynomial.Expression 4 := .coordinate 0
  let b : RationalPolynomial.Expression 4 := .coordinate 1
  let c : RationalPolynomial.Expression 4 := .coordinate 2
  let d : RationalPolynomial.Expression 4 := .coordinate 3
  let unit : RationalPolynomial.Expression 4 := .constant SignedRatio.one
  let negate (expression : RationalPolynomial.Expression 4) : RationalPolynomial.Expression 4 :=
    .sub (.constant SignedRatio.zero) expression
  let raw := RationalPolynomial.Expression.add
    (.add (.mul c (negate a)) (.mul (negate d) (negate (.sub unit a))))
    (.mul (negate (.add (.sub a b) (.sub a b))) (negate (.constant ⟨2, 1, by decide⟩)))
  let slope := RationalPolynomial.Expression.mul (.sub b a) (.sub (.add c d) (.constant ⟨4, 1, by decide⟩))
  have rearranged := RationalPolynomial.Expression.equalityCheck_sound_real raw
    (.add slope (.sub (.mul (.sub unit b) d) (.mul b c))) (by decide +kernel)
    (fun k => match k.val with | 0 => p | 1 => x | 2 => i | _ => j)
  have cancel : Equiv (sub (mul (sub one x) j) (mul x i)) zero :=
    equiv_trans (add_congr (mul_positiveInverse (sub one x) floor h.2)
      (neg_congr (mul_positiveInverse x floor h.1))) (add_neg one)
  have standard (z : ConstructiveReal) : Equiv (sub zero z) (neg z) := zero_add _
  have reflectedTerms := add_congr
    (add_congr (mul_congr (equiv_refl i) (standard p)) (mul_congr (standard j) (standard (sub one p))))
    (mul_congr (standard (add (sub p x) (sub p x))) (standard two))
  exact equiv_trans (equiv_symm reflectedTerms)
    (equiv_trans rearranged (equiv_trans (add_congr (equiv_refl _) cancel) (add_zero _)))

/-- The corrected cross-entropy is minimized at the observed parameter
on the positive binary domain. Callers on rational laws can supply the
order disjunction constructively. -/
theorem binaryCorrectedCrossEntropy_min (p q : ConstructiveReal) (floor : PositiveRatio)
    (hp : LE (ofSignedRatio floor.toSignedRatio) p ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one p))
    (hq : LE (ofSignedRatio floor.toSignedRatio) q ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one q))
    (order : LE p q ∨ LE q p) :
    LE (binaryCorrectedCrossEntropy p floor p hp) (binaryCorrectedCrossEntropy p floor q hq) := by
  let derivative := binaryCorrected_uniformDerivative p floor
  have interval (a b : ConstructiveReal) (ha : binaryInterior floor a) (hb : binaryInterior floor b) :
      ∀ x, LE a x → LE x b → binaryInterior floor x :=
    fun _ above below => ⟨le_trans ha.1 above, le_trans hb.2 (complement_antitone below)⟩
  have factor (x : ConstructiveReal) (hx : binaryInterior floor x) :
      LE zero (sub (add (x.positiveInverse floor hx.1) ((sub one x).positiveInverse floor hx.2)) four) :=
    (zero_le_sub_iff _ _).mpr (reciprocal_sum_bound floor x hx)
  rcases order with forward | backward
  · have estimate := derivative.lower_bound p q zero forward
      (interval_width_le_one p q (le_trans (floor_nonnegative floor) hp.1) (binary_le_one floor q hq))
      (interval p q hp hq) (fun x hx above _ =>
        mul_nonnegative ((zero_le_sub_iff x p).mpr above) (factor x hx))
    exact (le_congr (equiv_trans (add_congr (equiv_refl _) (mul_zero _)) (add_zero _)) (equiv_refl _)).mp estimate
  · have estimate := derivative.upper_bound q p zero backward
      (interval_width_le_one q p (le_trans (floor_nonnegative floor) hq.1) (binary_le_one floor p hp))
      (interval q p hq hp) (fun x hx _ below =>
        (le_congr (equiv_refl _) (zero_mul _)).mp
          (mul_le_mul_nonnegative_right (factor x hx) ((sub_le_zero_iff x p).mpr below)))
    exact (le_congr (equiv_refl _) (equiv_trans (add_congr (equiv_refl _) (mul_zero _)) (add_zero _))).mp estimate

/-! At an observed boundary one term is identically zero. Integrate the
other term on an interval that includes the boundary, with positivity
required only for the reference mass of the observed outcome. -/

private def boundaryDomain (floor : PositiveRatio) (x : ConstructiveReal) : Prop :=
  LE (ofSignedRatio floor.toSignedRatio) (sub one x)

private def boundaryCorrected (floor : PositiveRatio) (x : ConstructiveReal)
    (admitted : boundaryDomain floor x) : ConstructiveReal :=
  add (neg ((sub one x).positiveLn floor admitted)) (mul (mul x x) (neg two))

private def boundaryCorrected_uniformDerivative (floor : PositiveRatio) :
    UniformDerivativeWithin (boundaryDomain floor) (boundaryCorrected floor)
      (fun x hx => sub ((sub one x).positiveInverse floor hx) (mul four x)) := by
  let log := ((positiveLn_uniformDerivative floor).reflect one).neg
  let correction := (square_uniformDerivative (boundaryDomain floor)).mul_constant (neg two)
  refine (log.add correction).slope_congr ?_
  intro x hx
  let inverse := (sub one x).positiveInverse floor hx
  let a : RationalPolynomial.Expression 2 := .coordinate 0
  let i : RationalPolynomial.Expression 2 := .coordinate 1
  let negate (expression : RationalPolynomial.Expression 2) : RationalPolynomial.Expression 2 :=
    .sub (.constant SignedRatio.zero) expression
  have checked := RationalPolynomial.Expression.equalityCheck_sound_real
    (.add (negate (negate i)) (.mul (.add a a) (negate (.constant ⟨2, 1, by decide⟩))))
    (.sub i (.mul (.constant ⟨4, 1, by decide⟩) a)) (by decide +kernel)
    (fun index => if index.val = 0 then x else inverse)
  have standard (z : ConstructiveReal) : Equiv (sub zero z) (neg z) := zero_add _
  exact equiv_trans (equiv_symm (add_congr
    (equiv_trans (standard (sub zero inverse)) (neg_congr (standard inverse)))
    (mul_congr (equiv_refl _) (standard two)))) checked

private theorem boundary_slope_nonnegative (floor : PositiveRatio) (x : ConstructiveReal)
    (admitted : boundaryDomain floor x) :
    LE zero (sub ((sub one x).positiveInverse floor admitted) (mul four x)) := by
  let y := sub one x
  apply (zero_le_sub_iff _ _).mpr
  apply (mul_le_mul_positive_iff y floor admitted _ _).mp
  have reorder : Equiv (mul (mul x y) four) (mul y (mul four x)) :=
    equiv_trans (mul_congr (mul_comm x y) (equiv_refl four))
      (equiv_trans (mul_assoc y x four) (mul_congr (equiv_refl y) (mul_comm x four)))
  exact (le_congr reorder (equiv_symm (mul_positiveInverse y floor admitted))).mp (binary_product_bound x)

/-- Binary Pinsker when the observed parameter is zero. Only the
reference complement needs a positive lower bound. Swapping the two
outcomes gives the corresponding bound at observed parameter one. -/
theorem binaryCrossEntropy_at_zero (q : ConstructiveReal) (floor : PositiveRatio) (nonnegative : LE zero q)
    (hq : LE (ofSignedRatio floor.toSignedRatio) (sub one q)) :
    LE (mul (mul q q) two) (neg ((sub one q).positiveLn floor hq)) := by
  have interval (x : ConstructiveReal) (_ : LE zero x) (below : LE x q) : boundaryDomain floor x :=
    le_trans hq (complement_antitone below)
  have estimate := (boundaryCorrected_uniformDerivative floor).lower_bound zero q zero nonnegative
    (interval_width_le_one zero q (le_refl zero) ((zero_le_sub_iff _ _).mp (le_trans (floor_nonnegative floor) hq)))
    interval (fun x hx _ _ => boundary_slope_nonnegative floor x hx)
  have negZero : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (zero_add zero))
  have oneSubZero : Equiv (sub one zero) one :=
    equiv_trans (add_congr (equiv_refl one) negZero) (add_zero one)
  have oneAdmitted := (le_congr (equiv_refl _) oneSubZero).mp (interval zero (le_refl zero) nonnegative)
  have logZero := equiv_trans (positiveLn_congr oneSubZero floor floor (interval zero (le_refl zero) nonnegative)
    oneAdmitted) (positiveLn_one floor oneAdmitted)
  have initial : Equiv (boundaryCorrected floor zero (interval zero (le_refl zero) nonnegative)) zero :=
    equiv_trans (add_congr (equiv_trans (neg_congr logZero) negZero)
      (equiv_trans (mul_congr (zero_mul _) (equiv_refl _)) (zero_mul _))) (zero_add zero)
  have final : Equiv (boundaryCorrected floor q hq)
      (sub (neg ((sub one q).positiveLn floor hq)) (mul (mul q q) two)) :=
    add_congr (equiv_refl _) (mul_neg _ _)
  exact (zero_le_sub_iff _ _).mp ((le_congr
    (equiv_trans (add_congr initial (mul_zero _)) (zero_add zero)) final).mp estimate)


/-- The two ordinary interior KL logarithm products dominate twice the
squared difference of the Bernoulli parameters in natural units. -/
theorem binaryLogRatio_quadratic (p q : ConstructiveReal) (floor : PositiveRatio)
    (hp : LE (ofSignedRatio floor.toSignedRatio) p ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one p))
    (hq : LE (ofSignedRatio floor.toSignedRatio) q ∧ LE (ofSignedRatio floor.toSignedRatio) (sub one q))
    (ordered : LE p q ∨ LE q p) :
    LE (mul (mul (sub p q) (sub p q)) (ofSignedRatio ⟨2, 1, by decide⟩))
      (add (mul p (sub (p.positiveLn floor hp.1) (q.positiveLn floor hq.1)))
        (mul (sub one p) (sub ((sub one p).positiveLn floor hp.2)
          ((sub one q).positiveLn floor hq.2)))) := by
  let c := sub one p
  let lp := p.positiveLn floor hp.1
  let lq := q.positiveLn floor hq.1
  let lc := c.positiveLn floor hp.2
  let ld := (sub one q).positiveLn floor hq.2
  let square := mul (mul (sub p q) (sub p q)) two
  have asContribution (logarithm mass : ConstructiveReal) :
      Equiv (mul logarithm (neg mass)) (sub zero (mul mass logarithm)) :=
    equiv_trans (mul_neg _ _) (equiv_trans (neg_congr (mul_comm _ _)) (equiv_symm (zero_add _)))
  have Fp : Equiv (binaryCorrectedCrossEntropy p floor p hp)
      (add (sub zero (mul p lp)) (sub zero (mul c lc))) := by
    refine equiv_trans (add_congr (add_congr (asContribution lp p) (asContribution lc c)) ?_) (add_zero _)
    exact equiv_trans (mul_congr (mul_congr (add_neg p) (add_neg p)) (equiv_refl _))
      (equiv_trans (mul_congr (zero_mul _) (equiv_refl _)) (zero_mul _))
  have Fq : Equiv (binaryCorrectedCrossEntropy p floor q hq)
      (sub (add (sub zero (mul p lq)) (sub zero (mul c ld))) square) :=
    add_congr (add_congr (asContribution lq p) (asContribution ld c)) (mul_neg _ _)
  have rearrange : Equiv
      (sub (sub (add (sub zero (mul p lq)) (sub zero (mul c ld))) square)
        (add (sub zero (mul p lp)) (sub zero (mul c lc))))
      (sub (add (mul p (sub lp lq)) (mul c (sub lc ld))) square) := by
    let a : RationalPolynomial.Expression 7 := .coordinate 0
    let b : RationalPolynomial.Expression 7 := .coordinate 1
    let ap : RationalPolynomial.Expression 7 := .coordinate 2
    let aq : RationalPolynomial.Expression 7 := .coordinate 3
    let bp : RationalPolynomial.Expression 7 := .coordinate 4
    let bq : RationalPolynomial.Expression 7 := .coordinate 5
    let s : RationalPolynomial.Expression 7 := .coordinate 6
    let minus (value : RationalPolynomial.Expression 7) : RationalPolynomial.Expression 7 :=
      .sub (.constant SignedRatio.zero) value
    let cross (aLog bLog : RationalPolynomial.Expression 7) :=
      RationalPolynomial.Expression.add (minus (.mul a aLog)) (minus (.mul b bLog))
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub (.sub (cross aq bq) s) (cross ap bp))
      (.sub (.add (.mul a (.sub ap aq)) (.mul b (.sub bp bq))) s) (by decide +kernel)
      (fun i => match i.val with | 0 => p | 1 => c | 2 => lp | 3 => lq | 4 => lc | 5 => ld | _ => square)
  have corrected := (zero_le_sub_iff _ _).mpr (binaryCorrectedCrossEntropy_min p q floor hp hq ordered)
  exact (zero_le_sub_iff _ _).mp ((le_congr (equiv_refl _)
    (equiv_trans (add_congr Fq (neg_congr Fp)) rearrange)).mp corrected)

end Thesis.Probability.ConstructiveReal
