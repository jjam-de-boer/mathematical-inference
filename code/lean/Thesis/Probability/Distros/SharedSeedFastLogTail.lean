import Thesis.Probability.Distros.SharedSeedFastLogPolynomial
import Thesis.Probability.ConstructiveUniformDerivativeReflection

/-!
# A geometric certificate for the natural logarithm

For a range-reduced argument (1 ≤ y ≤ 2), use (t = 1 - 1/y).
Then (0 ≤ t ≤ 1/2), and the natural logarithm is the sum of
(t^j/j) for positive (j). To certify a prefix, the complementary
geometric identity gives the derivative of the omitted part as
(t^m/(1-t)). The constructive interval bound integrates the
inequalities (0 ≤ t^m/(1-t) ≤ 2(1/2)^m), yielding a one-sided
error budget of (2^{-m}). The endpoint (y=2) is included.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

private def halfRatio : PositiveRatio := ⟨1,2,by decide,by decide⟩
private abbrev halfReal := ofSignedRatio halfRatio.toSignedRatio
private abbrev twoReal := readMass (QProb.ofNat 2)

private theorem half_le_one : halfReal ≤ᶜ one :=
  (ofSignedRatio_le_iff _ _).mpr (by decide)

private def logDomain (x : ConstructiveReal) : Prop := zero ≤ᶜ x ∧ x ≤ᶜ halfReal

private theorem floor_complement (x : ConstructiveReal) (inside : logDomain x) :
    halfReal ≤ᶜ (one -ᶜ x) := by
  have bound := add_le_add (le_refl one) ((neg_le_neg_iff x halfReal).mpr inside.2)
  exact (le_congr (polynomialIdentity 0 [] (rc[1,1]-ₚrc[1,2]) rc[1,2] (by decide +kernel))
    (equiv_refl _)).mp bound

private def omitted (n : Nat) (x : ConstructiveReal) (hx : logDomain x) : ConstructiveReal :=
  neg ((one -ᶜ x).positiveLn halfRatio (floor_complement x hx)) -ᶜ logPolynomial x n

private def naturalLogDerivative (floor : PositiveRatio) :
    UniformDerivativeWithin (fun x => ofSignedRatio floor.toSignedRatio ≤ᶜ x)
      (fun x admitted => x.positiveLn floor admitted)
      (fun x admitted => x.positiveInverse floor admitted) :=
  ((positiveLog2_uniformDerivative floor).mul_constant lnTwo).slope_congr (fun x hx =>
    let inv := x.positiveInverse floor hx
    equiv_trans (mul_congr (mul_comm RationalLogSecant.limit inv) (equiv_refl lnTwo))
      (equiv_trans (mul_assoc inv RationalLogSecant.limit lnTwo)
        (equiv_trans (mul_congr (equiv_refl inv) coefficient_mul_lnTwo) (mul_one inv))))

set_option maxHeartbeats 650000 in
/-- Clear the positive denominator after subtracting the finite geometric
sum. This derivative identity isolates the first omitted power exactly. -/
private theorem omittedSlope (n : Nat) (x : ConstructiveReal) (hx : logDomain x) :
    let inv := (one -ᶜ x).positiveInverse halfRatio (floor_complement x hx)
    Equiv (inv -ᶜ geometricPartial x n) (pow x n *ᶜ inv) := by
  intro inv
  let c := one -ᶜ x
  let g := geometricPartial x n
  let p := pow x n
  have invert : Equiv (c *ᶜ inv) one := mul_positiveInverse c halfRatio (floor_complement x hx)
  have tail : Equiv (c *ᶜ g) (one -ᶜ p) :=
    equiv_trans (mul_comm _ _) (geometricPartial_times_complement x n)
  have left : Equiv (c *ᶜ (inv -ᶜ g)) p :=
    equiv_trans (mul_sub _ _ _) (equiv_trans (add_congr invert (neg_congr tail))
      (polynomialIdentity 1 [p] (rc[1,1]-ₚ(rc[1,1]-ₚpv[0])) pv[0] (by decide +kernel)))
  have right : Equiv (c *ᶜ (p *ᶜ inv)) p :=
    equiv_trans (polynomialIdentity 3 [c,p,inv]
      (pv[0]*ₚ(pv[1]*ₚpv[2])) (pv[1]*ₚ(pv[0]*ₚpv[2])) (by decide +kernel))
      (equiv_trans (mul_congr (equiv_refl _) invert) (mul_one _))
  have same := equiv_trans left (equiv_symm right)
  exact ⟨(mul_le_mul_positive_iff c halfRatio (floor_complement x hx) _ _).mp same.1,
    (mul_le_mul_positive_iff c halfRatio (floor_complement x hx) _ _).mp same.2⟩

private def omittedDerivative (n : Nat) : UniformDerivativeWithin logDomain (omitted n)
    (fun x hx => pow x n *ᶜ (one -ᶜ x).positiveInverse halfRatio (floor_complement x hx)) := by
  let ln := (((naturalLogDerivative halfRatio).reflect one).restrict logDomain floor_complement).neg
  let series := ((logPolynomialDerivative n).restrict logDomain
    (fun _ hx => ⟨hx.1, le_trans hx.2 half_le_one⟩)).neg
  refine (ln.add series).slope_congr ?_
  intro x hx
  let inv := (one -ᶜ x).positiveInverse halfRatio (floor_complement x hx)
  exact equiv_trans (add_congr (neg_neg inv) (equiv_refl _)) (omittedSlope n x hx)

private theorem omitted_at_zero (n : Nat) (h : logDomain zero) : Equiv (omitted n zero h) zero := by
  have atOne : Equiv ((one -ᶜ zero).positiveLn halfRatio (floor_complement zero h)) zero :=
    equiv_trans (positiveLn_congr (polynomialIdentity 0 [] (rc[1,1]-ₚrc[0,1]) rc[1,1] (by decide +kernel))
      halfRatio halfRatio (floor_complement zero h) half_le_one) (positiveLn_one _ _)
  exact equiv_trans (add_congr (neg_congr atOne) (neg_congr (logPolynomial_at_zero n)))
    (polynomialIdentity 0 [] (.neg rc[0,1]+ₚ .neg rc[0,1]) rc[0,1] (by decide +kernel))

set_option maxHeartbeats 650000 in
private theorem omitted_enclosure (n : Nat) (x : ConstructiveReal) (hx : logDomain x) :
    zero ≤ᶜ omitted n x hx ∧ omitted n x hx ≤ᶜ pow halfReal n := by
  let derivative := omittedDerivative n
  let step := pow halfReal n
  have step0 := pow_nonnegative (readMass_nonnegative halfRatio.toQProb) n
  have segment : ∀ t, zero ≤ᶜ t → t ≤ᶜ x → logDomain t :=
    fun t above below => ⟨above, le_trans below hx.2⟩
  have width := interval_width_le_one zero x (le_refl _) (le_trans hx.2 half_le_one)
  have lower := derivative.lower_bound zero x zero hx.1 width segment (fun t ht _ _ =>
    mul_nonnegative (pow_nonnegative ht.1 n) (positiveInverse_nonnegative _ _ _))
  have upper := derivative.upper_bound zero x (step*ᶜtwoReal) hx.1 width segment (fun t ht _ _ => by
    have inverse := positiveInverse_upper (one -ᶜ t) halfRatio (floor_complement t ht)
    exact mul_le_mul (pow_mono ht.1 ht.2 n) inverse
      (pow_nonnegative ht.1 n) (readMass_nonnegative (QProb.ofNat 2)))
  have integrate : Equiv
      (omitted n zero (segment zero (le_refl _) hx.1) +ᶜ (x -ᶜ zero)*ᶜ(step*ᶜtwoReal))
      (x*ᶜ(step*ᶜtwoReal)) := by
    exact equiv_trans (add_congr (omitted_at_zero n _) (equiv_refl _))
      (equiv_trans (zero_add _) (polynomialIdentity 3 [x,step,twoReal]
        ((pv[0]-ₚrc[0,1])*ₚ(pv[1]*ₚpv[2])) (pv[0]*ₚ(pv[1]*ₚpv[2])) (by decide +kernel)))
  have payment := mul_le_mul_nonnegative_right
    (mul_nonnegative step0 (readMass_nonnegative (QProb.ofNat 2))) hx.2
  have cancel : Equiv (halfReal*ᶜ(step*ᶜtwoReal)) step :=
    polynomialIdentity 1 [step] (rc[1,2]*ₚ(pv[0]*ₚrc[2,1])) pv[0] (by decide +kernel)
  refine ⟨(le_congr ?_ (equiv_refl _)).mp lower, le_trans ((le_congr (equiv_refl _) integrate).mp upper)
    ((le_congr (equiv_refl _) cancel).mp payment)⟩
  exact equiv_trans (add_congr (omitted_at_zero n _) (mul_zero _)) (add_zero _)

/-- The polynomial is a lower estimate with a proved dyadic error. -/
theorem logPolynomial_encloses (n : Nat) (x : ConstructiveReal) (nonnegative : zero ≤ᶜ x)
    (small : x ≤ᶜ halfReal) :
    let hx : logDomain x := ⟨nonnegative,small⟩
    let value := neg ((one -ᶜ x).positiveLn halfRatio (floor_complement x hx))
    logPolynomial x n ≤ᶜ value ∧ value ≤ᶜ (logPolynomial x n +ᶜ pow halfReal n) := by
  intro hx value
  have ⟨lower,upper⟩ := omitted_enclosure n x hx
  refine ⟨(zero_le_sub_iff value (logPolynomial x n)).mp lower,?_⟩
  have moved := add_le_add (le_refl (logPolynomial x n)) upper
  exact (le_congr (polynomialIdentity 2 [value,logPolynomial x n]
    (pv[1]+ₚ(pv[0]-ₚpv[1])) pv[0] (by decide +kernel)) (equiv_refl _)).mp moved

def logDyadicError (n : Nat) : QProb := ⟨1,2^n,Nat.pow_pos (by decide)⟩

private theorem half_power (n : Nat) : Equiv (pow halfReal n) (readMass (logDyadicError n)) := by
  induction n with
  | zero => exact equiv_refl one
  | succ n ih =>
    refine equiv_trans (mul_congr ih (equiv_refl halfReal)) (equiv_trans
      (equiv_symm (readMass_mul (logDyadicError n) halfRatio.toQProb)) (readMass_equiv ?_))
    simp [QProb.Equiv,QProb.mul,logDyadicError,halfRatio,PositiveRatio.toQProb,Nat.pow_succ]

/-- The series argument uses the original numerator as denominator, so
computing it requires a single nonnegative binary subtraction. -/
def logComplement (a b : Nat) (positive : 0 < a) : QProb := ⟨a-b,a,positive⟩

private theorem read_complement (x : PositiveRatio) (start : x.den ≤ x.num)
    (stop : x.num ≤ 2*x.den) :
    let t := readMass (logComplement x.num x.den x.num_pos)
    zero ≤ᶜ t ∧ t ≤ᶜ halfReal ∧ Equiv (one -ᶜ t) (ofSignedRatio x.inv.toSignedRatio) := by
  intro t
  refine ⟨readMass_nonnegative _,readMass_le ?_,?_⟩
  · change (x.num-x.den)*2 ≤ 1*x.num
    omega
  · refine equiv_trans (ofSignedRatio_sub SignedRatio.one _) ((ofSignedRatio_equiv_iff _ _).mpr ?_)
    change ((1 : Int) * (x.num : Int) + -(Int.ofNat (x.num-x.den)) * 1) * (x.num : Int) =
      (x.den : Int) * (1*x.num : Nat)
    have diff : Int.ofNat (x.num-x.den) + (x.den : Int) = x.num := by
      change ((x.num-x.den : Nat) : Int) + (x.den : Int) = x.num
      rw [← Int.natCast_add,Nat.sub_add_cancel start]
    have complement : (1 : Int) * (x.num : Int) + -(Int.ofNat (x.num-x.den)) * 1 = x.den := by omega
    rw [complement,Nat.one_mul]

theorem logNats_inv (x : PositiveRatio) : Equiv (logNats x.inv) (neg (logNats x)) := by
  unfold logNats
  rw [ExactLog.log_inv]
  exact equiv_trans (mul_congr (ExactLog.interpret_neg _) (equiv_refl _)) (neg_mul _ _)

/-- The computed polynomial encloses the natural logarithm itself on
the complete reduced interval. The error is a rational with a power of
two denominator, including at the boundary used to compute ln(2). -/
theorem reduced_log_enclosure (x : PositiveRatio) (start : x.den ≤ x.num)
    (stop : x.num ≤ 2*x.den) (n : Nat) :
    let p := logPolynomial (readMass (logComplement x.num x.den x.num_pos)) n
    p ≤ᶜ logNats x ∧ logNats x ≤ᶜ (p +ᶜ readMass (logDyadicError n)) := by
  intro p
  let t := readMass (logComplement x.num x.den x.num_pos)
  obtain ⟨above,below,complement⟩ := read_complement x start stop
  have inside : logDomain t := ⟨above,below⟩
  have invBound : halfReal ≤ᶜ ofSignedRatio x.inv.toSignedRatio :=
    le_trans (floor_complement t inside) complement.1
  have ln := equiv_trans (positiveLn_congr complement halfRatio halfRatio
    (floor_complement t inside) invBound)
    (mul_congr (positiveLog2_ofPositiveRatio x.inv halfRatio invBound) (equiv_refl lnTwo))
  have same := equiv_trans (neg_congr (equiv_trans ln (logNats_inv x))) (neg_neg (logNats x))
  obtain ⟨lower,upper⟩ := logPolynomial_encloses n t above below
  exact ⟨(le_congr (equiv_refl p) same).mp lower,
    (le_congr same (add_congr (equiv_refl p) (half_power n))).mp upper⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
