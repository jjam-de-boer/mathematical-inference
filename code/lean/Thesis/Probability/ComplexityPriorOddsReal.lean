import Thesis.Probability.ConstructiveRealGibbsTiltOptimality
import Thesis.Probability.ConstructiveRealLogInverse

/-!
# Odds sensitivity for an analytic complexity tilt

The two baseline log weights include the common reference and data
likelihood. Each must be finite, which is the positive support premise
on the queried pair. Differences cancel the common normalizer.
-/

namespace Thesis.Probability.ConstructiveReal

def complexityLogOdds (strength leftBaseline rightBaseline leftCost rightCost : ConstructiveReal) :
    ConstructiveReal :=
  sub (sub leftBaseline (mul strength leftCost)) (sub rightBaseline (mul strength rightCost))

/-- The factor on odds when the natural-log penalty strength is
`strength` and pairwise changes in cost differ by at most `osc`. -/
theorem complexity_odds_upper (strength leftBaseline rightBaseline oldLeft oldRight newLeft newRight osc : ConstructiveReal)
    (nonnegative : LE zero strength) (changes : LE (sub (sub newLeft oldLeft) (sub newRight oldRight)) osc) :
    LE (complexityLogOdds strength leftBaseline rightBaseline oldLeft oldRight).exp
      (mul (mul strength osc).exp (complexityLogOdds strength leftBaseline rightBaseline newLeft newRight).exp) := by
  let old := complexityLogOdds strength leftBaseline rightBaseline oldLeft oldRight
  let new := complexityLogOdds strength leftBaseline rightBaseline newLeft newRight
  let shift := mul strength osc
  have residual : Equiv (sub old new) (mul strength (sub (sub newLeft oldLeft) (sub newRight oldRight))) := by
    let a : RationalPolynomial.Expression 7 := .coordinate 0
    let b : RationalPolynomial.Expression 7 := .coordinate 1
    let c : RationalPolynomial.Expression 7 := .coordinate 2
    let d : RationalPolynomial.Expression 7 := .coordinate 3
    let e : RationalPolynomial.Expression 7 := .coordinate 4
    let f : RationalPolynomial.Expression 7 := .coordinate 5
    let g : RationalPolynomial.Expression 7 := .coordinate 6
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub (.sub (.sub a (.mul b c)) (.sub d (.mul b e)))
        (.sub (.sub a (.mul b f)) (.sub d (.mul b g))))
      (.mul b (.sub (.sub f c) (.sub g e))) (by decide +kernel)
      (fun i => if i = 0 then leftBaseline else if i = 1 then strength else
        if i = 2 then oldLeft else if i = 3 then rightBaseline else
          if i = 4 then oldRight else if i = 5 then newLeft else newRight)
  have bounded : LE (sub old new) shift :=
    (le_congr residual (equiv_refl _)).mpr (mul_le_mul_nonnegative nonnegative changes)
  have cancel : Equiv (add (sub old new) new) old :=
    equiv_trans (add_assoc _ _ _) (equiv_trans
      (add_congr (equiv_refl _) (equiv_trans (add_comm _ _) (add_neg _))) (add_zero _))
  have before : LE old (add shift new) :=
    (le_congr cancel (equiv_refl _)).mp ((add_le_add_right_iff _ _ _).mpr bounded)
  exact (le_congr (equiv_refl _) (exp_add _ _)).mp ((exp_le_exp_iff _ _).mpr before)

/-- A penalty in bits multiplies the natural-log parameter by `lnTwo`.
The two real odds factors are bounded by `2^(lambda * osc)`. -/
theorem complexity_odds_both (lambda leftBaseline rightBaseline oldLeft oldRight newLeft newRight osc : ConstructiveReal)
    (nonnegative : LE zero lambda)
    (upper : LE (sub (sub newLeft oldLeft) (sub newRight oldRight)) osc)
    (lower : LE (sub (sub oldLeft newLeft) (sub oldRight newRight)) osc) :
    let strength := mul lambda lnTwo
    let old := (complexityLogOdds strength leftBaseline rightBaseline oldLeft oldRight).exp
    let new := (complexityLogOdds strength leftBaseline rightBaseline newLeft newRight).exp
    let factor := (mul strength osc).exp
    LE old (mul factor new) ∧ LE new (mul factor old) := by
  have logNonnegative : LE zero lnTwo := le_trans
    ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.zero_le_iff_nonnegative _).mpr
      RationalLogSecant.limit.positiveInverseLower.signed_nonnegative)) lnTwo_lower
  have strengthNonnegative := mul_nonnegative nonnegative logNonnegative
  exact ⟨complexity_odds_upper _ _ _ _ _ _ _ _ strengthNonnegative upper,
    complexity_odds_upper _ _ _ _ _ _ _ _ strengthNonnegative lower⟩

end Thesis.Probability.ConstructiveReal
