import Thesis.Probability.Distros.SharedSeedFixedRateLogs
import Thesis.Probability.ConstructiveRealGibbsInequality

/-!
# Scalar entropy tangents in the fixed-rate entropy ledger

The supporting tangent in bits gives a one-sided natural logarithm
inequality after multiplying by the certified bit-to-nat conversion.
Applying the tangent with its two arguments exchanged supplies the
positive recovered-mass term. The exchange is important: simply
dropping the residual entropy would lose the transfer coefficient.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

/-- A positive rational mass used as an argument to the exact logarithm. -/
def positiveMass (q : QProb) (live : 0 < q.num) : PositiveRatio :=
  ⟨q.num,q.den,live,q.den_pos⟩

/-- The extension at a zero mass uses the existing finite-law entropy
term, so the positive-reference tangent applies to every residual cell. -/
def entropyNatsCell (q : QProb) : ConstructiveReal :=
  (Thesis.Probability.entropyTerm q).interpret *ᶜ lnTwo

theorem entropyNatsCell_formula (q : QProb) (bounded : q.num ≤ q.den) (live : 0 < q.num) :
    Equiv (entropyNatsCell q) (neg (readMass q *ᶜ logNats (positiveMass q live))) := by
  let val := UnitIntervalValue.ofQProb q bounded
  let p := positiveMass q live
  have inside : LE (ofSignedRatio p.toSignedRatio) val.value := le_refl _
  have law := val.value.realEntropyTerm_formula val.nonnegative val.bounded p inside
  have bitFormula : Equiv (Thesis.Probability.entropyTerm q).interpret
      (neg (readMass q *ᶜ (ExactLog.log p).interpret)) :=
    equiv_trans (equiv_symm (UnitIntervalValue.entropy_ofQProb q bounded))
      (equiv_trans law (neg_congr (mul_congr (equiv_refl _)
        (positiveLog2_ofPositiveRatio p p inside))))
  have scaled := mul_congr bitFormula (equiv_refl lnTwo)
  exact equiv_trans scaled (polynomialIdentity 3 [readMass q, (ExactLog.log p).interpret, lnTwo]
    (.neg (pv[0] *ₚ pv[1]) *ₚ pv[2]) (.neg (pv[0] *ₚ (pv[1] *ₚ pv[2]))) (by decide +kernel))

/-- The scalar entropy upper tangent in nats. The left mass can vanish.
The right mass supplies the positive reference used by the logarithm. -/
theorem entropyNatsCell_cross (q ref : QProb) (qUnit : q.num ≤ q.den)
    (refUnit : ref.num ≤ ref.den) (refLive : 0 < ref.num) :
    entropyNatsCell q ≤ᶜ
      (neg (readMass q *ᶜ logNats (positiveMass ref refLive)) +ᶜ (readMass ref -ᶜ readMass q)) := by
  let a := UnitIntervalValue.ofQProb q qUnit
  let b := UnitIntervalValue.ofQProb ref refUnit
  let floor := positiveMass ref refLive
  have positive : LE (ofSignedRatio floor.toSignedRatio) b.value := le_refl _
  have lnTwo0 : LE zero lnTwo := le_trans (readMass_nonnegative
    (⟨2,3,by decide⟩ : QProb)) lnTwo_certified.1
  have cross := mul_le_mul_nonnegative_right lnTwo0 (a.entropy_cross_supporting b floor positive)
  have matched := add_congr (neg_congr (mul_congr (equiv_refl (readMass q))
    (positiveLog2_ofPositiveRatio floor floor positive)))
    (equiv_refl (RationalLogSecant.limit *ᶜ (readMass ref -ᶜ readMass q)))
  have converted := (le_congr (mul_congr (UnitIntervalValue.entropy_ofQProb q qUnit)
    (equiv_refl lnTwo)) (mul_congr matched (equiv_refl lnTwo))).mp cross
  have units := equiv_trans (add_mul _ _ lnTwo) (add_congr
    (polynomialIdentity 3 [readMass q, (ExactLog.log floor).interpret, lnTwo]
      (.neg (pv[0] *ₚ pv[1]) *ₚ pv[2]) (.neg (pv[0] *ₚ (pv[1] *ₚ pv[2]))) (by decide +kernel))
    (equiv_trans (mul_assoc RationalLogSecant.limit (readMass ref-ᶜreadMass q) lnTwo)
      (equiv_trans (mul_congr (equiv_refl _) (mul_comm _ _))
        (equiv_trans (equiv_symm (mul_assoc RationalLogSecant.limit lnTwo (readMass ref-ᶜreadMass q)))
          (equiv_trans (mul_congr coefficient_mul_lnTwo (equiv_refl _)) (one_mul _))))))
  exact (le_congr (equiv_refl _) units).mp converted

/-- The natural relative score against a positive reference is at least
the linear mass deviation, directly from the supporting tangent. -/
theorem massLogRatio_tangent (a b : QProb) (aUnit : a.num ≤ a.den) (bUnit : b.num ≤ b.den)
    (aLive : 0 < a.num) (bLive : 0 < b.num) :
    (readMass a -ᶜ readMass b) ≤ᶜ
      (readMass a *ᶜ (logNats (positiveMass a aLive)-ᶜ logNats (positiveMass b bLive))) := by
  let x := readMass a
  let y := readMass b
  let la := logNats (positiveMass a aLive)
  let lb := logNats (positiveMass b bLive)
  have original := (le_congr (entropyNatsCell_formula a aUnit aLive) (equiv_refl _)).mp
    (entropyNatsCell_cross a b aUnit bUnit bLive)
  apply (add_le_add_right_iff _ _ (neg (x*ᶜla)+ᶜy-ᶜx)).mp
  have extra := add_le_add original (le_refl zero)
  exact (le_congr
    (polynomialIdentity 4 [x,y,la,lb]
      (.neg (pv[0]*ₚpv[2]) +ₚ rc[0,1])
      (pv[0]-ₚpv[1]+ₚ(.neg (pv[0]*ₚpv[2])+ₚpv[1]-ₚpv[0]))
      (by decide +kernel))
    (polynomialIdentity 4 [x,y,la,lb]
      (.neg (pv[0]*ₚpv[3])+ₚ(pv[1]-ₚpv[0])+ₚrc[0,1])
      (pv[0]*ₚ(pv[2]-ₚpv[3])+ₚ(.neg (pv[0]*ₚpv[2])+ₚpv[1]-ₚpv[0]))
      (by decide +kernel))).mp extra

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
