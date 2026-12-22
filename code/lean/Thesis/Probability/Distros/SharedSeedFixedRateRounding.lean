import Thesis.Probability.Distros.SharedSeedFixedRateThreshold
import Thesis.Probability.Distros.SharedSeedFixedRateLogApprox

/-!
# Rounding the CLIQUE threshold in the stated natural units

We evaluate two positive logarithms, placing a minus sign on the log of
(3/2) only after the finite search. Both approximations share a dyadic
denominator. The larger of their argument numerators bounds the required
number of grid steps. The midpoint allowance is a separate quantity
from the oracle error and the fourth-order analytic remainder.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus BitStream BitStream.BinaryWord

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

variable {n : Nat} (graph : Graph (Fin n))

/-- The extra factor is four times the oracle reciprocal precision.
It accommodates both logarithms and the threshold's rational multiplier. -/
def cutPrecision (positive : 0 < n) : Nat := 4*(fixedTolerance graph positive).den

/-- The two log arguments have numerator at most this integer.
The radius from the walk with denominator (D) is at most this over (D). -/
def errorNumerator : Nat := max 7 (2*(thresholdArgument graph).num+1)

/-- Round the required grid scale upwards to a power of two. -/
def cutDepth (positive : 0 < n) : Nat :=
  (cutPrecision graph positive * errorNumerator graph).log2+1

/-- The constructed depth gives a denominator large enough for both logs. -/
theorem cutDepth_sufficient (positive : 0 < n) :
    cutPrecision graph positive * errorNumerator graph ≤ 2^cutDepth graph positive :=
  Nat.le_of_lt Nat.lt_log2_self

/-- The dyadic denominator has polynomial magnitude in the required scale. -/
theorem cutDepth_bound (positive : 0 < n) :
    2^cutDepth graph positive ≤ 2*(cutPrecision graph positive * errorNumerator graph) := by
  have pos : 0 < cutPrecision graph positive * errorNumerator graph :=
    Nat.mul_pos (Nat.mul_pos (by decide) (fixedTolerance graph positive).den_pos)
      (Nat.lt_of_lt_of_le (by decide : 0 < 7) (Nat.le_max_left ..))
  unfold cutDepth
  rw [Nat.pow_succ,Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.ne_of_gt pos))

/-- Use charged rational operations to scale the large logarithm and
subtract the small logarithm before binary encoding. -/
def cutFromLogs (w : QProb) (D p q : Nat) (dp : 0 < D) : Counted SignedRatio :=
  let weighted := Scalar.probMul w ⟨p,D,dp⟩
  let rounded := Scalar.signedSub weighted.value.toSignedRatio (⟨q,D,dp⟩ : QProb).toSignedRatio
  ⟨rounded.value,weighted.visits+rounded.visits+2⟩

private theorem cutFromLogs_value (w : QProb) (D p q : Nat) (dp : 0 < D) :
    Equiv (ofSignedRatio (cutFromLogs w D p q dp).value)
      (readMass w*ᶜreadMass ⟨p,D,dp⟩-ᶜreadMass ⟨q,D,dp⟩) := by
  let a : QProb := ⟨p,D,dp⟩
  let b : QProb := ⟨q,D,dp⟩
  change Equiv (ofSignedRatio ((QProb.mul w a).toSignedRatio.sub b.toSignedRatio)) _
  exact equiv_trans (equiv_symm (ofSignedRatio_sub _ _))
    (add_congr (readMass_mul w a) (equiv_refl _))

private theorem small_reflection :
    Equiv (logNats ⟨2,3,by decide,by decide⟩) (neg (logNats ⟨3,2,by decide,by decide⟩)) := by
  change Equiv (logNats (PositiveRatio.inv ⟨3,2,by decide,by decide⟩)) _
  unfold logNats
  rw [ExactLog.log_inv]
  exact equiv_trans (mul_congr (ExactLog.interpret_neg _) (equiv_refl _))
    (polynomialIdentity 2 [((ExactLog.log ⟨3,2,by decide,by decide⟩).interpret),lnTwo]
      ((.neg pv[0])*ₚpv[1]) (.neg (pv[0]*ₚpv[1])) (by decide +kernel))

/-- The midpoint coefficient is nonnegative and at most two. The
additional half-gap multiplier is bounded using the same natural
representations as the actual threshold fields. -/
theorem thresholdWeight_cap (k : Nat) (many : 2 ≤ k) :
    QProb.LE (thresholdWeight graph k many) (QProb.ofNat 2) := by
  let c := cellMass graph
  let s := referenceOdds graph
  let f := factorMidpoint k many
  have c1 : c.num ≤ c.den := by
    change 2 ≤ 3*(2*anchorCount graph+1)
    omega
  have s1 : s.num ≤ s.den := by
    change 1 ≤ 4*anchorCount graph
    have pos : 0 < anchorCount graph := Nat.pow_pos (by decide)
    omega
  have f1 : f.num ≤ f.den := by
    let a := cliqueValue (k-1) (by omega)
    let b := cliqueValue k (by omega)
    have ha : a.num ≤ a.den := by change k-1-1 ≤ 2*(k-1); omega
    have hb : b.num ≤ b.den := by change k-1 ≤ 2*k; omega
    have left := Nat.mul_le_mul_right b.den ha
    have right := Nat.mul_le_mul_right a.den hb
    change 1*(a.num*b.den+b.num*a.den) ≤ 2*(a.den*b.den)
    rw [Nat.mul_comm b.den a.den] at right
    omega
  have product := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul c1 s1) s1) f1
  let r := QProb.mul (QProb.mul (QProb.mul c s) s) f
  change r.num ≤ r.den at product
  let w := anchorWeight graph
  have first := Nat.mul_le_mul_right r.den (anchorWeight_unit graph)
  have last := Nat.mul_le_mul_right w.den product
  change w.num*r.den ≤ w.den*r.den at first
  change r.num*w.den ≤ r.den*w.den at last
  rw [Nat.mul_comm r.den w.den] at last
  change (w.num*r.den+r.num*w.den)*1 ≤ 2*(w.den*r.den)
  omega


/-- Evaluate the two logarithms on the shared dyadic grid and combine
their signed contributions. The caller supplies the checked small rational
fields and the already computed grid denominator. -/
def roundAt (arg : PositiveRatio) (w : QProb) (D : Nat) (dp : 0 < D) : Counted SignedRatio :=
  let large := logSearch D arg.num arg.den
  let small := logSearch D 3 2
  let rounded := cutFromLogs w D large.value small.value dp
  ⟨rounded.value,large.visits+small.visits+rounded.visits+3⟩


set_option maxHeartbeats 650000 in
private theorem round_difference (W A B a b r e : ConstructiveReal)
    (wPos : zero ≤ᶜ W) (pay : (W*ᶜr+ᶜr) ≤ᶜ e)
    (aUp : a ≤ᶜ (A+ᶜr)) (aDown : A ≤ᶜ (a+ᶜr))
    (bUp : b ≤ᶜ (B+ᶜr)) (bDown : B ≤ᶜ (b+ᶜr)) :
    (W*ᶜA-ᶜB-ᶜe) ≤ᶜ (W*ᶜa-ᶜb) ∧ (W*ᶜa-ᶜb) ≤ᶜ (W*ᶜA-ᶜB+ᶜe) := by
  have relax (left right low high : ConstructiveReal)
      (up : left ≤ᶜ (right+ᶜr)) (down : high ≤ᶜ (low+ᶜr)) :
      (W*ᶜleft-ᶜlow) ≤ᶜ (W*ᶜright-ᶜhigh+ᶜe) := by
    have reversed := (neg_le_neg_iff _ _).mpr down
    have move : (neg low) ≤ᶜ (neg high+ᶜr) := by
      apply (add_le_add_right_iff _ _ (neg r)).mp
      exact (le_congr
        (polynomialIdentity 2 [low,r] (.neg (pv[0]+ₚpv[1])) (.neg pv[0]+ₚ .neg pv[1])
          (by decide +kernel))
        (polynomialIdentity 2 [high,r] (.neg pv[0]) (.neg pv[0]+ₚpv[1]+ₚ .neg pv[1])
          (by decide +kernel))).mp reversed
    have raw := add_le_add (mul_le_mul_nonnegative wPos up) move
    have collected := (le_congr (equiv_refl _) (polynomialIdentity 4 [W,right,high,r]
      (pv[0]*ₚ(pv[1]+ₚpv[3])+ₚ(.neg pv[2]+ₚpv[3]))
      (pv[0]*ₚpv[1]-ₚpv[2]+ₚ(pv[0]*ₚpv[3]+ₚpv[3])) (by decide +kernel))).mp raw
    exact le_trans collected (add_le_add (le_refl _) pay)
  refine ⟨?_,relax a A b B aUp bDown⟩
  apply (add_le_add_right_iff _ _ e).mp
  exact (le_congr (polynomialIdentity 4 [W,A,B,e]
    (pv[0]*ₚpv[1]-ₚpv[2]) (pv[0]*ₚpv[1]-ₚpv[2]-ₚpv[3]+ₚpv[3]) (by decide +kernel))
    (equiv_refl _)).mp (relax A a B b aDown bUp)

set_option maxHeartbeats 950000 in
/-- The measured logarithm searches actually produce a rounded threshold
with the tolerance required by the semantic decoder. -/
theorem roundAt_certified (k : Nat) (many : 2 ≤ k) (kn : k ≤ n) :
    let j := cutDepth graph (by omega)
    let D := 2^j
    let pos : 0 < D := Nat.pow_pos (by decide)
    MidpointRounded graph k many kn
      (roundAt (thresholdArgument graph) (thresholdWeight graph k many) D pos).value := by
  intro j D pos
  let bounded : PositiveRatio := thresholdArgument graph
  let small : PositiveRatio := ⟨3,2,by decide,by decide⟩
  let w := thresholdWeight graph k many
  let e := fixedTolerance graph (by omega)
  let r : QProb := ⟨1,4*e.den,Nat.mul_pos (by decide) e.den_pos⟩
  let a := (logSearch D bounded.num bounded.den).value
  let b := (logSearch D small.num small.den).value
  have fits : (4*e.den)*errorNumerator graph ≤ D := cutDepth_sufficient graph (by omega)
  have fitsBig : QProb.LE (⟨2*bounded.num+1,D,pos⟩ : QProb) r := by
    change (2*bounded.num+1)*(4*e.den) ≤ 1*D
    rw [Nat.one_mul,Nat.mul_comm (2*bounded.num+1)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_right ..)) fits
  have fitsSmall : QProb.LE (⟨2*small.num+1,D,pos⟩ : QProb) r := by
    change 7*(4*e.den) ≤ 1*D
    rw [Nat.one_mul,Nat.mul_comm 7]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_max_left ..)) fits
  have above : bounded.den ≤ bounded.num := by
    change 2 ≤ 2*(2*anchorCount graph+1)-1
    have live : 0 < anchorCount graph := Nat.pow_pos (by decide)
    omega
  have big := logSearch_error j bounded above
  have little := logSearch_error j small (by decide)
  have weight := readMass_le (thresholdWeight_cap graph k many)
  have payoff : (readMass w*ᶜreadMass r+ᶜreadMass r) ≤ᶜ readMass e := by
    have first := mul_le_mul_nonnegative_right (readMass_nonnegative r) weight
    refine le_trans (add_le_add first (le_refl _)) ?_
    have simple : QProb.LE (⟨3,r.den,r.den_pos⟩ : QProb) e := by
      change 3*e.den ≤ 1*(4*e.den)
      omega
    let rr := readMass r
    have three : Equiv (readMass (QProb.ofNat 2)*ᶜrr+ᶜrr) (readMass ⟨3,r.den,r.den_pos⟩) :=
      equiv_trans (polynomialIdentity 1 [rr] (rc[2,1]*ₚpv[0]+ₚpv[0]) (rc[3,1]*ₚpv[0]) (by decide +kernel))
        (equiv_trans (equiv_symm (readMass_mul (QProb.ofNat 3) r))
          (readMass_equiv (by simp [QProb.Equiv,QProb.mul,QProb.ofNat,r])))
    exact (le_congr (equiv_symm three) (equiv_refl _)).mp (readMass_le simple)
  let cr := fun i => readMass (⟨i,D,pos⟩ : QProb)
  have rounded := round_difference (readMass w) (logNats bounded) (logNats small) (cr a) (cr b)
    (readMass r) (readMass e) (readMass_nonnegative w) payoff
    (le_trans big.1 (add_le_add (le_refl _) (readMass_le fitsBig)))
    (le_trans big.2 (add_le_add (le_refl _) (readMass_le fitsBig)))
    (le_trans little.1 (add_le_add (le_refl _) (readMass_le fitsSmall)))
    (le_trans little.2 (add_le_add (le_refl _) (readMass_le fitsSmall)))
  have exactMid : Equiv (idealMidpoint graph k many) (readMass w*ᶜlogNats bounded-ᶜlogNats small) :=
    equiv_trans (idealMidpoint_two_logs graph k many)
      (equiv_trans (add_congr small_reflection (equiv_refl _)) (add_comm _ _))
  have approx := cutFromLogs_value w D a b pos
  exact ⟨(le_congr (add_congr (equiv_symm exactMid) (equiv_refl _)) (equiv_symm approx)).mp rounded.1,
    (le_congr (equiv_symm approx) (add_congr (equiv_symm exactMid) (equiv_refl _))).mp rounded.2⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
