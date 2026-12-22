import Thesis.Probability.Distros.SharedSeedFixedRateDecision

/-!
# Rational data for the comparison threshold

The selected baseline seed contributes its weight times the log price
gap. The rest of the baseline is priced at one accepted cell. Subtracting
that common price from the uniform grid price gives exactly ln(2/3).
Consequently threshold evaluation needs two logarithms of positive
rational arguments with small integer fields and one rational multiplier.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul

variable {n : Nat} (graph : Graph (Fin n))

/-- The gap price has this rational argument. -/
def thresholdArgument : PositiveRatio :=
  ⟨2*codeSize graph-1,2,anchorWeight_pos graph,by decide⟩

/-- Subtracting the baseline contributes the first summand. The second
summand places the threshold halfway between the adjacent clique sizes. -/
def thresholdWeight (k : Nat) (many : 2 ≤ k) : QProb :=
  let c := cellMass graph
  let s := referenceOdds graph
  QProb.add (anchorWeight graph) (QProb.mul (QProb.mul (QProb.mul c s) s) (factorMidpoint k many))

private theorem logNats_mul (a b : PositiveRatio) :
    Equiv (logNats (a.mul b)) (logNats a +ᶜ logNats b) := by
  unfold logNats
  rw [← ExactLog.log_mul]
  exact equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl _)) (add_mul _ _ _)

private theorem logNats_same {a b : PositiveRatio} (same : PositiveRatio.Equiv a b) :
    Equiv (logNats a) (logNats b) :=
  mul_congr (ExactLog.interpret_congr ((ExactLog.log_equiv_log_iff _ _).mpr same)) (equiv_refl _)

set_option maxHeartbeats 650000 in
private theorem grid_price_sub_unit :
    Equiv (((code graph).logSize).interpret*ᶜlnTwo-ᶜcellReferencePrice graph)
      (logNats ⟨2,3,by decide,by decide⟩) := by
  let c := positiveMass (cellMass graph) (by change 0 < 2; decide)
  let N := PositiveRatio.ofNat (code graph).grid.cells.length (code graph).positive
  have asRatio : PositiveRatio.Equiv (N.mul c) ⟨2,3,by decide,by decide⟩ := by
    change ((code graph).grid.cells.length*2)*3 = 2*(1*(3*codeSize graph))
    rw [code_size, Nat.one_mul]
    ac_rfl
  have price : Equiv (neg (cellReferencePrice graph)) (logNats c) := by
    change Equiv (neg ((ExactLog.log c.inv).interpret*ᶜlnTwo)) (logNats c)
    have inverse : Equiv (ExactLog.log c.inv).interpret (neg (ExactLog.log c).interpret) :=
      (by rw [ExactLog.log_inv]; exact ExactLog.interpret_neg _)
    exact equiv_trans (neg_congr (mul_congr inverse (equiv_refl _)))
      (polynomialIdentity 2 [(ExactLog.log c).interpret,lnTwo]
        (.neg ((.neg pv[0])*ₚpv[1])) (pv[0]*ₚpv[1]) (by decide +kernel))
  change Equiv (logNats N +ᶜ neg (cellReferencePrice graph)) _
  exact equiv_trans (add_congr (equiv_refl _) price)
    (equiv_trans (equiv_symm (logNats_mul N c)) (logNats_same asRatio))

private theorem thresholdWeight_value (k : Nat) (many : 2 ≤ k) :
    Equiv (readMass (thresholdWeight graph k many))
      (readMass (anchorWeight graph)+ᶜ
        readMass (cellMass graph)*ᶜreadMass (referenceOdds graph)*ᶜreadMass (referenceOdds graph)*ᶜ
          readMass (factorMidpoint k many)) := by
  let c := cellMass graph
  let s := referenceOdds graph
  let f := factorMidpoint k many
  refine equiv_trans (readMass_add _ _) (add_congr (equiv_refl _) ?_)
  exact equiv_trans (readMass_mul _ f) (mul_congr
    (equiv_trans (readMass_mul _ s) (mul_congr (readMass_mul c s) (equiv_refl _))) (equiv_refl _))

set_option maxHeartbeats 850000 in
/-- The two-log expression is the exact threshold used by the semantic
decoder. No numerical evaluation is performed in this identity. -/
theorem idealMidpoint_two_logs (k : Nat) (many : 2 ≤ k) :
    Equiv (idealMidpoint graph k many)
      (logNats ⟨2,3,by decide,by decide⟩ +ᶜ
        readMass (thresholdWeight graph k many)*ᶜlogNats (thresholdArgument graph)) := by
  let x := ((code graph).logSize).interpret*ᶜlnTwo
  let p := cellReferencePrice graph
  let w := readMass (anchorWeight graph)
  let v := logNats (positiveMass (anchorWeight graph) (anchorWeight_pos graph))
  let t := readMass (cellMass graph)*ᶜreadMass (referenceOdds graph)*ᶜreadMass (referenceOdds graph)*ᶜ
    readMass (factorMidpoint k many)
  have anchor : Equiv (baselineNats graph) ((neg (w*ᶜv)) +ᶜ (one-ᶜw)*ᶜp) :=
    equiv_trans (baselineNats_value graph)
      (add_congr (entropyNatsCell_formula _ (anchorWeight_unit graph) (anchorWeight_pos graph)) (equiv_refl _))
  change Equiv (x-ᶜbaselineNats graph+ᶜ(v+ᶜp)*ᶜt) _
  exact equiv_trans (add_congr (add_congr (equiv_refl _) (neg_congr anchor)) (equiv_refl _))
    (equiv_trans (polynomialIdentity 5 [x,p,w,v,t]
      (pv[0]-ₚ(.neg (pv[2]*ₚpv[3]) +ₚ (rc[1,1]-ₚpv[2])*ₚpv[1])+ₚ(pv[3]+ₚpv[1])*ₚpv[4])
      (pv[0]-ₚpv[1]+ₚ(pv[2]+ₚpv[4])*ₚ(pv[3]+ₚpv[1])) (by decide +kernel))
      (add_congr (grid_price_sub_unit graph)
        (mul_congr (equiv_symm (thresholdWeight_value graph k many)) (logGap_formula graph))))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
