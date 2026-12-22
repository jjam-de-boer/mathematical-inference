import Thesis.Probability.Distros.SharedSeedFixedRateModelEntropy
import Thesis.Probability.Distros.SharedSeedFixedRateBaseline

/-!
# The common baseline and its natural-log gap

The baseline and the query threshold use the same reference cell price.
The leading graph term is scaled by the logarithm of the baseline
seed weight divided by one accepted cell. All of these logarithm
arguments are positive exact ratios of codebook counts.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open ConstructiveReal MotzkinStraus

local infix:50 " ≤ᶜ " => ConstructiveReal.LE
local infixl:65 " +ᶜ " => ConstructiveReal.add
local infixl:65 " -ᶜ " => ConstructiveReal.sub
local infixl:70 " *ᶜ " => ConstructiveReal.mul
local syntax "qr[" num "," num "]" : term
local macro_rules
  | `(qr[$n,$d]) => `(ofSignedRatio ⟨Int.ofNat $n, $d, by decide +kernel⟩)

variable {n : Nat} (graph : Graph (Fin n))

/-- The factor ell is the natural logarithm of the ratio of the selected
baseline weight to the uniform accepted cell mass. -/
def logGap : ConstructiveReal :=
  logNats (positiveMass (anchorWeight graph) (anchorWeight_pos graph))+ᶜcellReferencePrice graph

/-- The baseline in nats, independently of any proposed correction. -/
def baselineNats : ConstructiveReal := (anchorEntropy graph).interpret*ᶜlnTwo

theorem anchorWeight_unit : (anchorWeight graph).num ≤ (anchorWeight graph).den := by
  change 2*codeSize graph-1 ≤ 3*codeSize graph
  omega

theorem anchorWeight_half : qr[1,2] ≤ᶜ readMass (anchorWeight graph) := by
  have pos : 0 < 2^parityFree graph := Nat.pow_pos (by decide)
  change 0 < anchorCount graph at pos
  have cross : QProb.LE (⟨1,2,by decide⟩ : QProb) (anchorWeight graph) := by
    change 1*(3*(2*anchorCount graph+1)) ≤ (2*(2*anchorCount graph+1)-1)*2
    omega
  have asReal : readMass (⟨1,2,by decide⟩ : QProb) ≤ᶜ readMass (anchorWeight graph) :=
    readMass_le cross
  exact asReal

theorem anchorWeight_value : Equiv (readMass (anchorWeight graph))
    (qr[1,3]+ᶜreadMass (parityCapacity graph)) := by
  let c := cellMass graph
  let q : QProb := ⟨1,3,by decide⟩
  have same : QProb.Equiv (anchorWeight graph) (QProb.add q (QProb.scale (anchorCount graph) c)) := by
    change (2*(2*anchorCount graph+1)-1)*(3*(3*(2*anchorCount graph+1))) =
      (1*(3*(2*anchorCount graph+1))+(anchorCount graph*2)*3)*(3*(2*anchorCount graph+1))
    have shape : (2*(2*anchorCount graph+1)-1)*3 =
        1*(3*(2*anchorCount graph+1))+(anchorCount graph*2)*3 := by omega
    rw [←Nat.mul_assoc,shape]
  exact equiv_trans (readMass_equiv same) (readMass_add q (parityCapacity graph))

private theorem complementary_mass (rest a : QProb)
    (total : QProb.Equiv (QProb.add rest a) QProb.one) :
    Equiv (readMass rest) (one-ᶜreadMass a) := by
  let R := readMass rest
  let A := readMass a
  have asReal : Equiv (R+ᶜA) one :=
    equiv_trans (equiv_symm (readMass_add rest a)) (readMass_equiv total)
  exact equiv_trans (polynomialIdentity 2 [R,A] pv[0] (pv[0]+ₚpv[1]-ₚpv[1])
    (by decide +kernel)) (add_congr asReal (equiv_refl (neg A)))

set_option maxHeartbeats 600000 in
theorem baselineNats_value : Equiv (baselineNats graph)
    (headEntropy (anchorWeight graph) (cellReferencePrice graph)) := by
  let D := 3*codeSize graph
  let u := 2*codeSize graph-1
  let pos : 0 < D := Nat.mul_pos (by decide) (Nat.succ_pos _)
  let a := anchorWeight graph
  let rest : QProb := ⟨D-u,D,pos⟩
  let l := ExactLog.log (⟨D,2,pos,by decide⟩ : PositiveRatio)
  have total : QProb.Equiv (QProb.add rest a) QProb.one := by
    refine QProb.equiv_trans (QProb.add_mk_same_den D pos _ _) ?_
    have h : u ≤ D := anchorWeight_unit graph
    change ((D-u)+u)*1 = 1*D
    rw [Nat.sub_add_cancel h,Nat.mul_one,Nat.one_mul]
  have complement := complementary_mass rest a total
  have tail : Equiv (ExactLog.scaleRatio rest l).interpret (readMass rest*ᶜl.interpret) :=
    equiv_trans (ExactLog.interpret_scaleRatio rest l) (scaleRatio_mul rest l.interpret)
  have price : Equiv ((readMass rest*ᶜl.interpret)*ᶜlnTwo)
      ((one-ᶜreadMass a)*ᶜcellReferencePrice graph) :=
    equiv_trans (mul_assoc _ _ _) (mul_congr complement (equiv_refl _))
  change Equiv ((ExactLog.add (entropyTerm a) (ExactLog.scaleRatio rest l)).interpret*ᶜlnTwo) _
  exact equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl lnTwo))
    (equiv_trans (add_mul _ _ lnTwo) (add_congr (equiv_refl (entropyNatsCell a))
      (equiv_trans (mul_congr tail (equiv_refl lnTwo)) price)))

theorem logGap_formula : Equiv (logGap graph)
    (logNats ⟨2*codeSize graph-1,2,anchorWeight_pos graph,by decide⟩) := by
  let P := positiveMass (anchorWeight graph) (anchorWeight_pos graph)
  let Q := (positiveMass (cellMass graph) (by decide : 0 < 2)).inv
  have ratio : PositiveRatio.Equiv (P.mul Q) ⟨2*codeSize graph-1,2,anchorWeight_pos graph,by decide⟩ := by
    change ((2*codeSize graph-1)*(3*codeSize graph))*2 =
      (2*codeSize graph-1)*((3*codeSize graph)*2)
    rw [Nat.mul_assoc]
  exact equiv_trans (equiv_symm (add_mul _ _ lnTwo))
    (mul_congr (equiv_trans (equiv_symm (ExactLog.interpret_add _ _))
      (ExactLog.interpret_congr (by
        rw [ExactLog.log_mul]
        exact (ExactLog.log_equiv_log_iff _ _).mpr ratio))) (equiv_refl _))

/-- On nontrivial inputs the chosen codebook size gives a certified
gap of at least six nats. The proof uses the exact logarithm of
512 and the rational lower enclosure of ln(2). -/
theorem logGap_ge_six (many : 2 ≤ n) : qr[6,1] ≤ᶜ logGap graph := by
  have bound := (cellMass_bounds graph).2 (by omega : 0 < n)
  change 2*(384*n*n) ≤ 1*(3*codeSize graph) at bound
  have dimension := Nat.mul_le_mul (Nat.mul_le_mul_left 384 many) many
  have grid : 1024 ≤ codeSize graph := by omega
  have ratio : PositiveRatio.LE (PositiveRatio.ofNat 512 (by decide))
      ⟨2*codeSize graph-1,2,anchorWeight_pos graph,by decide⟩ := by
    change 512*2 ≤ (2*codeSize graph-1)*1
    omega
  have atom : Equiv (logNats (PositiveRatio.ofNat 512 (by decide))) (qr[9,1]*ᶜlnTwo) :=
    mul_congr (equiv_trans (ExactLog.interpret_congr (by decide +kernel :
      ExactLog.Equiv (ExactLog.log (PositiveRatio.ofNat 512 (by decide)))
        (ExactLog.ofSignedRatio ⟨9,1,by decide⟩))) (ExactLog.interpret_ofSignedRatio _)) (equiv_refl _)
  have nine := mul_le_mul_nonnegative (readMass_nonnegative ⟨9,1,by decide⟩) lnTwo_certified.1
  have six := (le_congr (polynomialIdentity 0 [] (rc[9,1]*ₚrc[2,3]) rc[6,1] (by decide +kernel))
    (equiv_symm atom)).mp nine
  exact le_trans six ((le_congr (equiv_refl _) (equiv_symm (logGap_formula graph))).mp
    (logNats_mono ratio))

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
