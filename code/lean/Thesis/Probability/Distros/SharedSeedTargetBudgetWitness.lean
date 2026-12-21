import Thesis.Probability.Distros.SharedSeedTargetReferenceContinuity
import Thesis.Probability.Distros.SharedSeedTargetHomogeneousGain
import Thesis.Probability.Distros.SharedSeedTargetWitnessScale
import Thesis.Probability.Distros.SharedSeedTargetPowerBound

/-!
# The nonuniform geometry witness at the promised rate

Use a rational direction within one budget unit of the weighted
supremum. The exact target correction applies after selecting a
scale on the feasible side of the promise. The scale accuracy is
the product of the higher-order budget power and the coordinate
threshold for entropy continuity. The four ingredients preserve
the exact accepted target and compare against the exact, unexpanded
one-flip cost at the promised rate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance targetBudgetWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem nonnegative (p : QProb) : LE zero (qreal p) := leReal (QProb.zero_le p)

private theorem lnTwo_nonneg : LE zero lnTwo :=
  le_trans (nonnegative RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower

private theorem lnTwo_unit : LE lnTwo one :=
  (le_congr (one_mul _) coefficient_mul_lnTwo).mp
    (mul_le_mul_nonnegative_right lnTwo_nonneg RationalLogSecant.one_le_limit)

private theorem nats_of_bits_allowance {x y : ConstructiveReal} {r : QProb}
    (order : LE x (add y (qreal r))) : LE (mul x lnTwo) (add (mul y lnTwo) (qreal r)) := by
  have scale := mul_le_mul_nonnegative_right lnTwo_nonneg order
  have spread := (le_congr (equiv_refl _) (add_mul _ _ _)).mp scale
  exact le_trans spread (add_le_add (le_refl _)
    ((le_congr (equiv_refl _) (mul_one _)).mp (mul_le_mul_nonnegative (nonnegative r) lnTwo_unit)))

private theorem nats_of_exact_allowance (x y : ExactLog) (r : QProb)
    (order : ExactLog.LE x (ExactLog.add y (ExactLog.ofSignedRatio r.toSignedRatio))) :
    LE (nats x) (add (nats y) (qreal r)) := by
  have actual := (le_congr (equiv_refl _) (equiv_trans (ExactLog.interpret_add _ _)
    (add_congr (equiv_refl _) (ExactLog.interpret_ofSignedRatio _)))).mp (ExactLog.interpret_mono order)
  exact nats_of_bits_allowance actual

private theorem power_mono {a b : QProb} (below : QProb.LE a b) (k : Nat) :
    QProb.LE (oddsPower a k) (oddsPower b k) := by
  induction k with
  | zero => exact QProb.le_refl _
  | succ k ih => exact QProb.mul_le_mul below ih

private theorem power_nat (n k : Nat) : QProb.Equiv (oddsPower (QProb.ofNat n) k) (QProb.ofNat (n^k)) := by
  induction k with
  | zero => exact QProb.equiv_refl _
  | succ k ih =>
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) ih) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.pow_succ,Nat.mul_one]
    rw [Nat.mul_comm n]

private theorem power_positive (q : QProb) (live : 0 < q.num) (k : Nat) :
    0 < (oddsPower q k).num := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos live ih

private theorem scaled_add (i j : Nat) (r : QProb) :
    Equiv (add (qreal (QProb.scale i r)) (qreal (QProb.scale j r)))
      (qreal (QProb.scale (i+j) r)) :=
  equiv_trans (addReal _ _) (eqReal (QProb.equiv_trans
    (QProb.add_mk_same_den r.den r.den_pos _ _) (by simp only [QProb.Equiv,QProb.scale,Nat.add_mul])))

/-- One-sided witness allowance for a degree k+1 correction.
The first term pays for the shape of the odds and their calibration,
the second for approximating the direction, and the final one for
comparing the two exact reference costs. -/
def targetWitnessConstant (den rows k : Nat) : Nat :=
  (rows*den)*targetWitnessPowerConstant den k+den^k+1

set_option maxHeartbeats 2200000 in
/-- Rational protocols realize the proposed nonuniform leading term
within an explicit order-(k+2) error at the promised rejection.
Only the lower direction is asserted here. -/
theorem target_witness_at_budget {n : Nat} (code : Code n) (target : Distro (Word n))
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, QProb.LE (target.pmf w) (target.pmf center))
    (k : Nat) (separated : SeparatedAt code 2) (pivot : Fin n) (budget : PositiveRatio)
    (strict : budget.num < budget.den)
    (small : QProb.LE budget.toQProb ⟨1,4*target.record.den*target.record.den,
      Nat.mul_pos (Nat.mul_pos (by decide) target.record.den_pos) target.record.den_pos⟩) :
    let e := budget.toQProb
    let a := otherMass e
    let ref := code.nonuniformOneFlip center a (Nat.sub_pos_of_lt strict) (otherMass_bounded e)
      target targetSupport (positive center listed) listed pivot
    let coeff := targetFlipCoefficient code target positive center listed heaviest (k+1) pivot
    let rows := (targetFlipObjective code target positive center listed heaviest (k+1)).rows.length
    ∃ W : Protocol (Word n) n, code.TargetFeasible W target a ∧
      LE (mul coeff (qreal (oddsPower e (k+1))))
        (add (sub (nats ref.cost) (nats W.cost))
          (qreal (QProb.scale (targetWitnessConstant target.record.den rows k) (oddsPower e (k+2))))) := by
  intro e a ref coeff rows
  let D := target.record.den
  let R := oddsPower e (k+2)
  let t := code.grid.continuityThreshold R
  let precision := QProb.mul R t
  let obj := targetFlipObjective code target positive center listed heaviest (k+1)
  let weights := obj.approximateWeights pivot budget
  let V := nats (obj.score weights)
  let L := mul (obj.value pivot) lnTwo
  let q : PositiveRatio := ⟨(target.pmf center).num,(target.pmf center).den,
    positive center listed,(target.pmf center).den_pos⟩
  let K := oddsPower q.inv.toQProb k
  let P := QProb.mul K (oddsPower e (k+1))
  have eUnit : QProb.LE e QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_of_lt strict
  have RUnit : QProb.LE R QProb.one :=
    QProb.le_congr (QProb.equiv_refl _) (by simpa only [Nat.one_pow] using power_nat 1 (k+2))
      (power_mono eUnit (k+2))
  have tUnit : QProb.LE t QProb.one := by
    change 1*1 ≤ 1*t.den
    simpa only [Nat.one_mul] using t.den_pos
  have precisionR : QProb.LE precision R :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) tUnit)
  have precisionT : QProb.LE precision t :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.one_mul _) (QProb.mul_le_mul RUnit (QProb.le_refl _))
  have RLive : 0 < R.num := power_positive e budget.num_pos (k+2)
  obtain ⟨scale,scaleSmall,fit,under,close⟩ := exists_calibrated_target_product code target targetSupport
    positive separated center listed (positive center listed) weights e precision (Nat.mul_pos RLive Nat.zero_lt_one) small
  let odds := Code.scaledOdds weights.prob scale
  let W := code.targetProduct target center odds listed (positive center listed)
  let r := code.rejection W
  let b := W.proposal.probVal code.accept
  let actualRef := code.nonuniformOneFlip center b fit.supported (W.proposal.probVal_le_one code.accept)
    target targetSupport (positive center listed) listed pivot
  refine ⟨W,fit,?_⟩
  have halfScale : QProb.LE scale half := by
    refine QProb.le_trans scaleSmall ?_
    change 1*2 ≤ 1*(2*D)
    simpa only [Nat.one_mul] using Nat.le_mul_of_pos_right 2 target.record.den_pos
  have oddsSmall := scaled_lt_one weights scale halfScale
  have scaleUnit : QProb.LT scale QProb.one := by
    change scale.num*2 ≤ 1*scale.den at halfScale
    change scale.num*1 < 1*scale.den
    have live := scale.den_pos
    omega
  have cap (i : Fin n) : QProb.LE (odds i) ⟨1,D,target.record.den_pos⟩ := by
    have below := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
      (QProb.mul_le_mul (QProb.le_refl scale) (weights.bounded i))
    exact QProb.le_trans below (QProb.le_trans scaleSmall (by
      change 1*D ≤ 1*(2*D)
      simpa only [Nat.one_mul] using Nat.le_mul_of_pos_left D (by decide : 0 < 2)))
  have fits := code.targetProduct_fits_of_small target center odds listed positive separated oddsSmall cap
  have gain := target_witness_homogeneous_gain code target targetSupport positive center listed heaviest
    (k+1) (Nat.succ_pos k) weights scale oddsSmall fits pivot
  have normalized : QProb.Equiv (QProb.add b r) QProb.one := by
    let record := W.proposal
    have counts := (eventMass_add_complement record.atoms code.accept).trans record.total_mass
    change b.num+r.num = b.den at counts
    refine QProb.equiv_trans (QProb.add_mk_same_den b.den b.den_pos b.num r.num) ?_
    change (b.num+r.num)*1 = 1*b.den
    rw [counts,Nat.one_mul,Nat.mul_one]
  have bEq : b = otherMass r := by
    let record := W.proposal
    have counts := (eventMass_add_complement record.atoms code.accept).trans record.total_mass
    change b.num+r.num = b.den at counts
    have denEq : r.den = b.den := rfl
    have remain : r.den-r.num = b.num := by omega
    change (⟨b.num,b.den,b.den_pos⟩ : QProb) = ⟨r.den-r.num,r.den,r.den_pos⟩
    rw [remain]
    rfl
  have rUnit : QProb.LE r QProb.one := W.proposal.probVal_le_one (complement code.accept)
  have bUnit : QProb.LE b QProb.one := W.proposal.probVal_le_one code.accept
  have actualClose : QProb.LE b (QProb.add a t) := by
    rw [bEq]
    exact Code.otherMass_le_add_of_reverse rUnit eUnit
      (QProb.le_trans close (QProb.add_le_add (QProb.le_refl _) precisionT))
  have referenceEq := (target_one_flip_cost_continuity code target targetSupport center listed (positive center listed)
    pivot b a R fit.supported (Nat.sub_pos_of_lt strict) bUnit (otherMass_bounded e) RLive actualClose
    (QProb.le_trans fit.rate (QProb.le_add_left _ _))).1
  have gapClose : LE (sub (nats actualRef.cost) (nats W.cost))
      (add (sub (nats ref.cost) (nats W.cost)) (qreal R)) := by
    have raw := add_le_add (nats_of_exact_allowance _ _ _ referenceEq) (le_refl (neg (nats W.cost)))
    exact (le_congr (equiv_refl _) (equiv_trans (add_assoc _ _ _)
      (equiv_trans (add_congr (equiv_refl _) (add_comm _ _)) (equiv_symm (add_assoc _ _ _))))).mp raw
  have oddsFits := target_witness_rejection_le_scale code target targetSupport center listed (positive center listed)
    weights scale scaleUnit oddsSmall fits
  have inverse : QProb.LE q.inv.toQProb (QProb.ofNat D) := by
    change (target.pmf center).den*1 ≤ D*(target.pmf center).num
    rw [Nat.mul_one]
    exact Nat.le_mul_of_pos_right _ (positive center listed)
  let factor := QProb.mul (QProb.mul b q.toQProb) (oddsPower scale (k+1))
  let C₀ := targetWitnessPowerConstant D k
  let C₁ := (rows*D)*C₀
  let C₂ := D^k
  let powerError := QProb.scale C₀ R
  have power : QProb.LE P (QProb.add factor powerError) :=
    target_witness_budget_power_bound q D inverse b r scale e precision bUnit normalized
      oddsFits eUnit under close k precisionR
  have VNonneg : LE zero V := by
    have raw := mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono (obj.score_nonnegative weights))
    exact (le_congr (equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _))
      (zero_mul _)) (equiv_refl _)).mp raw
  have VBound : LE V (qreal (QProb.ofNat (rows*D))) := by
    have bits : LE (obj.score weights).interpret (qreal (QProb.ofNat (rows*D))) := obj.score_real_upper weights
    exact le_trans (mul_le_mul_nonnegative_right lnTwo_nonneg bits)
      ((le_congr (equiv_refl _) (mul_one _)).mp (mul_le_mul_nonnegative (nonnegative _) lnTwo_unit))
  have scalar : LE (mul (qreal P) V)
      (add (mul (qreal factor) V) (qreal (QProb.scale C₁ R))) := by
    have scaled : LE (mul (qreal P) V) (mul (qreal (QProb.add factor powerError)) V) :=
      mul_le_mul_nonnegative_right VNonneg (leReal power)
    have expand := (le_congr (equiv_refl (mul (qreal P) V))
      (equiv_trans (mul_congr (equiv_symm (addReal factor powerError)) (equiv_refl V))
        (add_mul (qreal factor) (qreal powerError) V))).mp scaled
    have errorEq : Equiv (mul (qreal (QProb.scale C₀ R)) (qreal (QProb.ofNat (rows*D))))
        (qreal (QProb.scale C₁ R)) := by
      refine equiv_trans (mulReal _ _) (eqReal ?_)
      simp only [C₁,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.mul_one]
      ac_rfl
    exact le_trans expand (add_le_add (le_refl _) ((le_congr (equiv_refl _) errorEq).mp
      (mul_le_mul_nonnegative (nonnegative _) VBound)))
  have grid : LE L (add V (qreal e)) := nats_of_bits_allowance (obj.value_witness pivot budget).2
  have objective : LE (mul (qreal P) L) (add (mul (qreal P) V) (qreal (QProb.scale C₂ R))) := by
    have weighted := (le_congr (equiv_refl _) (mul_add _ _ _)).mp
      (mul_le_mul_nonnegative (nonnegative P) grid)
    have KCap := QProb.le_congr (QProb.equiv_refl K) (power_nat D k) (power_mono inverse k)
    have ePart := QProb.mul_le_mul KCap (QProb.le_refl R)
    have expand : QProb.Equiv (QProb.mul P e) (QProb.mul K R) := by
      simp only [P,R,oddsPower,QProb.Equiv,QProb.mul]
      ac_rfl
    have capEq : QProb.Equiv (QProb.mul (QProb.ofNat (D^k)) R) (QProb.scale C₂ R) := by
      simp only [C₂,QProb.Equiv,QProb.mul,QProb.ofNat,QProb.scale,Nat.one_mul]
    exact le_trans weighted (add_le_add (le_refl _)
      ((le_congr (equiv_symm (equiv_trans (mulReal P e) (eqReal expand))) (eqReal capEq)).mp (leReal ePart)))
  have bound : LE (mul (qreal P) L)
      (add (add (add (sub (nats ref.cost) (nats W.cost)) (qreal R)) (qreal (QProb.scale C₁ R)))
        (qreal (QProb.scale C₂ R))) :=
    le_trans objective (add_le_add (le_trans scalar (add_le_add (le_trans gain gapClose) (le_refl _))) (le_refl _))
  have collectOne : Equiv (qreal R) (qreal (QProb.scale 1 R)) :=
    eqReal (by simp only [QProb.Equiv,QProb.scale,Nat.one_mul])
  have control : Equiv (mul coeff (qreal (oddsPower e (k+1)))) (mul (qreal P) L) := by
    have value : Equiv coeff (mul (qreal K) L) := by
      unfold coeff targetFlipCoefficient
      rw [show k+1-1 = k by omega]
      exact equiv_refl _
    refine equiv_trans (mul_congr value (equiv_refl _)) ?_
    refine equiv_trans (mul_assoc _ _ _) ?_
    refine equiv_trans (mul_congr (equiv_refl _) (mul_comm _ _)) ?_
    exact equiv_trans (equiv_symm (mul_assoc _ _ _)) (mul_congr (mulReal _ _) (equiv_refl _))
  have regroup : Equiv
      (add (add (add (sub (nats ref.cost) (nats W.cost)) (qreal R)) (qreal (QProb.scale C₁ R)))
        (qreal (QProb.scale C₂ R)))
      (add (sub (nats ref.cost) (nats W.cost)) (qreal (QProb.scale (targetWitnessConstant D rows k) R))) := by
    refine equiv_trans (add_assoc _ _ _) (equiv_trans (add_assoc _ _ _) ?_)
    apply add_congr (equiv_refl _)
    refine equiv_trans (add_congr collectOne (scaled_add C₁ C₂ R)) ?_
    have order : 1+(C₁+C₂) = targetWitnessConstant D rows k := by
      change 1+(C₁+C₂) = C₁+C₂+1
      ac_rfl
    exact equiv_trans (scaled_add 1 (C₁+C₂) R) (by rw [order]; exact equiv_refl _)
  exact (le_congr (equiv_symm control) regroup).mp bound

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
