import Thesis.Probability.Distros.SharedSeedTargetConcentration
import Thesis.Probability.Distros.SharedSeedTargetDirectedScore
import Thesis.Probability.Distros.SharedSeedTargetLogTransfer
import Thesis.Probability.Distros.SharedSeedNonuniformConverse

/-!
# A common radius for nonuniform transfer converses

Choose a fixed small tolerance for total nondominant seed mass.
The modal entropy continuity theorem supplies it for every
competitive candidate. Its size simultaneously keeps the dominant
seed weights positive, makes the conditional surprisal of a
discarded label pay its transfer score, and leaves room to absorb
the discarded part of the quadratic KL estimate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance converseRadiusWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def bitUnits : Nat := RationalLogSecant.limit.naturalUpper
private theorem bitUnits_pos : 0 < bitUnits := RationalLogSecant.limit.naturalUpper_pos

private def outsideExponent {A : Type u} (target : Distro A) : Nat := target.record.den+1+bitUnits

/-- Cap on a discarded label's probability inside its modal fibre. -/
def targetOutsideCap {A : Type u} (target : Distro A) : PositiveRatio :=
  ⟨1,2^outsideExponent target,by decide,Nat.pow_pos (by decide)⟩

/-- Small fixed ceiling on total nondominant mass. Each term in
the denominator supports one comparison used by the converse. -/
def targetOutsideTolerance {n : Nat} (code : Code n) (target : Distro (Word n)) : QProb :=
  let D := target.record.den
  let K := code.grid.cells.length*(2*D)
  ⟨1,4*D*D+(2*D)*(targetOutsideCap target).den+4*K+1,by omega⟩

/-- Actual rejection at this positive rational radius satisfies all
the near-certainty, continuity and reference-floor requirements. -/
def targetGeometryRadius {n : Nat} (code : Code n) (target : Distro (Word n)) : QProb :=
  let D := target.record.den
  let t := code.grid.continuityThreshold (targetOutsideTolerance code target)
  ⟨1,(code.nonuniformRejectionRadius target).den+(n+2)*t.den+4*D+(2*D)*(n+1)+1,by omega⟩

/-- Extract the four comparisons from the common radius without
changing the rejection of a physical protocol. -/
theorem targetGeometryRadius_checks {n : Nat} (code : Code n) (target : Distro (Word n)) (r : QProb)
    (small : QProb.LE r (targetGeometryRadius code target)) :
    code.NonuniformNear target r ∧
      QProb.LE (QProb.scale (n+2) r) (code.grid.continuityThreshold (targetOutsideTolerance code target)) ∧
      QProb.LE r (targetConcentrationRadius target).toQProb ∧
      QProb.LE (QProb.scale (n+1) r)  ⟨1,2*target.record.den,Nat.mul_pos (by decide) target.record.den_pos⟩ := by
  let D := target.record.den
  let t := code.grid.continuityThreshold (targetOutsideTolerance code target)
  let rad := targetGeometryRadius code target
  have within (factor : Nat) (le : factor ≤ rad.den) : r.num*factor ≤ r.den := by
    refine Nat.le_trans (Nat.mul_le_mul_left r.num le) ?_
    simpa only [QProb.LE,rad,targetGeometryRadius,Nat.one_mul] using small
  have leFirst : (code.nonuniformRejectionRadius target).den ≤ rad.den := by
    change (code.nonuniformRejectionRadius target).den ≤
      (code.nonuniformRejectionRadius target).den+(n+2)*t.den+4*D+(2*D)*(n+1)+1
    omega
  have leCont : (n+2)*t.den ≤ rad.den := by
    change (n+2)*t.den ≤ (code.nonuniformRejectionRadius target).den+(n+2)*t.den+4*D+(2*D)*(n+1)+1
    omega
  have leGap : 4*D ≤ rad.den := by
    change 4*D ≤ (code.nonuniformRejectionRadius target).den+(n+2)*t.den+4*D+(2*D)*(n+1)+1
    omega
  have leK : (2*D)*(n+1) ≤ rad.den := by
    change (2*D)*(n+1) ≤ (code.nonuniformRejectionRadius target).den+(n+2)*t.den+4*D+(2*D)*(n+1)+1
    omega
  refine ⟨code.nonuniformNear_of_radius (target := target) r ?_,?_,?_,?_⟩
  · change r.num*(code.nonuniformRejectionRadius target).den ≤ 1*r.den
    simpa only [Nat.one_mul] using within _ leFirst
  · change ((n+2)*r.num)*t.den ≤ 1*r.den
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using within _ leCont
  · change r.num*(4*D) ≤ 1*r.den
    simpa only [Nat.one_mul] using within _ leGap
  · change ((n+1)*r.num)*(2*D) ≤ 1*r.den
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using within _ leK

/-- The ceiling on discarded seed mass pays all three rational
constraints needed before extracting the leading coefficient. -/
theorem targetOutsideTolerance_checks {n : Nat} (code : Code n) (target : Distro (Word n)) (A : QProb)
    (outside : QProb.LE A (targetOutsideTolerance code target)) :
    let D := target.record.den
    let K := code.grid.cells.length*(2*D)
    QProb.LE A ⟨1,4*D*D,Nat.mul_pos (Nat.mul_pos (by decide) target.record.den_pos) target.record.den_pos⟩ ∧
      QProb.LE A (QProb.mul (targetOutsideCap target).toQProb
        ⟨1,2*D,Nat.mul_pos (by decide) target.record.den_pos⟩) ∧
      QProb.LE (QProb.scale K A) ⟨1,4,by decide⟩ := by
  intro D K
  let t := targetOutsideTolerance code target
  let G := targetOutsideCap target
  have within (factor : Nat) (le : factor ≤ t.den) : A.num*factor ≤ A.den := by
    refine Nat.le_trans (Nat.mul_le_mul_left A.num le) ?_
    change A.num*t.den ≤ 1*A.den at outside
    simpa only [Nat.one_mul] using outside
  have first : 4*D*D ≤ t.den := by
    change 4*D*D ≤ 4*D*D+(2*D)*G.den+4*K+1
    omega
  have second : (2*D)*G.den ≤ t.den := by
    change (2*D)*G.den ≤ 4*D*D+(2*D)*G.den+4*K+1
    omega
  have third : 4*K ≤ t.den := by
    change 4*K ≤ 4*D*D+(2*D)*G.den+4*K+1
    omega
  refine ⟨?_,?_,?_⟩
  · change A.num*(4*D*D) ≤ 1*A.den
    simpa only [Nat.one_mul] using within _ first
  · change A.num*(G.den*(2*D)) ≤ (1*1)*A.den
    simpa only [Nat.one_mul,Nat.mul_comm G.den] using within _ second
  · change (K*A.num)*4 ≤ 1*A.den
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using within _ third

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem scale_real (p : QProb) (s : ExactLog) :
    Equiv (nats (ExactLog.scaleRatio p s)) (mul (qreal p) (nats s)) :=
  equiv_trans (mul_congr (ExactLog.interpret_scaleRatio _ _) (equiv_refl _))
    (equiv_trans (mul_congr (scaleRatio_mul _ _) (equiv_refl _)) (mul_assoc _ _ _))

private theorem leReal {p q : QProb} (below : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem lnTwo_nonneg : LE zero lnTwo :=
  le_trans (leReal (QProb.zero_le RationalLogSecant.limit.positiveInverseLower.toQProb)) lnTwo_lower

private theorem bit_payment : LE one (mul (qreal (QProb.ofNat bitUnits)) lnTwo) := by
  let p : QProb := ⟨1,bitUnits,bitUnits_pos⟩
  have lower : LE (qreal p) lnTwo := lnTwo_lower
  have scaled := mul_le_mul_nonnegative (leReal (QProb.zero_le (QProb.ofNat bitUnits))) lower
  have oneEq : Equiv (mul (qreal (QProb.ofNat bitUnits)) (qreal p)) one := by
    refine equiv_trans (ofSignedRatio_mul _ _) ?_
    rw [← QProb.toSignedRatio_mul]
    exact eqReal (q := QProb.one) (by
      simp only [p,QProb.Equiv,QProb.mul,QProb.one,QProb.ofNat,Nat.one_mul,Nat.mul_one])
  exact (le_congr oneEq (equiv_refl _)).mp scaled

/-- A competitive candidate's outside mass can absorb the full
weighted score of discarded proposals and leave one further nat
per unit of discarded seed mass. -/
theorem target_pay_discarded {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)
    (target : Distro (Word n)) {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid)
    (competitive : ExactLog.LE model.cost (target.entropy code.grid targetSupport))
    (small : QProb.LE (code.rejection model) (targetGeometryRadius code target)) :
    let D := target.record.den
    let A := qreal (code.outsideMass model)
    let score := Code.targetScore (code.rejectionLedger model)
    let discarded := model.seed.nondominant (code.modal model) model.grid
    let cap := nats (ExactLog.ofSignedRatio (QProb.ofNat (D+1)).toSignedRatio)
    LE (nats (code.directedScore model discarded score)) (mul cap A) ∧
      LE (add (mul cap A) A) (nats (code.modalLoss model)) := by
  intro D A score discarded cap
  let tol := targetOutsideTolerance code target
  let e := code.rejection model
  let G := targetOutsideCap target
  let capBits := ExactLog.ofSignedRatio (QProb.ofNat (D+1)).toSignedRatio
  have dims := targetGeometryRadius_checks code target e small
  have outer := fit.outside_le_of_entropy_continuity code model targetSupport competitive tol Nat.zero_lt_one dims.2.1
  have checks := targetOutsideTolerance_checks code target (code.outsideMass model) outer
  have capPositive : ExactLog.LE ExactLog.zero capBits :=
    (ExactLog.ofSignedRatio_le_iff SignedRatio.zero (QProb.ofNat (D+1)).toSignedRatio).mpr (by
      simp only [SignedRatio.zero,QProb.toSignedRatio,QProb.ofNat,Int.zero_mul]
      exact Int.natCast_nonneg _)
  have scoreBound := code.directedScore_le_seed_mass model discarded score capBits capPositive
    (fun x xIn y yIn => target_rejection_log_cap code model target fit positive x y xIn yIn dims.2.2.1)
  have pay := fit.modalLoss_ge_outside_cap code model e dims.1 (QProb.le_refl e) positive G checks.2.1
  have logG : ExactLog.Equiv (ExactLog.log G.inv) (ExactLog.ofSignedRatio (QProb.ofNat (D+1+bitUnits)).toSignedRatio) := by
    simp only [G,D,targetOutsideCap,outsideExponent,ExactLog.Equiv,ExactLog.log,ExactLog.ofSignedRatio,
      PositiveRatio.inv,PositiveRatio.Equiv,PositiveRatio.toQProb,PositiveRatio.pow,
      QProb.Equiv,QProb.ofNat,QProb.toSignedRatio,Int.toNat_natCast,Int.toNat_neg_natCast,Nat.mul_one,
      Nat.pow_zero,Nat.pow_one]
  have payReal := mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono pay)
  refine ⟨(le_congr (equiv_refl _) (equiv_trans (scale_real _ _) (mul_comm _ _))).mp
      (mul_le_mul_nonnegative_right lnTwo_nonneg (ExactLog.interpret_mono scoreBound)),?_⟩
  have logRead : Equiv (nats (ExactLog.log G.inv)) (add cap (mul (qreal (QProb.ofNat bitUnits)) lnTwo)) := by
    refine equiv_trans (mul_congr (ExactLog.interpret_congr logG) (equiv_refl _)) ?_
    refine equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio (QProb.ofNat (D+1+bitUnits)).toSignedRatio)
      (equiv_refl lnTwo)) ?_
    let first := QProb.ofNat (D+1)
    let second := QProb.ofNat bitUnits
    have rationalSum : QProb.Equiv (QProb.ofNat (D+1+bitUnits)) (QProb.add first second) := by
      simp only [first,second,QProb.Equiv,QProb.ofNat,QProb.add,Nat.mul_one]
    have analyticSum : Equiv (add (qreal first) (qreal second)) (qreal (QProb.add first second)) := by
      unfold qreal
      rw [QProb.toSignedRatio_add]
      exact ofSignedRatio_add first.toSignedRatio second.toSignedRatio
    have sum := equiv_trans (eqReal rationalSum) (equiv_symm analyticSum)
    have main : Equiv (mul (qreal (QProb.ofNat (D+1))) lnTwo) cap :=
      mul_congr (equiv_symm (ExactLog.interpret_ofSignedRatio (QProb.ofNat (D+1)).toSignedRatio)) (equiv_refl lnTwo)
    exact equiv_trans (mul_congr sum (equiv_refl lnTwo)) (equiv_trans (add_mul _ _ _)
      (add_congr main (equiv_refl (mul (qreal (QProb.ofNat bitUnits)) lnTwo))))
  have ledgerRead : Equiv (nats (ExactLog.scaleRatio (code.outsideMass model) (ExactLog.log G.inv)))
      (add (mul cap A) (mul (mul (qreal (QProb.ofNat bitUnits)) lnTwo) A)) :=
    equiv_trans (scale_real _ _) (equiv_trans (mul_comm _ _) (equiv_trans
      (mul_congr logRead (equiv_refl _)) (add_mul _ _ _)))
  have A0 := leReal (QProb.zero_le (code.outsideMass model))
  have extra := (le_congr (one_mul _) (equiv_refl _)).mp (mul_le_mul_nonnegative_right A0 bit_payment)
  exact le_trans (add_le_add (le_refl _) extra) ((le_congr ledgerRead (equiv_refl _)).mp payReal)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
