import Thesis.Probability.Distros.SharedSeedThreeWordTie
import Thesis.Probability.Distros.SharedSeedTargetConcentration

/-!
# Paying for split rejection in the three-word example

Select a heavy word with the larger rejection fibre of the two.
The two heavy target masses are equal. Their repaired mass
difference is therefore exactly the difference of those two
rejection fibres. The lighter word stays below the selected
heavy word by a fixed positive mass gap.

A first variation alone vanishes when the two heavy rejection
fibres are equal. Keeping the KL term supplies twice the square
of the rejection mass outside the selected fibre. Together these
terms charge at least total rejection times the other heavy
fibre, plus a fixed price on light rejection. This is the scale
needed for a cubic converse that allows arbitrary splitting.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct Distance

local instance tieConcentrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- The selected centre is either of the two tied target modes. -/
def heavyWord (b : Bool) : Word 5 := if b then first else second

/-- The other tied mode, used to measure the smaller heavy fibre. -/
def otherHeavyWord (b : Bool) : Word 5 := heavyWord (!b)

private theorem selectedIn (b : Bool) : heavyWord b ∈ code.grid.cells := by cases b <;> decide +kernel
private theorem otherIn (b : Bool) : otherHeavyWord b ∈ code.grid.cells := selectedIn (!b)
private theorem lightIn : light ∈ code.grid.cells := by decide +kernel
private theorem heavyApart (b : Bool) : otherHeavyWord b ≠ heavyWord b := by cases b <;> decide +kernel
private theorem lightApart (b : Bool) : light ≠ heavyWord b := by cases b <;> decide +kernel

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio
private def nats (x : ExactLog) : ConstructiveReal := mul x.interpret lnTwo

private theorem eqReal {a b : QProb} (same : QProb.Equiv a b) : Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem leReal {a b : QProb} (order : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem realAdd (a b : QProb) : Equiv (qreal (QProb.add a b)) (add (qreal a) (qreal b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact equiv_symm (ofSignedRatio_add _ _)

private theorem nonnegative (p : QProb) : LE zero (qreal p) := leReal (QProb.zero_le p)

private theorem ratios_ge_gap (B : Distro (Word 5)) (v w : Word 5)
    (vLive : 0 < (B.pmf v).num) (wLive : 0 < (B.pmf w).num)
    (ordered : QProb.LE (B.pmf w) (B.pmf v)) :
    LE (sub (qreal (B.pmf v)) (qreal (B.pmf w))) (nats (flipScore B v w)) := by
  let V : PositiveRatio := ⟨(B.pmf v).num,(B.pmf v).den,vLive,(B.pmf v).den_pos⟩
  let W : PositiveRatio := ⟨(B.pmf w).num,(B.pmf w).den,wLive,(B.pmf w).den_pos⟩
  have mass := natural_log_ratio_ge_mass_gap W V ordered (B.record.probVal_le_one (singletonEvent v))
  exact (le_congr (equiv_refl _) (mul_congr (ExactLog.interpret_congr
    (ExactLog.equiv_symm (flipScore_log_ratio B v w vLive wLive))) (equiv_refl _))).mp mass

private theorem sum_rejection {Z : Type u} [DecidableEq Z] (model : Protocol Z 5) (b : Bool) :
    QProb.Equiv (QProb.add (code.rejectionAt model (heavyWord b))
      (QProb.add (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model light))) (code.rejection model) := by
  let F := code.rejectionAt model first
  let S := code.rejectionAt model second
  let T := code.rejectionAt model light
  have raw := code.rejectionAt_sum model
  change QProb.Equiv (QProb.add F (QProb.add S (QProb.add T QProb.zero))) _ at raw
  have base : QProb.Equiv (QProb.add F (QProb.add S T)) (code.rejection model) :=
    QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (QProb.add_zero _)))) raw
  cases b
  · exact QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc _ _ _)) (QProb.equiv_trans
      (QProb.add_congr (QProb.add_comm _ _) (QProb.equiv_refl _))
      (QProb.equiv_trans (QProb.add_assoc _ _ _) base))
  · exact base

set_option maxHeartbeats 1300000 in
/-- The selected heavy fibre can be chosen by one rational comparison.
The entropy cost of splitting across the tied words is at least the
product of total rejection and the smaller heavy fibre's rejection. -/
theorem tied_rejection_charge {Z : Type u} [DecidableEq Z] (model : Protocol Z 5)
    {threshold : QProb} (fit : code.TargetFeasible model target threshold) (b : Bool)
    (peak : QProb.LE (code.rejectionAt model (otherHeavyWord b)) (code.rejectionAt model (heavyWord b)))
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) (pivot : Fin 5) :
    let a := model.proposal.probVal code.accept
    let B := code.rejectionLedger model
    let ref := code.nonuniformOneFlip (heavyWord b) a fit.supported (model.proposal.probVal_le_one code.accept)
      target targetSupport (positive (heavyWord b) (selectedIn b)) (selectedIn b) pivot
    LE (add (mul (qreal (code.rejection model)) (qreal (code.rejectionAt model (otherHeavyWord b))))
      (mul (qreal (targetConcentrationRadius target).toQProb) (qreal (code.rejectionAt model light))))
      (sub (nats (B.entropy code.grid (code.rejectionLedger_support model))) (nats ref.cost)) := by
  intro a B ref
  let v := heavyWord b
  let w := otherHeavyWord b
  let D := code.rejection model
  let h := code.rejectionAt model v
  let p := code.rejectionAt model w
  let l := code.rejectionAt model light
  let m := (targetConcentrationRadius target).toQProb
  let added := code.rejectionAt model
  let kept := QProb.mul a (target.pmf v)
  let rs : ref.seed.AlmostSurely (fun z => z ∈ code.grid.cells) := ref.support
  have bs := code.rejectionLedger_support model
  have live := targetRejectionLedger_positive code model target fit positive
  have rd := sum_rejection model b
  have atV := targetRejectionLedger_pmf code model target fit v (selectedIn b)
  have atW := targetRejectionLedger_pmf code model target fit w (otherIn b)
  have heavySame : QProb.Equiv (target.pmf w) (target.pmf v) := by
    change QProb.Equiv (target.pmf (otherHeavyWord b)) (target.pmf (heavyWord b))
    cases b <;> decide +kernel
  have lighter : QProb.LT (target.pmf light) (target.pmf v) := by
    change QProb.LT (target.pmf light) (target.pmf (heavyWord b))
    cases b <;> decide +kernel
  have WShape : QProb.Equiv (B.pmf w) (QProb.add kept p) :=
    QProb.equiv_trans atW (QProb.add_congr (QProb.mul_congr (QProb.equiv_refl _) heavySame) (QProb.equiv_refl _))
  have rate := model.proposal.probVal_le_one code.accept
  have rejectEq : QProb.Equiv (otherMass a) D := by
    let R := model.proposal
    have split := (eventMass_add_complement R.atoms code.accept).trans R.total_mass
    change a.num+D.num = R.den at split
    change (R.den-a.num)*R.den = D.num*R.den
    exact congrArg (·*R.den) (by omega)
  have departed : QProb.Equiv (ref.seed.pmf v) (QProb.add (B.pmf v) (QProb.add p l)) := by
    have profile := code.nonuniformOneFlip_seed_pmf v a fit.supported rate target targetSupport
      (positive v (selectedIn b)) (selectedIn b) pivot v
    rw [if_pos rfl] at profile
    exact QProb.equiv_trans profile (QProb.equiv_trans
      (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_trans rejectEq (QProb.equiv_symm rd)))
      (QProb.equiv_trans (QProb.equiv_symm (QProb.add_assoc _ _ _))
        (QProb.add_congr (QProb.equiv_symm atV) (QProb.equiv_refl _))))
  have accounted (z : Word 5) (inside : z ∈ code.grid.cells) (apart : z ≠ v) :
      QProb.Equiv (B.pmf z) (QProb.add (ref.seed.pmf z) (added z)) := by
    have profile := code.nonuniformOneFlip_seed_pmf v a fit.supported rate target targetSupport
      (positive v (selectedIn b)) (selectedIn b) pivot z
    rw [if_neg apart] at profile
    exact QProb.equiv_trans (targetRejectionLedger_pmf code model target fit z inside)
      (QProb.add_congr (QProb.equiv_symm (QProb.equiv_trans profile (QProb.add_zero _))) (QProb.equiv_refl _))
  have KL := entropy_concentration_with_squared_gap code.grid ref.seed B rs bs live v added (QProb.add p l)
    accounted departed
  have massOrder : QProb.LE (B.pmf w) (B.pmf v) :=
    QProb.le_congr (QProb.equiv_symm WShape) (QProb.equiv_symm atV) (QProb.add_le_add (QProb.le_refl _) peak)
  have lightGap := target_rejection_gap code model target fit v light (selectedIn b) lightIn lighter near
  have lightOrder := QProb.le_trans (QProb.le_add_left _ _) lightGap
  have heavyLogs := ratios_ge_gap B v w (live v (selectedIn b)) (live w (otherIn b)) massOrder
  have lightLogs := ratios_ge_gap B v light (live v (selectedIn b)) (live light lightIn) lightOrder
  have Hshape : Equiv (sub (qreal (B.pmf v)) (qreal (B.pmf w))) (sub (qreal h) (qreal p)) := by
    refine equiv_trans (add_congr (equiv_trans (eqReal atV) (realAdd _ _))
      (neg_congr (equiv_trans (eqReal WShape) (realAdd _ _)))) ?_
    let Expr := RationalPolynomial.Expression 3
    let S : Expr := .coordinate 0
    let H : Expr := .coordinate 1
    let P : Expr := .coordinate 2
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub (.add S H) (.add S P)) (.sub H P)
      (by decide +kernel) (fun j => match j.val with | 0 => qreal kept | 1 => qreal h | _ => qreal p)
  have lightLower : LE (qreal m) (nats (flipScore B v light)) := by
    have wider := (le_congr (realAdd _ _) (equiv_refl _)).mp (leReal lightGap)
    have shift : LE (qreal m) (sub (qreal (B.pmf v)) (qreal (B.pmf light))) :=
      (le_congr (add_sub_cancel _ _) (equiv_refl _)).mp
        (add_le_add wider (le_refl (neg (qreal (B.pmf light)))))
    exact le_trans shift lightLogs
  let row := fun z => if z = v then zero else mul (qreal (added z)) (nats (flipScore B v z))
  have order : code.grid.cells.Perm [v,w,light] := by
    change code.grid.cells.Perm [heavyWord b,otherHeavyWord b,light]
    cases b
    · exact List.Perm.swap second first [light]
    · exact List.Perm.refl _
  have splitScore : Equiv (listSum (code.grid.cells.map row))
      (add (mul (qreal p) (nats (flipScore B v w))) (mul (qreal l) (nats (flipScore B v light)))) := by
    refine equiv_trans (listSum_perm (order.map row)) ?_
    change Equiv (add (row v) (add (row w) (add (row light) zero))) _
    have headZero : row v = zero := if_pos rfl
    have otherValue : row w = mul (qreal p) (nats (flipScore B v w)) := if_neg (heavyApart b)
    have lightValue : row light = mul (qreal l) (nats (flipScore B v light)) := if_neg (lightApart b)
    rw [headZero,otherValue,lightValue]
    exact equiv_trans (zero_add _) (add_congr (equiv_refl _) (add_zero _))
  have logsBound := (le_congr (equiv_refl _) (equiv_symm splitScore)).mp
    (add_le_add (mul_le_mul_nonnegative (nonnegative p)
      ((le_congr Hshape (equiv_refl _)).mp heavyLogs))
      (mul_le_mul_nonnegative (nonnegative l) lightLower))
  let two := qreal (QProb.ofNat 2)
  let H := qreal h
  let P := qreal p
  let L := qreal l
  let M := qreal m
  have square := mul_congr (mul_congr (realAdd p l) (realAdd p l)) (equiv_refl two)
  have combined := le_trans (add_le_add (le_refl _) logsBound) KL
  have reduced := (le_congr (add_congr square (equiv_refl _)) (equiv_refl _)).mp combined
  have scalar : Equiv (add (mul (mul (add P L) (add P L)) two) (add (mul P (sub H P)) (mul L M)))
      (add (add (mul (add H (add P L)) P) (mul M L))
        (add (mul (qreal (QProb.ofNat 3)) (mul P L)) (mul two (mul L L)))) := by
    let Expr := RationalPolynomial.Expression 4
    let H : Expr := .coordinate 0
    let X : Expr := .coordinate 1
    let Y : Expr := .coordinate 2
    let M : Expr := .coordinate 3
    let two : Expr := .constant ⟨2,1,by decide⟩
    let three : Expr := .constant ⟨3,1,by decide⟩
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.add (.mul (.mul (.add X Y) (.add X Y)) two) (.add (.mul X (.sub H X)) (.mul Y M)))
      (.add (.add (.mul (.add H (.add X Y)) X) (.mul M Y))
        (.add (.mul three (.mul X Y)) (.mul two (.mul Y Y))))
      (by decide +kernel) (fun j => match j.val with | 0 => qreal h | 1 => qreal p | 2 => qreal l | _ => qreal m)
  have totalEq : Equiv (add H (add P L)) (qreal D) :=
    equiv_trans (add_congr (equiv_refl _) (equiv_symm (realAdd p l)))
      (equiv_trans (equiv_symm (realAdd h (QProb.add p l))) (eqReal rd))
  have slack : LE zero (add (mul (qreal (QProb.ofNat 3)) (mul P L)) (mul two (mul L L))) :=
    (le_congr (zero_add _) (equiv_refl _)).mp (add_le_add
      (mul_nonnegative (nonnegative _) (mul_nonnegative (nonnegative p) (nonnegative l)))
      (mul_nonnegative (nonnegative _) (square_nonnegative _)))
  exact le_trans ((le_congr (equiv_trans (add_zero _) (add_congr
      (mul_congr totalEq (equiv_refl _)) (equiv_refl _))) (equiv_symm scalar)).mp
    (add_le_add (le_refl _) slack)) reduced

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
