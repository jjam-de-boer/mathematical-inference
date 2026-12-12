import Thesis.Probability.Distros.SharedSeedConcentration
import Thesis.Probability.ConstructiveRealLinearRows

/-!
For protocols competitive with the one-flip construction, the mass
outside the dominant labels is cubic in rejection. The deficiency of
the rejection second moment also gives a quantitative concentration
statement: a largest rejection fibre carries all but quadratic
rejected mass. The positive-rejection premise in the latter certificate
licenses precisely the cancellation of one rejection factor.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance rejectionPeakWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def halfReal := qreal ⟨1,2,by decide⟩

private def cq (x : ConstructiveReal) := mul x (mul x x)

private theorem qreal_le {a b : QProb} (ordered : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered)

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private def budget : ConstructiveReal :=
  mul code.concentrationConstant (cq (qreal (code.rejection model)))

private def factor : ConstructiveReal :=
  mul (qreal (QProb.ofNat code.grid.cells.length)) halfReal

private theorem factor_ge_half : LE halfReal code.factor := by
  have large : QProb.LE QProb.one (QProb.ofNat code.grid.cells.length) :=
    QProb.le_of_same_den rfl code.positive
  exact (le_congr (one_mul _) (equiv_refl _)).mp (mul_le_mul_nonnegative_right
    (qreal_le (QProb.zero_le (⟨1,2,by decide⟩ : QProb))) (qreal_le large))

private theorem factor_nonnegative : LE zero code.factor :=
  le_trans (qreal_le (QProb.zero_le (⟨1,2,by decide⟩ : QProb))) code.factor_ge_half

/-- All but the single largest label in each modal fibre have combined
mass at most three times the natural-unit cubic joint allowance. This
bound applies to every finite seed law with the stated competitiveness
and includes zero rejection. -/
theorem outsideMass_le_cubic {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model)) :
    LE (qreal (code.outsideMass model)) (mul (qreal (QProb.ofNat 3)) (code.budget model)) := by
  have joint := code.modalLoss_deficiency_le_cubic model fit competitive near oneFlip
  let L := code.naturalModalLoss model
  have none : LE zero (mul code.factor (code.rejectionDeficiency model)) :=
    mul_nonnegative code.factor_nonnegative (code.rejectionDeficiency_nonnegative model)
  have loss : LE L (code.budget model) := le_trans
    ((le_congr (add_zero _) (equiv_refl _)).mp (add_le_add (le_refl L) none)) joint
  let coeff := RationalLogSecant.limit
  have coefficientPos : LE zero coeff :=
    le_trans (qreal_le (QProb.zero_le QProb.one)) RationalLogSecant.one_le_limit
  have converted := mul_le_mul_nonnegative coefficientPos loss
  have canceled : Equiv (mul coeff L) (code.modalLoss model).interpret := by
    unfold L naturalModalLoss
    exact equiv_trans (mul_congr (equiv_refl _) (mul_comm _ _))
      (equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans
        (mul_congr coefficient_mul_lnTwo (equiv_refl _)) (one_mul _)))
  exact le_trans (code.outsideMass_le_modalLoss model) (le_trans
    ((le_congr canceled (equiv_refl _)).mp converted)
    (mul_le_mul_nonnegative_right (le_trans (code.naturalModalLoss_nonnegative model) loss)
      RationalLogSecant.limit_le_three))

private theorem rejectionMoment_le_peak (peak : QProb)
    (maximum : ∀ word ∈ code.grid.cells, QProb.LE (code.rejectionAt model word) peak) :
    LE (code.rejectionMoment model) (mul (qreal (code.rejection model)) (qreal peak)) := by
  let a := fun word => qreal (code.rejectionAt model word)
  have normalized : Equiv (listSum (code.grid.cells.map a)) (qreal (code.rejection model)) := by
    have same := EntropyTaylor.listSum_of_qprob (code.grid.cells.map (code.rejectionAt model))
    rw [List.map_map] at same
    exact equiv_trans same (qreal_equiv (code.rejectionAt_sum model))
  have bound := listSum_map_mono code.grid.cells (fun word => mul (a word) (a word))
    (fun word => mul (a word) (qreal peak)) (fun word listed =>
      mul_le_mul_nonnegative (qreal_le (QProb.zero_le _)) (qreal_le (maximum word listed)))
  have scaled := listSum_mul (code.grid.cells.map a) (qreal peak)
  rw [List.map_map] at scaled
  exact (le_congr (equiv_refl _) (equiv_trans (equiv_symm scaled) (mul_congr normalized (equiv_refl _)))).mp bound

/-- If `peak` is the maximum cell's rejected mass, the rest of the
rejection ledger is quadratic. The statement only uses that `peak`
bounds each cell, so it remains usable when multiple cells tie. -/
theorem rejection_outside_peak_le_square {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model))
    (positive : 0 < (code.rejection model).num) (peak : QProb)
    (maximum : ∀ word ∈ code.grid.cells, QProb.LE (code.rejectionAt model word) peak) :
    let d := qreal (code.rejection model)
    LE (sub d (qreal peak)) (mul (mul (qreal (QProb.ofNat 2)) code.concentrationConstant) (mul d d)) := by
  let reject := code.rejection model
  let x := qreal reject
  let u := qreal peak
  let two := qreal (QProb.ofNat 2)
  let rest := code.rejectionDeficiency model
  let room := code.budget model
  have moment := code.rejectionMoment_le_peak model peak maximum
  have lower : LE (mul x (sub x u)) rest :=
    (le_congr (equiv_symm (mul_sub _ _ _)) (equiv_refl _)).mp
      (add_le_add (le_refl _) ((neg_le_neg_iff _ _).mpr moment))
  have joint := code.modalLoss_deficiency_le_cubic model fit competitive near oneFlip
  have right : LE (mul code.factor rest) room := le_trans
    ((le_congr (zero_add _) (equiv_refl _)).mp (add_le_add (code.naturalModalLoss_nonnegative model) (le_refl _))) joint
  have half : LE (mul halfReal rest) room := le_trans
    (mul_le_mul_nonnegative_right (code.rejectionDeficiency_nonnegative model) code.factor_ge_half) right
  have twoPos : LE zero two := qreal_le (QProb.zero_le (QProb.ofNat 2))
  have cancelHalf : Equiv (mul two (mul halfReal rest)) rest := by
    refine equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans (mul_congr ?_ (equiv_refl _)) (one_mul _))
    exact equiv_trans (ofSignedRatio_mul _ _) ((ofSignedRatio_equiv_iff _ _).mpr (by decide +kernel))
  have all := le_trans lower ((le_congr cancelHalf (equiv_refl _)).mp (mul_le_mul_nonnegative twoPos half))
  have normal : Equiv (mul two room) (mul x (mul (mul two code.concentrationConstant) (mul x x))) := by
    let a : RationalPolynomial.Expression 3 := .coordinate 0
    let b : RationalPolynomial.Expression 3 := .coordinate 1
    let c : RationalPolynomial.Expression 3 := .coordinate 2
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul a (.mul b (.mul c (.mul c c))))
      (.mul c (.mul (.mul a b) (.mul c c))) (by decide +kernel)
      (fun i => if i.val = 0 then two else if i.val = 1 then code.concentrationConstant else x)
  let witness : PositiveRatio := ⟨reject.num,reject.den,positive,reject.den_pos⟩
  exact (mul_le_mul_positive_iff x witness (le_refl _) _ _).mp ((le_congr (equiv_refl _) normal).mp all)

/-- Integral allowance for later rational ledger bounds. The extra
`N²` bounds one-flip's cubic coefficient, leaving straightforward
rational constants for all threshold comparisons. -/
def concentrationCount : Nat := code.quadraticErrorConstant + code.grid.cells.length * code.grid.cells.length

private theorem qreal_mul (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem qreal_add (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_scale (k : Nat) (p : QProb) :
    Equiv (mul (qreal (QProb.ofNat k)) (qreal p)) (qreal (QProb.scale k p)) :=
  equiv_trans (qreal_mul (QProb.ofNat k) p) (qreal_equiv (by
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]))

private theorem concentrationCount_bound :
    LE code.concentrationConstant (qreal (QProb.ofNat code.concentrationCount)) := by
  let N := code.grid.cells.length
  let j := qreal (QProb.ofNat (N-1))
  let size := qreal (QProb.ofNat N)
  have nonneg : LE zero j := qreal_le (QProb.zero_le _)
  have grow : LE j size :=
    qreal_le (QProb.le_of_same_den rfl (Nat.sub_le N 1))
  have centered : LE (sub j one) size := le_trans
    ((le_congr (equiv_refl _) (add_zero _)).mp (add_le_add (le_refl j)
      ((neg_le_neg_iff zero one).mpr (qreal_le (QProb.zero_le QProb.one))))) grow
  have multiplied := mul_le_mul grow centered nonneg (qreal_le (QProb.zero_le (QProb.ofNat N)))
  have sixth : LE zero (qreal ⟨1,6,by decide⟩) := qreal_le (QProb.zero_le _)
  have unscaled := mul_le_mul_nonnegative_right sixth multiplied
  have loosen := mul_le_mul_nonnegative (square_nonnegative size)
    (qreal_le (by decide : QProb.LE ⟨1,6,by decide⟩ QProb.one))
  have expand : Equiv (mul (mul size size) one) (qreal (QProb.ofNat (N*N))) :=
    equiv_trans (mul_one _) (equiv_trans (qreal_mul (QProb.ofNat N) (QProb.ofNat N)) (qreal_equiv (by
      simp only [QProb.Equiv,QProb.mul,QProb.ofNat,Nat.mul_one])))
  have allow := (le_congr (equiv_refl _) expand).mp (le_trans unscaled loosen)
  have constant : Equiv (add (qreal (QProb.ofNat code.quadraticErrorConstant)) (qreal (QProb.ofNat (N*N))))
      (qreal (QProb.ofNat code.concentrationCount)) :=
    equiv_trans (qreal_add _ _) (qreal_equiv (by simp only [concentrationCount, QProb.Equiv, QProb.add,
      QProb.ofNat, Nat.mul_one, N]))
  exact (le_congr (equiv_refl _) constant).mp (add_le_add (le_refl _) allow)

/-- The total non-dominant mass has a purely rational cubic cap. -/
theorem outsideMass_le_cubic_rational {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model)) :
    let d := code.rejection model
    QProb.LE (code.outsideMass model) (QProb.scale (3 * code.concentrationCount) (QProb.mul d (QProb.mul d d))) := by
  let d := code.rejection model
  let C := code.concentrationCount
  let dd := QProb.mul d (QProb.mul d d)
  let c := qreal (QProb.ofNat C)
  let three := qreal (QProb.ofNat 3)
  have cubePos : LE zero (cq (qreal d)) := mul_nonnegative (qreal_le (QProb.zero_le d)) (square_nonnegative _)
  have expanded := mul_le_mul_nonnegative (qreal_le (QProb.zero_le (QProb.ofNat 3)))
    (mul_le_mul_nonnegative_right cubePos code.concentrationCount_bound)
  have order := le_trans (code.outsideMass_le_cubic model fit competitive near oneFlip) expanded
  have ddd : Equiv (cq (qreal d)) (qreal dd) :=
    equiv_trans (mul_congr (equiv_refl _) (qreal_mul d d)) (qreal_mul d (QProb.mul d d))
  have constant : Equiv (mul three c) (qreal (QProb.ofNat (3*C))) :=
    equiv_trans (qreal_mul _ _) (qreal_equiv (by
      simp only [QProb.Equiv, QProb.ofNat, QProb.mul, Nat.mul_one]))
  have merge : Equiv (mul three (mul c (cq (qreal d))))
      (qreal (QProb.scale (3*C) dd)) :=
    equiv_trans (equiv_symm (mul_assoc _ _ _)) (equiv_trans (mul_congr constant ddd) (qreal_scale _ _))
  apply (SignedRatio.toSignedRatio_le_iff _ _).mp
  exact (ofSignedRatio_le_iff _ _).mp ((le_congr (equiv_refl _) merge).mp order)

private theorem paired_rejection_le (x y : Word n) (different : x ≠ y) :
    QProb.LE (QProb.add (code.rejectionAt model x) (code.rejectionAt model y)) (code.rejection model) := by
  let R := model.tagged
  let reject : Event (Z × Word n) := fun pair => !code.accept pair.2
  let project : Z × Word n → Word n := fun pair => code.modal model pair.1
  let row := fun w => fibreEvent project reject w
  have disjoint : disjoint (row x) (row y) := by
    intro pair fromX fromY
    have xEq := of_decide_eq_true (Bool.and_eq_true_iff.mp fromX).1
    have yEq := of_decide_eq_true (Bool.and_eq_true_iff.mp fromY).1
    exact different (xEq.symm.trans yEq)
  have sum := R.probVal_union_disjoint (row x) (row y) disjoint
  have contained := R.probVal_mono (union (row x) (row y)) reject (fun pair found => by
    rcases Bool.or_eq_true_iff.mp found with left | right
    · exact (Bool.and_eq_true_iff.mp left).2
    · exact (Bool.and_eq_true_iff.mp right).2)
  exact QProb.le_congr sum (model.tagged_output (complement code.accept)) contained

/-- Once a rejected-mass peak has been chosen, every other rejection
fibre is bounded by an explicit quadratic allowance. The peak itself
is within it of the full rejection budget. -/
theorem rejection_peak_rational_bounds {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model))
    (positive : 0 < (code.rejection model).num) (peak : Word n)
    (maximum : ∀ word ∈ code.grid.cells, QProb.LE (code.rejectionAt model word) (code.rejectionAt model peak)) :
    let d := code.rejection model
    let B := QProb.scale (2*code.concentrationCount) (QProb.mul d d)
    QProb.LE d (QProb.add (code.rejectionAt model peak) B) ∧
      ∀ word, word ≠ peak → QProb.LE (code.rejectionAt model word) B := by
  let d := code.rejection model
  let p := code.rejectionAt model peak
  let two := qreal (QProb.ofNat 2)
  let c := qreal (QProb.ofNat code.concentrationCount)
  let B := QProb.scale (2*code.concentrationCount) (QProb.mul d d)
  have gap := code.rejection_outside_peak_le_square model fit competitive near oneFlip positive p maximum
  have compact : Equiv (mul (mul two c) (mul (qreal d) (qreal d))) (qreal B) := by
    have constant : Equiv (mul two c) (qreal (QProb.ofNat (2*code.concentrationCount))) :=
      equiv_trans (qreal_mul _ _) (qreal_equiv (by
        simp only [QProb.Equiv, QProb.ofNat, QProb.mul, Nat.mul_one]))
    exact equiv_trans (mul_congr constant (qreal_mul d d)) (qreal_scale _ _)
  have estimate : LE (sub (qreal d) (qreal p)) (qreal B) :=
    le_trans gap ((le_congr (equiv_refl _) compact).mp (mul_le_mul_nonnegative_right (square_nonnegative _)
      (mul_le_mul_nonnegative (qreal_le (QProb.zero_le (QProb.ofNat 2))) code.concentrationCount_bound)))
  have lowerBound : QProb.LE d (QProb.add p B) := by
    have moved : LE (qreal d) (add (qreal B) (qreal p)) := by
      have proof := add_le_add estimate (le_refl (qreal p))
      exact (le_congr (equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _)
        (equiv_trans (add_comm _ _) (add_neg _))) (add_zero _))) (equiv_refl _)).mp proof
    apply (SignedRatio.toSignedRatio_le_iff _ _).mp
    exact (ofSignedRatio_le_iff _ _).mp ((le_congr (equiv_refl _) (equiv_trans (add_comm _ _) (qreal_add _ _))).mp moved)
  refine ⟨lowerBound, fun word unlike => ?_⟩
  have paired := code.paired_rejection_le model word peak unlike
  have rearranged := (add_le_iff_le_sub _ _ _).mp ((le_congr (equiv_symm (qreal_add _ _)) (equiv_refl _)).mp (qreal_le paired))
  exact (SignedRatio.toSignedRatio_le_iff _ _).mp ((ofSignedRatio_le_iff _ _).mp (le_trans rearranged estimate))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
