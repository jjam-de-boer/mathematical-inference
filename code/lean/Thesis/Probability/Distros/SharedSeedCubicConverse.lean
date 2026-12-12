import Thesis.Probability.Distros.SharedSeedCubicMoment
import Thesis.Probability.Distros.SharedSeedSharpTransfer

/-!
# Cubic converse near certain acceptance

The quadratic deficit of the modal law is exactly a centered rejection
moment plus a signed transport correction. Off the main rejecting
cell the mass is quadratic, so its contribution to the bilinear
correction is fourth order. At the main cell only outgoing transfers
can increase the deficit, with their leading term given by the
largest coordinate-flip clique. The signed third moment can therefore
be evaluated on the rejection spike to fourth-order accuracy.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProduct FiniteProbRecord

local instance cubicConverseDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 1300000

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio
private def qnat (n : Nat) : ConstructiveReal := qreal (QProb.ofNat n)
private def half : ConstructiveReal := ofSignedRatio ⟨1,2,by decide⟩
private def sixth : ConstructiveReal := ofSignedRatio ⟨1,6,by decide⟩
private def square (d : ConstructiveReal) := mul d d
private def cube (d : ConstructiveReal) := mul d (square d)
private def fourth (d : ConstructiveReal) := square (square d)
private def d2 (p : QProb) := QProb.mul p p
private def d3 (p : QProb) := QProb.mul p (d2 p)

private theorem qreal_le {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_equiv {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (p q : QProb) : Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (p q : QProb) : Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem qreal_scale (N : Nat) (p : QProb) :
    Equiv (mul (qnat N) (qreal p)) (qreal (QProb.scale N p)) := by
  refine equiv_trans (qreal_mul _ _) (qreal_equiv ?_)
  simp only [QProb.Equiv, QProb.ofNat, QProb.mul, QProb.scale, Nat.one_mul, Nat.mul_one]

private theorem qnat_add (k t : Nat) : Equiv (add (qnat k) (qnat t)) (qnat (k+t)) :=
  equiv_trans (qreal_add _ _) (qreal_equiv (by simp [QProb.Equiv,QProb.ofNat,QProb.add]))

private theorem qnat_mul (k t : Nat) : Equiv (mul (qnat k) (qnat t)) (qnat (k*t)) :=
  equiv_trans (qreal_mul _ _) (qreal_equiv (by simp [QProb.Equiv,QProb.ofNat,QProb.mul]))

private theorem qnat_nonneg (k : Nat) : LE zero (qnat k) := qreal_le (QProb.zero_le _)

private theorem qreal_sq (p : QProb) : Equiv (square (qreal p)) (qreal (d2 p)) := qreal_mul _ _
private theorem qreal_cube (p : QProb) : Equiv (cube (qreal p)) (qreal (d3 p)) :=
  equiv_trans (mul_congr (equiv_refl _) (qreal_sq _)) (qreal_mul _ _)

private theorem scale_square (k : Nat) (d : QProb) :
    Equiv (qreal (QProb.scale k (d2 d))) (mul (qnat k) (square (qreal d))) :=
  equiv_trans (equiv_symm (qreal_scale _ _)) (mul_congr (equiv_refl _) (equiv_symm (qreal_sq _)))

private theorem scale_cube (k : Nat) (d : QProb) :
    Equiv (qreal (QProb.scale k (d3 d))) (mul (qnat k) (cube (qreal d))) :=
  equiv_trans (equiv_symm (qreal_scale _ _)) (mul_congr (equiv_refl _) (equiv_symm (qreal_cube _)))

variable {n : Nat} (code : Code n)

private def width : Nat := code.grid.cells.length*(n+2)
private def peakError : Nat := 2*code.concentrationCount
private def transferError : Nat :=
  let N := code.grid.cells.length
  let T := code.quadraticTransferConstant
  N*(code.sharpTransferConstant+code.peakError*T)+N*N*T*T
/-- Coefficient for replacing the signed third moment by the one-spike moment. -/
def cubicMomentConstant : Nat :=
  let N := code.grid.cells.length
  let K := code.width
  N*(code.peakError+code.quadraticTransferConstant)*(K*K+N*(K+N))
private def taylorError : Nat := 32*code.width*code.width*code.width*code.width

/-- An explicit rational (integer) upper remainder constant. It
sums the transfer, signed third-moment and scalar Taylor allowances
and depends only on the accepted code and its coordinate count. -/
def cubicConverseConstant : Nat := code.transferError+code.cubicMomentConstant+code.taylorError

/-- The nonnegative quartic remainder allowance in natural units. -/
def cubicRemainder (constant : Nat) (d : QProb) : ConstructiveReal := mul (qnat constant) (fourth (qreal d))

private theorem remainder_nonneg (C : Nat) (d : QProb) : LE zero (cubicRemainder C d) :=
  mul_nonnegative (qnat_nonneg C) (square_nonnegative _)

theorem cubicRemainder_mono (C : Nat) {d e : QProb} (order : QProb.LE d e) :
    LE (cubicRemainder C d) (cubicRemainder C e) :=
  mul_le_mul_nonnegative (qnat_nonneg C) (square_le_square (square_nonnegative _)
    (square_le_square (qreal_le (QProb.zero_le _)) (qreal_le order)))

theorem cubicRemainder_grow {C D : Nat} (order : C ≤ D) (d : QProb) :
    LE (cubicRemainder C d) (cubicRemainder D d) :=
  mul_le_mul_nonnegative_right (square_nonnegative _)
    (qreal_le (QProb.le_of_same_den (p := QProb.ofNat C) (q := QProb.ofNat D) rfl order))

theorem cubicRemainder_add (C D : Nat) (d : QProb) :
    Equiv (add (cubicRemainder C d) (cubicRemainder D d)) (cubicRemainder (C+D) d) :=
  equiv_trans (equiv_symm (add_mul _ _ _)) (mul_congr (qnat_add _ _) (equiv_refl _))

private theorem select_maximum {A : Type u} (rows : List A) (nonempty : 0 < rows.length) (weight : A → QProb) :
    ∃ peak ∈ rows, ∀ row ∈ rows, QProb.LE (weight row) (weight peak) := by
  induction rows with
  | nil => exact False.elim (Nat.not_lt_zero _ nonempty)
  | cons head tail ih =>
    cases tail with
    | nil =>
      refine ⟨head,by simp,fun row h => ?_⟩
      rw [List.mem_singleton.mp h]
      exact QProb.le_refl _
    | cons next rest =>
      obtain ⟨p,hp,high⟩ := ih (by simp)
      by_cases order : QProb.LE (weight head) (weight p)
      · refine ⟨p,List.mem_cons_of_mem _ hp,fun row h => ?_⟩
        rcases List.mem_cons.mp h with rfl | later
        · exact order
        · exact high _ later
      · have rev : QProb.LE (weight p) (weight head) := by
          change (weight p).num*(weight head).den ≤ (weight head).num*(weight p).den
          exact Nat.le_of_lt (Nat.lt_of_not_ge order)
        refine ⟨head,List.mem_cons_self ..,fun row h => ?_⟩
        rcases List.mem_cons.mp h with rfl | later
        · exact QProb.le_refl _
        · exact QProb.le_trans (high _ later) rev

variable {Z : Type u} [DecidableEq Z] (model : Protocol Z n)

private theorem rejection_quadratic_le :
    LE (code.rejectionLeading model) (code.quadraticLeading (code.rejection model)) := by
  let d := code.rejection model
  have second := EntropyTaylor.rejection_second_moment_bound code.grid.cells (code.rejectionAt model)
    d (code.rejectionAt_sum model)
  have high := mul_le_mul_nonnegative (mul_nonnegative (qnat_nonneg code.grid.cells.length)
    (qreal_le (QProb.zero_le (⟨1,2,by decide⟩ : QProb)))) second
  exact (le_congr (equiv_refl _) (code.quadraticLeading_value d)).mp (add_le_add high (le_refl _))

private theorem saving_le_of_cost_le {W : Type v} [DecidableEq W] (comparison : Protocol W n)
    (ordered : ExactLog.LE comparison.cost model.cost) :
    LE (code.naturalSaving model) (code.naturalSaving comparison) :=
  mul_le_mul_nonnegative_right (le_trans (qreal_le (QProb.zero_le _)) lnTwo_lower)
    (ExactLog.interpret_mono (ExactLog.add_le_add (ExactLog.le_refl _) ((ExactLog.neg_le_neg_iff _ _).mpr ordered)))

private theorem saving_le_modal : LE (code.naturalSaving model) (code.modalSaving model) :=
  (le_congr (add_zero _) (code.naturalSaving_add_loss model)).mp
    (add_le_add (le_refl _) (code.naturalModalLoss_nonnegative model))

private abbrev Expr := RationalPolynomial.Expression
private def expr (n : Nat) (num : Int) (den : Nat := 1) (pos : 0 < den := by decide) : Expr n :=
  .constant ⟨num,den,pos⟩
private def sq {n : Nat} (x : Expr n) : Expr n := .mul x x
private def cb {n : Nat} (x : Expr n) : Expr n := .mul x (sq x)
private def fr {n : Nat} (x : Expr n) : Expr n := sq (sq x)

private theorem taylor_radius_allowance (d : QProb) (e : QProb)
    (bound : QProb.LE e (QProb.scale (n+2) d)) :
    let r := EntropyTaylor.scaledCell code.grid.cells.length e
    LE (mul r (mul r (mul (qnat 32) (square r)))) (cubicRemainder code.taylorError d) := by
  let r := EntropyTaylor.scaledCell code.grid.cells.length e
  let K := code.width
  let b := mul (qnat K) (qreal d)
  have included : LE r b := by
    have factor : QProb.LE ⟨code.grid.cells.length,2,by decide⟩ (QProb.ofNat code.grid.cells.length) := by
      change code.grid.cells.length*1 ≤ code.grid.cells.length*2
      exact Nat.mul_le_mul_left _ (by decide)
    have bigger := QProb.mul_le_mul factor bound
    have reshaped : QProb.Equiv (QProb.mul (QProb.ofNat code.grid.cells.length) (QProb.scale (n+2) d)) (QProb.scale K d) := by
      simp only [K,width,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul,Nat.mul_assoc]
    exact (le_congr (equiv_refl _) (equiv_symm (qreal_scale _ _))).mp
      (qreal_le (QProb.le_congr (QProb.equiv_refl _) reshaped bigger))
  have rnonnegative : LE zero r := qreal_le (QProb.zero_le _)
  have bounds := mul_le_mul_nonnegative (qnat_nonneg 32)
    (square_le_square (square_nonnegative r) (square_le_square rnonnegative included))
  have reorder (x : ConstructiveReal) : Equiv (mul x (mul x (mul (qnat 32) (square x))))
      (mul (qnat 32) (fourth x)) := by
    let v : Expr 1 := .coordinate 0
    exact RationalPolynomial.Expression.equalityCheck_sound_real (.mul v (.mul v (.mul (expr 1 32) (sq v))))
      (.mul (expr 1 32) (fr v)) (by decide +kernel) (fun _ => x)
  have rhs : Equiv (mul (qnat 32) (fourth b)) (cubicRemainder code.taylorError d) := by
    let k : Expr 2 := .coordinate 0
    let x : Expr 2 := .coordinate 1
    have raw := RationalPolynomial.Expression.equalityCheck_sound_real (.mul (expr 2 32) (fr (.mul k x)))
      (.mul (.mul (.mul (.mul (.mul (expr 2 32) k) k) k) k) (fr x)) (by decide +kernel)
      (fun i => if i.val = 0 then qnat K else qreal d)
    exact equiv_trans raw (mul_congr (equiv_trans (mul_congr (equiv_trans
      (mul_congr (equiv_trans (mul_congr (qnat_mul _ _) (equiv_refl _)) (qnat_mul _ _)) (equiv_refl _))
      (qnat_mul _ _)) (equiv_refl _)) (qnat_mul _ _)) (equiv_refl _))
  exact (le_congr (equiv_symm (reorder r)) rhs).mp bounds

private theorem modal_quadratic_upper {threshold : QProb} (fit : code.Feasible model threshold)
    (many : 2 ≤ code.grid.cells.length) (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model))
    (peak : Word n) (listed : peak ∈ code.grid.cells)
    (others : ∀ cell ∈ code.grid.cells, cell ≠ peak →
      QProb.LE (code.rejectionAt model cell) (QProb.scale code.peakError (d2 (code.rejection model)))) :
    let delta := code.rejection model
    LE (EntropyTaylor.uniformQuadratic code.grid code.positive (model.seed.map (code.modal model)))
      (add (code.quadraticLeading delta)
        (add (mul (qreal (code.cliqueThird many)) (cube (qreal delta)))
          (cubicRemainder code.transferError delta))) := by
  let d := code.rejection model
  let D := qreal d
  let N := code.grid.cells.length
  let B := code.peakError
  let T := code.quadraticTransferConstant
  let S := code.sharpTransferConstant
  let L := code.maxCliqueFactor many
  let outside := QProb.scale B (d2 d)
  let t := qreal (code.transfer model)
  let o := qreal (code.transferFrom model peak)
  let transferCap := mul (qnat T) (square D)
  let outMain := mul (qreal (QProb.scale N L)) (square D)
  let outError := mul (qnat S) (cube D)
  have tBound : LE t transferCap :=
    (le_congr (equiv_refl _) (scale_square T d)).mp (qreal_le (code.transfer_le_scaled_square model fit competitive near))
  have oBound : LE o (add outMain outError) := by
    have bound := qreal_le (code.transferFrom_le_clique model fit many competitive near oneFlip peak listed)
    refine (le_congr (equiv_refl _) (equiv_trans (equiv_symm (qreal_add _ _))
      (add_congr ?_ (scale_cube S d)))).mp bound
    refine equiv_trans (equiv_symm (qreal_mul _ _)) (equiv_trans (mul_congr (equiv_refl _) (scale_square N d)) ?_)
    exact equiv_trans (equiv_symm (mul_assoc _ _ _))
      (mul_congr (equiv_trans (mul_comm _ _) (qreal_scale N L)) (equiv_refl _))
  have cross := code.rejection_cross_le_peak model peak listed outside others
  have crossBound := le_trans cross (add_le_add (mul_le_mul_nonnegative (qreal_le (QProb.zero_le d)) oBound)
    (mul_le_mul ((le_congr (equiv_refl _) (scale_square B d)).mp (le_refl _)) tBound (qreal_le (QProb.zero_le outside))
      (mul_nonnegative (qnat_nonneg T) (square_nonnegative D))))
  have squ := le_trans (code.netTransfer_square_sum_le model) (mul_le_mul_nonnegative (qnat_nonneg N)
    (square_le_square (qreal_le (QProb.zero_le _)) tBound))
  have halfUnit : LE half one := qreal_le (by decide : QProb.LE ⟨1,2,by decide⟩ QProb.one)
  have halfNonneg : LE zero half := qreal_le (QProb.zero_le (⟨1,2,by decide⟩ : QProb))
  have variance := le_trans (mul_le_mul_nonnegative (mul_nonnegative (qnat_nonneg N) halfNonneg) squ)
    (mul_le_mul_nonnegative_right (mul_nonnegative (qnat_nonneg N) (square_nonnegative transferCap))
      ((le_congr (equiv_refl _) (mul_one _)).mp (mul_le_mul_nonnegative (qnat_nonneg N) halfUnit)))
  have left := add_le_add (mul_le_mul_nonnegative (qnat_nonneg N) crossBound) variance
  have collect : Equiv
      (add (mul (qnat N) (add (mul D (add outMain outError)) (mul (mul (qnat B) (square D)) transferCap)))
        (mul (qnat N) (mul (qnat N) (square transferCap))))
      (add (mul (qreal (code.cliqueThird many)) (cube D)) (cubicRemainder code.transferError d)) := by
    let n : Expr 6 := .coordinate 0
    let b : Expr 6 := .coordinate 1
    let t : Expr 6 := .coordinate 2
    let s : Expr 6 := .coordinate 3
    let l : Expr 6 := .coordinate 4
    let d : Expr 6 := .coordinate 5
    let cap := RationalPolynomial.Expression.mul t (sq d)
    let main := RationalPolynomial.Expression.mul l (sq d)
    let err := RationalPolynomial.Expression.mul s (cb d)
    let variance := RationalPolynomial.Expression.mul n (.mul n (sq cap))
    let cross := RationalPolynomial.Expression.mul n (.add (.mul d (.add main err)) (.mul (.mul b (sq d)) cap))
    let total := RationalPolynomial.Expression.add (.mul n (.add s (.mul b t))) (.mul (.mul (.mul n n) t) t)
    have raw := RationalPolynomial.Expression.equalityCheck_sound_real (.add cross variance)
      (.add (.mul (.mul n l) (cb d)) (.mul total (fr d))) (by decide +kernel)
      (fun i => if i.val = 0 then qnat N else if i.val = 1 then qnat B else if i.val = 2 then qnat T
        else if i.val = 3 then qnat S else if i.val = 4 then qreal (QProb.scale N L) else D)
    have leading : Equiv (mul (qnat N) (qreal (QProb.scale N L))) (qreal (code.cliqueThird many)) :=
      equiv_trans (qreal_scale _ _) (qreal_equiv (by
        simp only [N,L,cliqueThird,QProb.Equiv,QProb.scale,Nat.mul_assoc]))
    have c1 : Equiv (mul (qnat N) (add (qnat S) (mul (qnat B) (qnat T)))) (qnat (N*(S+B*T))) :=
      equiv_trans (mul_congr (equiv_refl _) (equiv_trans (add_congr (equiv_refl _) (qnat_mul _ _)) (qnat_add _ _))) (qnat_mul _ _)
    have c2 : Equiv (mul (mul (mul (qnat N) (qnat N)) (qnat T)) (qnat T)) (qnat (N*N*T*T)) :=
      equiv_trans (mul_congr (equiv_trans (mul_congr (qnat_mul _ _) (equiv_refl _)) (qnat_mul _ _)) (equiv_refl _))
        (qnat_mul _ _)
    exact equiv_trans raw (add_congr (mul_congr leading (equiv_refl _))
      (mul_congr (equiv_trans (add_congr c1 c2) (qnat_add _ _)) (equiv_refl _)))
  exact (le_congr (equiv_symm (code.modalQuadratic_transfer_identity model fit))
    (add_congr (equiv_refl _) collect)).mp (add_le_add (code.rejection_quadratic_le model) left)

/-- At quadratic distance from a single rejecting fibre, the exact
modal cubic is within the stated quartic allowance on both sides. -/
theorem modal_cubic_enclosure {threshold : QProb} (fit : code.Feasible model threshold)
    (peak : Word n) (listed : peak ∈ code.grid.cells)
    (peakGap : QProb.LE (code.rejection model)
      (QProb.add (code.rejectionAt model peak) (QProb.scale code.peakError (d2 (code.rejection model)))))
    (others : ∀ cell ∈ code.grid.cells, cell ≠ peak →
      QProb.LE (code.rejectionAt model cell) (QProb.scale code.peakError (d2 (code.rejection model))))
    (totalTransfer : QProb.LE (code.transfer model) (QProb.scale code.quadraticTransferConstant (d2 (code.rejection model)))) :
    let delta := code.rejection model
    let nominal := mul code.oneFlipThird (cube (qreal delta))
    let actual := EntropyTaylor.uniformCubic code.grid code.positive (model.seed.map (code.modal model))
    LE nominal (add actual (cubicRemainder code.cubicMomentConstant delta)) ∧
      LE actual (add nominal (cubicRemainder code.cubicMomentConstant delta)) := by
  let d := code.rejection model
  let D := qreal d
  let N := code.grid.cells.length
  let K := code.width
  let B := code.peakError
  let T := code.quadraticTransferConstant
  let outside := QProb.scale B (d2 d)
  let t := code.transfer model
  let a := QProb.scale K d
  let b := QProb.scale N d
  let term := QProb.add (d2 a) (QProb.mul b (QProb.add a b))
  let e := QProb.scale N (QProb.add outside t)
  have tBound : LE (qreal t) (mul (qnat T) (square D)) :=
    (le_congr (equiv_refl _) (scale_square T d)).mp (qreal_le totalTransfer)
  have eBound : LE (qreal e) (mul (qnat N) (add (mul (qnat B) (square D)) (mul (qnat T) (square D)))) := by
    refine (le_congr (equiv_trans (mul_congr (equiv_refl _) (qreal_add _ _)) (qreal_scale _ _))
      (equiv_refl _)).mp (mul_le_mul_nonnegative (qnat_nonneg N) (add_le_add ?_ tBound))
    exact (le_congr (equiv_refl _) (scale_square B d)).mp (le_refl _)
  have termEq : Equiv (qreal term)
      (add (square (mul (qnat K) D)) (mul (mul (qnat N) D) (add (mul (qnat K) D) (mul (qnat N) D)))) := by
    have ka := equiv_symm (qreal_scale K d)
    have nb := equiv_symm (qreal_scale N d)
    exact equiv_trans (equiv_symm (qreal_add _ _)) (add_congr
      (equiv_trans (equiv_symm (qreal_sq _)) (mul_congr ka ka))
      (equiv_trans (equiv_symm (qreal_mul _ _))
        (mul_congr nb (equiv_trans (equiv_symm (qreal_add _ _)) (add_congr ka nb)))))
  have sixUnit : LE sixth one := qreal_le (by decide : QProb.LE ⟨1,6,by decide⟩ QProb.one)
  have prelim := le_trans ((le_congr (equiv_refl _) (mul_one _)).mp
    (mul_le_mul_nonnegative (qreal_le (QProb.zero_le (QProb.mul e term))) sixUnit))
    ((le_congr (qreal_mul _ _) (equiv_refl _)).mp
      (mul_le_mul eBound ((le_congr (equiv_refl _) termEq).mp (le_refl _))
        (qreal_le (QProb.zero_le _))
        ((le_congr (equiv_refl _) termEq).mp (qreal_le (QProb.zero_le term)))))
  have formula : Equiv (mul (mul (qnat N) (add (mul (qnat B) (square D)) (mul (qnat T) (square D))))
      (add (square (mul (qnat K) D)) (mul (mul (qnat N) D) (add (mul (qnat K) D) (mul (qnat N) D)))))
      (cubicRemainder code.cubicMomentConstant d) := by
    let n : Expr 5 := .coordinate 0
    let k : Expr 5 := .coordinate 1
    let b : Expr 5 := .coordinate 2
    let t : Expr 5 := .coordinate 3
    let d : Expr 5 := .coordinate 4
    let e := RationalPolynomial.Expression.mul n (.add (.mul b (sq d)) (.mul t (sq d)))
    let a := RationalPolynomial.Expression.mul k d
    let c := RationalPolynomial.Expression.mul n d
    let term := RationalPolynomial.Expression.add (sq a) (.mul c (.add a c))
    let constant := RationalPolynomial.Expression.mul (.mul n (.add b t)) (.add (sq k) (.mul n (.add k n)))
    have raw := RationalPolynomial.Expression.equalityCheck_sound_real (.mul e term) (.mul constant (fr d))
      (by decide +kernel) (fun i => if i.val = 0 then qnat N else if i.val = 1 then qnat K else if i.val = 2 then qnat B
        else if i.val = 3 then qnat T else D)
    have first : Equiv (mul (qnat N) (add (qnat B) (qnat T))) (qnat (N*(B+T))) :=
      equiv_trans (mul_congr (equiv_refl _) (qnat_add _ _)) (qnat_mul _ _)
    have second : Equiv (add (mul (qnat K) (qnat K)) (mul (qnat N) (add (qnat K) (qnat N)))) (qnat (K*K+N*(K+N))) :=
      equiv_trans (add_congr (qnat_mul _ _) (equiv_trans (mul_congr (equiv_refl _) (qnat_add _ _)) (qnat_mul _ _))) (qnat_add _ _)
    exact equiv_trans raw (mul_congr (equiv_trans (mul_congr first second) (qnat_mul _ _)) (equiv_refl _))
  have both := code.modal_cubic_close model fit peak listed outside peakGap others
  have allowance := (le_congr (equiv_refl _) formula).mp prelim
  exact ⟨le_trans both.2 (add_le_add (le_refl _) allowance), le_trans both.1 (add_le_add (le_refl _) allowance)⟩

/-- Reverse an additive error bound when subtracting the approximated term. -/
theorem negate_le_add_of_le_add (a b e : ConstructiveReal) (bound : LE b (add a e)) : LE (neg a) (add (neg b) e) := by
  have low := (neg_le_neg_iff b (add a e)).mpr bound
  have shift := add_le_add low (le_refl e)
  have negation : Equiv (add (neg (add a e)) e) (neg a) :=
    equiv_trans (add_congr (neg_add _ _) (equiv_refl _)) (equiv_trans (add_assoc _ _ _)
      (equiv_trans (add_congr (equiv_refl _) (equiv_trans (add_comm _ _) (add_neg _))) (add_zero _)))
  exact (le_congr negation (equiv_refl _)).mp shift

private theorem code_positive_part (many : 2 ≤ code.grid.cells.length) (d : QProb) :
    LE (code.oneFlipTaylor d) (code.cliqueSavingPolynomial many d) := by
  have nonneg := mul_nonnegative (qreal_le (QProb.zero_le (code.cliqueThird many)))
    (mul_nonnegative (qreal_le (QProb.zero_le d)) (square_nonnegative (qreal d)))
  exact (le_congr (add_zero _) (equiv_symm (code.cliqueSavingPolynomial_split many d))).mp
    (add_le_add (le_refl _) nonneg)

private theorem peak_at_zero (d e : QProb) (empty : d.num = 0) : QProb.LE d e := by
  change d.num*e.den ≤ e.num*d.den
  rw [empty, Nat.zero_mul]
  exact Nat.zero_le _

private theorem collect_expansion (a b c u v w : ConstructiveReal) :
    Equiv (add (add (add a (add b u)) (add (neg c) v)) w)
      (add (add (sub a c) b) (add (add u v) w)) := by
  let a' : Expr 6 := .coordinate 0
  let b' : Expr 6 := .coordinate 1
  let c' : Expr 6 := .coordinate 2
  let u' : Expr 6 := .coordinate 3
  let v' : Expr 6 := .coordinate 4
  let w' : Expr 6 := .coordinate 5
  refine equiv_trans (add_congr (add_congr (equiv_refl _) (add_congr (equiv_symm (zero_add _))
    (equiv_refl _))) (equiv_refl _)) ?_
  exact RationalPolynomial.Expression.equalityCheck_sound_real
    (.add (.add (.add a' (.add b' u')) (.add (.sub (expr 6 0) c') v')) w')
    (.add (.add (.sub a' c') b') (.add (.add u' v') w')) (by decide +kernel)
    (fun i => if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else if i.val = 3 then u
      else if i.val = 4 then v else w)

private theorem cubic_upper_competitive {threshold : QProb} (fit : code.Feasible model threshold)
    (many : 2 ≤ code.grid.cells.length)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (competitive : ExactLog.LE model.cost code.logSize)
    (oneFlipLowNow : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model)) :
    let d := code.rejection model
    LE (code.naturalSaving model) (add (code.cliqueSavingPolynomial many d)
      (cubicRemainder code.cubicConverseConstant d)) := by
  let d := code.rejection model
  obtain ⟨peak,listed,maximum⟩ := select_maximum code.grid.cells code.positive (code.rejectionAt model)
  let outside := QProb.scale code.peakError (d2 d)
  have peakBounds : QProb.LE d (QProb.add (code.rejectionAt model peak) outside) ∧
      ∀ cell ∈ code.grid.cells, cell ≠ peak → QProb.LE (code.rejectionAt model cell) outside := by
    by_cases pos : 0 < d.num
    · obtain ⟨main,others⟩ := code.rejection_peak_rational_bounds model fit competitive near oneFlipLowNow pos peak maximum
      exact ⟨main, fun cell _ unlike => others cell unlike⟩
    · have empty := Nat.eq_zero_of_not_pos pos
      refine ⟨peak_at_zero d _ empty, fun cell member _ => ?_⟩
      have below := QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
        (QProb.le_listSum_of_mem _ (List.mem_map_of_mem member))
      exact QProb.le_trans below (peak_at_zero d outside empty)
  let law := model.seed.map (code.modal model)
  let err := QProb.scale (n+2) d
  have taylor := (EntropyTaylor.uniformTaylor_bounds_of_mass_error code.grid code.positive law
    (code.modalSupport model) err (code.modal_taylor_radius_small model near) (code.modal_pmf_error model fit)).2
  have quad := code.modal_quadratic_upper model fit many competitive near oneFlipLowNow peak listed peakBounds.2
  have third := (code.modal_cubic_enclosure model fit peak listed peakBounds.1 peakBounds.2
    (code.transfer_le_scaled_square model fit competitive near)).1
  have estimate := add_le_add (add_le_add quad (negate_le_add_of_le_add _ _ _ third))
    (code.taylor_radius_allowance d err (QProb.le_refl err))
  have rearrangement := collect_expansion (code.quadraticLeading d)
    (mul (qreal (code.cliqueThird many)) (cube (qreal d)))
    (mul code.oneFlipThird (cube (qreal d))) (cubicRemainder code.transferError d)
    (cubicRemainder code.cubicMomentConstant d) (cubicRemainder code.taylorError d)
  have merge := equiv_trans rearrangement (add_congr (equiv_symm (code.cliqueSavingPolynomial_split many d))
    (equiv_trans (add_congr (cubicRemainder_add code.transferError code.cubicMomentConstant d) (equiv_refl _))
      (cubicRemainder_add (code.transferError+code.cubicMomentConstant) code.taylorError d)))
  exact le_trans (code.saving_le_modal model) (le_trans taylor
    ((le_congr (equiv_symm (add_congr (EntropyTaylor.uniformTaylor_eq_quadratic_sub_cubic code.grid code.positive law)
      (equiv_refl _))) merge).mp estimate))

/-- Universal cubic-order upper bound on the natural entropy saving
at actual rejection. The competition check compares exact logarithmic
costs of two rational protocols. This supplies a constructive case
split even when comparison with the real Taylor polynomial is not
decidable. -/
theorem naturalSaving_le_cubic {threshold : QProb} (fit : code.Feasible model threshold)
    (many : 2 ≤ code.grid.cells.length)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius) :
    let d := code.rejection model
    LE (code.naturalSaving model) (add (code.cliqueSavingPolynomial many d)
      (cubicRemainder code.cubicConverseConstant d)) := by
  let d := code.rejection model
  obtain ⟨oneFlip,_,_,oneFlipLow,oneFlipHigh⟩ := code.exists_oneFlip_enclosure d many near
  rcases ExactLog.le_total oneFlip.cost model.cost with less | better
  · have err := code.taylor_radius_allowance d d (QProb.le_of_same_den (p := d)
      (q := QProb.scale (n+2) d) rfl (by
        change d.num ≤ (n+2)*d.num
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right d.num (show 1 ≤ n+2 from by omega)))
    have grow : code.taylorError ≤ code.cubicConverseConstant := Nat.le_add_left _ _
    exact le_trans (code.saving_le_of_cost_le model oneFlip less) (le_trans oneFlipHigh
      (add_le_add (code.code_positive_part many d) (le_trans err (cubicRemainder_grow grow d))))
  · have oneFlipLowNow := le_trans oneFlipLow (code.saving_le_of_cost_le oneFlip model better)
    by_cases competitive : ExactLog.LE model.cost code.logSize
    · exact code.cubic_upper_competitive model fit many near competitive oneFlipLowNow
    · have bigger : ExactLog.LE code.logSize model.cost := by
        rcases ExactLog.le_total model.cost code.logSize with yes | no
        · exact False.elim (competitive yes)
        · exact no
      have ordered := code.saving_le_of_cost_le model code.certainWitness
        (ExactLog.le_trans ((ExactLog.le_congr (ExactLog.equiv_refl _) code.certainWitness_cost).mp
          (ExactLog.le_refl code.certainWitness.cost)) bigger)
      have zeroSaving : Equiv (code.naturalSaving code.certainWitness) zero := by
        have e := (ExactLog.sub_equiv_zero_iff _ _).mpr (ExactLog.equiv_symm code.certainWitness_cost)
        have image := ExactLog.interpret_congr e
        have lift := ExactLog.interpret_ofSignedRatio SignedRatio.zero
        rw [ExactLog.ofSignedRatio_zero] at lift
        exact equiv_trans (mul_congr (equiv_trans image lift) (equiv_refl _)) (zero_mul _)
      have start : Equiv (code.cliqueSavingPolynomial many QProb.zero) zero := by
        unfold cliqueSavingPolynomial quadraticCubic
        exact equiv_trans (add_congr (equiv_trans (mul_congr (equiv_refl _) (zero_mul _)) (mul_zero _))
          (equiv_trans (mul_congr (equiv_refl _) (zero_mul _)) (mul_zero _))) (zero_add _)
      have positive := (le_congr start (equiv_refl _)).mp
        (code.cliqueSavingPolynomial_mono many (QProb.zero_le d) near)
      exact le_trans ((le_congr (equiv_refl _) zeroSaving).mp ordered)
        ((le_congr (zero_add _) (equiv_refl _)).mp (add_le_add positive (remainder_nonneg _ _)))

/-- The converse at a declared at-least acceptance rate. Replacing
actual rejection by the possibly larger budget is justified by
monotonicity even when the cubic coefficient is negative. -/
theorem naturalSaving_le_cubic_budget (budget : QProb)
    (many : 2 ≤ code.grid.cells.length) (small : QProb.LE budget code.quadraticRejectionRadius)
    (fit : code.Feasible model (otherMass budget)) :
    LE (code.naturalSaving model) (add (code.cliqueSavingPolynomial many budget)
      (cubicRemainder code.cubicConverseConstant budget)) := by
  have unit : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.mul_one,Nat.one_mul] using Nat.le_of_lt (code.quadraticBudget_supported budget small)
  have bound := code.rejection_le_budget model budget unit fit
  exact le_trans (code.naturalSaving_le_cubic model fit many (QProb.le_trans bound small))
    (add_le_add (code.cliqueSavingPolynomial_mono many bound small) (cubicRemainder_mono _ bound))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
