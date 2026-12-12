import Thesis.Probability.Distros.SharedSeedQuadraticWitness

/-!
# Rejection must concentrate in a nearly optimal protocol

The entropy loss inside the modal fibres and the deficiency of the
rejection second moment are both nonnegative. Comparing the second
moment upper bound with the actual one-flip polynomial makes their
sum third order. There is no assumption of a positive minimum weight
among all seed labels.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProduct

local instance concentrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def halfReal := qreal ⟨1,2,by decide⟩

private def cq (x : ConstructiveReal) := mul x (mul x x)

private theorem qreal_le {a b : QProb} (ordered : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered)

def naturalModalLoss : ConstructiveReal := mul (code.modalLoss model).interpret lnTwo

theorem naturalModalLoss_nonnegative : LE zero (code.naturalModalLoss model) := by
  have loss := ExactLog.interpret_mono (model.seed.conditionalEntropyMap_nonneg (code.modal model) model.grid code.grid)
  have zeroValue := ExactLog.interpret_ofSignedRatio SignedRatio.zero
  rw [ExactLog.ofSignedRatio_zero] at zeroValue
  exact mul_nonnegative ((le_congr zeroValue (equiv_refl _)).mp loss)
    (le_trans (qreal_le (QProb.zero_le _)) lnTwo_lower)

/-- The improvement of the modal readout splits into the actual
seed saving and the entropy lost in forgetting the seed label. -/
theorem naturalSaving_add_loss :
    Equiv (add (code.naturalSaving model) (code.naturalModalLoss model)) (code.modalSaving model) := by
  let base := code.logSize
  let H := code.modalEntropy model
  let L := code.modalLoss model
  have negate := ExactLog.neg_congr (code.modal_entropy_chain model)
  rw [ExactLog.neg_add] at negate
  have exactChain : ExactLog.Equiv (ExactLog.add (ExactLog.sub base model.cost) L) (ExactLog.sub base H) := by
    refine ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.add_congr (ExactLog.equiv_refl _) negate)
      (ExactLog.equiv_refl _)) ?_
    rw [ExactLog.add_assoc]
    apply ExactLog.add_congr (ExactLog.equiv_refl _)
    rw [ExactLog.add_assoc]
    exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _)
      (ExactLog.equiv_trans (ExactLog.add_comm _ _) (ExactLog.add_neg L))) (by
        rw [ExactLog.add_zero]; exact ExactLog.equiv_refl _)
  refine equiv_trans (equiv_symm (add_mul _ _ _)) (mul_congr ?_ (equiv_refl _))
  exact equiv_trans (equiv_symm (ExactLog.interpret_add _ _)) (ExactLog.interpret_congr exactChain)

/-- Zero precisely when the rejection second moment takes its maximum
possible value for the stated total. -/
def rejectionDeficiency : ConstructiveReal :=
  let d := qreal (code.rejection model)
  sub (mul d d) (code.rejectionMoment model)

theorem rejectionDeficiency_nonnegative : LE zero (code.rejectionDeficiency model) :=
  (zero_le_sub_iff _ _).mpr (EntropyTaylor.rejection_second_moment_bound code.grid.cells
    (code.rejectionAt model) (code.rejection model) (code.rejectionAt_sum model))

private def scaledDeficiency : ConstructiveReal :=
  mul (mul (qreal (QProb.ofNat code.grid.cells.length)) halfReal) (code.rejectionDeficiency model)

private theorem rejectionLeading_eq :
    Equiv (code.rejectionLeading model) (sub (code.quadraticLeading (code.rejection model)) (code.scaledDeficiency model)) := by
  let d := qreal (code.rejection model)
  let m := code.rejectionMoment model
  let c := mul (qreal (QProb.ofNat code.grid.cells.length)) halfReal
  let e := mul (mul d d) halfReal
  let d2 := mul d d
  refine equiv_trans ?_ (add_congr (code.quadraticLeading_value (code.rejection model)) (equiv_refl _))
  let C : RationalPolynomial.Expression 4 := .coordinate 0
  let M : RationalPolynomial.Expression 4 := .coordinate 1
  let D : RationalPolynomial.Expression 4 := .coordinate 2
  let E : RationalPolynomial.Expression 4 := .coordinate 3
  exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub (.mul C M) E)
    (.sub (.sub (.mul C D) E) (.mul C (.sub D M))) (by decide +kernel)
    (fun i => if i.val = 0 then c else if i.val = 1 then m else if i.val = 2 then d2 else e)

private theorem tradeoff_slack (A B C L D : ConstructiveReal)
    (joint : LE (add (sub A B) L) (add (sub A D) C)) : LE (add L D) (add B C) := by
  let residual := sub (add B D) A
  have shifted := add_le_add joint (le_refl residual)
  let a : RationalPolynomial.Expression 5 := .coordinate 0
  let b : RationalPolynomial.Expression 5 := .coordinate 1
  let c : RationalPolynomial.Expression 5 := .coordinate 2
  let l : RationalPolynomial.Expression 5 := .coordinate 3
  let d : RationalPolynomial.Expression 5 := .coordinate 4
  let extra := RationalPolynomial.Expression.sub (.add b d) a
  let assign := fun i : Fin 5 => if i.val = 0 then A else if i.val = 1 then B else
    if i.val = 2 then C else if i.val = 3 then L else D
  have left : Equiv (add (add (sub A B) L) residual) (add L D) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.add (.add (.sub a b) l) extra)
      (.add l d) (by decide +kernel) assign
  have right : Equiv (add (add (sub A D) C) residual) (add B C) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.add (.add (.sub a d) c) extra)
      (.add b c) (by decide +kernel) assign
  exact (le_congr left right).mp shifted

/-- The extra cubic allowance from comparing with exact-rate one-flip
cost. All arithmetic here is on explicit rational constants. -/
def concentrationConstant : ConstructiveReal :=
  let j := qreal (QProb.ofNat (code.grid.cells.length - 1))
  add (qreal (QProb.ofNat code.quadraticErrorConstant))
    (mul (mul j (sub j one)) (ofSignedRatio ⟨1,6,by decide⟩))

/-- The quadratic bound has a quantitative stability form. Any seed
whose saving reaches the one-flip polynomial has only cubic room
for within-fibre entropy and for spreading rejection among cells.
This includes every seed whose cost is at most that of the one-flip
witness at the same actual rejection. -/
theorem modalLoss_deficiency_le_cubic {threshold : QProb} (fit : code.Feasible model threshold)
    (competitive : ExactLog.LE model.cost code.logSize)
    (near : QProb.LE (code.rejection model) code.quadraticRejectionRadius)
    (oneFlip : LE (code.oneFlipTaylor (code.rejection model)) (code.naturalSaving model)) :
    LE (add (code.naturalModalLoss model) (code.scaledDeficiency model))
      (mul code.concentrationConstant (cq (qreal (code.rejection model)))) := by
  let d := code.rejection model
  let j := qreal (QProb.ofNat (code.grid.cells.length - 1))
  let b := mul (mul j (sub j one)) (ofSignedRatio ⟨1,6,by decide⟩)
  let C := qreal (QProb.ofNat code.quadraticErrorConstant)
  let x := cq (qreal d)
  let A := code.quadraticLeading d
  have upper := code.modalSaving_le_rejection_moment model fit competitive near
  have initial := (le_congr (equiv_refl _) (code.naturalSaving_add_loss model)).mp
    (add_le_add oneFlip (le_refl (code.naturalModalLoss model)))
  have reduced := (le_congr (equiv_refl _) (add_congr (code.rejectionLeading_eq model) (equiv_refl _))).mp upper
  have final := tradeoff_slack A (mul b x) (mul C x) (code.naturalModalLoss model)
    (code.scaledDeficiency model) (le_trans initial reduced)
  exact (le_congr (equiv_refl _) (equiv_trans (add_comm _ _) (equiv_symm (add_mul _ _ _)))).mp final

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
