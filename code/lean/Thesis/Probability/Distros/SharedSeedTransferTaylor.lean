import Thesis.Probability.Distros.SharedSeedDirectedTransfer
import Thesis.Probability.Distros.SharedSeedQuadraticBound
import Thesis.Probability.ConstructiveRealEntropyTransferTaylor

/-!
The modal law's exact entropy polynomial retains the signs of accepted
transfers. An incoming transfer lowers the modal mass relative to the
accepted output mass in that cell, and hence lowers the bilinear
contribution where rejection is concentrated.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance transferTaylorWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def halfReal := qreal ⟨1,2,by decide⟩

private def width : ConstructiveReal := qreal (QProb.ofNat code.grid.cells.length)

private theorem qreal_le {a b : QProb} (ordered : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered)

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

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

/-- Outgoing less incoming mass in the specified modal cell.
A negative value denotes net incoming transfer. -/
def netTransfer (word : Word n) : ConstructiveReal :=
  sub (qreal (code.transferFrom model word)) (qreal (code.transferTo model word))

/-- The finite normalized deviation factors into the rejection ledger
and the net accepted transfers. All ratios use the original proposal
record, with no division by a modal fibre. -/
theorem modal_deviation {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (listed : word ∈ code.grid.cells) :
    Equiv (EntropyTaylor.normalizedDeviation code.grid.cells.length (code.modalMass model word))
      (add (sub (mul code.width (qreal (code.rejectionAt model word))) (qreal (code.rejection model)))
        (mul code.width (code.netTransfer model word))) := by
  let N := code.width
  let B := qreal (code.baseline model)
  let d := qreal (code.rejection model)
  let p := qreal (code.modalMass model word)
  let R := qreal (code.rejectionAt model word)
  let o := qreal (code.transferFrom model word)
  let i := qreal (code.transferTo model word)
  have incoming := qreal_add (code.modalMass model word) (code.transferTo model word)
  have outgoing := equiv_trans (add_congr (qreal_add (code.baseline model) (code.rejectionAt model word)) (equiv_refl _))
    (qreal_add (QProb.add (code.baseline model) (code.rejectionAt model word)) (code.transferFrom model word))
  have balance : Equiv (add p i) (add (add B R) o) :=
    equiv_trans incoming (equiv_trans (qreal_equiv (code.modal_balance model fit word listed)) (equiv_symm outgoing))
  have moved : Equiv p (add (add B R) (sub o i)) := by
    have next := add_congr balance (equiv_refl (neg i))
    have reduced : Equiv (add (add p i) (neg i)) p :=
      equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _))
    exact equiv_trans (equiv_symm reduced) (equiv_trans next (add_assoc _ _ _))
  have unity : Equiv (add (mul N B) d) one :=
    equiv_trans (add_congr (qreal_mul _ _) (equiv_refl _)) (equiv_trans (qreal_add _ _)
      (qreal_equiv (code.baseline_complement model)))
  refine equiv_trans (EntropyTaylor.normalizedDeviation_formula code.grid.cells.length _) ?_
  refine equiv_trans (add_congr (mul_congr (equiv_refl _) moved) (neg_congr (equiv_symm unity))) ?_
  let a : RationalPolynomial.Expression 5 := .coordinate 0
  let b : RationalPolynomial.Expression 5 := .coordinate 1
  let r : RationalPolynomial.Expression 5 := .coordinate 2
  let u : RationalPolynomial.Expression 5 := .coordinate 3
  let e : RationalPolynomial.Expression 5 := .coordinate 4
  exact RationalPolynomial.Expression.equalityCheck_sound_real
    (.sub (.mul a (.add (.add b r) u)) (.add (.mul a b) e))
    (.add (.sub (.mul a r) e) (.mul a u)) (by decide +kernel)
    (fun k => if k.val = 0 then N else if k.val = 1 then B else if k.val = 2 then R
      else if k.val = 3 then code.netTransfer model word else d)

/-- The quadratic contribution to the modal entropy deficit, before
the cubic entropy term is subtracted. The leading part is the
centered rejection moment from the earlier quadratic converse. -/
theorem modalQuadratic_transfer_identity {threshold : QProb} (fit : code.Feasible model threshold) :
    let N := code.width
    let U := code.netTransfer model
    Equiv (EntropyTaylor.uniformQuadratic code.grid code.positive (model.seed.map (code.modal model)))
      (add (code.rejectionLeading model)
        (add (mul N (listSum (code.grid.cells.map (fun x => mul (qreal (code.rejectionAt model x)) (U x)))))
          (mul (mul N halfReal) (listSum (code.grid.cells.map (fun x => mul (U x) (U x))))))) := by
  apply EntropyTaylor.uniformQuadratic_transfer_identity code.grid code.positive _ (code.rejection model)
    (code.rejectionAt model) (code.transferFrom model) (code.transferTo model) (code.rejectionAt_sum model)
  · exact QProb.equiv_trans (code.transferFrom_sum model) (QProb.equiv_symm (code.transferTo_sum model))
  · exact code.modal_deviation model fit

/-- A declared cell's net transfer is bounded in both signs by the
total mass of moved accepted proposals. -/
theorem netTransfer_bounded (word : Word n) :
    LE (code.netTransfer model word) (qreal (code.transfer model)) ∧
      LE (neg (code.netTransfer model word)) (qreal (code.transfer model)) := by
  let o := qreal (code.transferFrom model word)
  let i := qreal (code.transferTo model word)
  let T := qreal (code.transfer model)
  have first : LE (sub o i) T := by
    have estimate := add_le_add (qreal_le (code.transferFrom_le model word))
      ((neg_le_neg_iff zero i).mpr (qreal_le (QProb.zero_le _)))
    exact (le_congr (equiv_refl _) (equiv_trans (add_congr (equiv_refl _) (neg_unique zero zero (add_zero zero)).symm)
      (add_zero _))).mp estimate
  have rotate : Equiv (neg (sub o i)) (sub i o) :=
    equiv_trans (neg_add _ _) (equiv_trans (add_congr (equiv_refl _) (neg_neg _)) (add_comm _ _))
  refine ⟨first, (le_congr (equiv_symm rotate) (equiv_refl _)).mp ?_⟩
  have estimate := add_le_add (qreal_le (code.transferTo_le model word))
    ((neg_le_neg_iff zero o).mpr (qreal_le (QProb.zero_le _)))
  exact (le_congr (equiv_refl _) (equiv_trans (add_congr (equiv_refl _) (equiv_symm (neg_unique zero zero (add_zero zero))))
    (add_zero _))).mp estimate

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
