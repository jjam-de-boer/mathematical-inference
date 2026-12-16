import Thesis.Probability.Distros.SharedSeedDirectedTransfer
import Thesis.Probability.Distros.SharedSeedEntropyLedgerError

/-!
# Weighted entropy comparison for a nearly uniform ledger

The logarithmic score of a cell is bounded by its own rejected mass
divided by the uniform accepted-cell mass. Summing these scores charges
total rejection once. Keeping the separate cell widths avoids a factor
of the number of cells in the sharp higher-distance coefficient.
-/

namespace Thesis.Probability.Distros

open ConstructiveReal FiniteProbRecord

private def nats (x : ExactLog) : ConstructiveReal := mul x.interpret lnTwo
private def qreal (x : QProb) : ConstructiveReal := ofSignedRatio x.toSignedRatio

private theorem qreal_le {a b : QProb} (below : QProb.LE a b) : LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem qreal_eq {a b : QProb} (same : QProb.Equiv a b) : Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) :
    Equiv (add (qreal a) (qreal b)) (qreal (QProb.add a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem qreal_mul (a b : QProb) :
    Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem sum_lift {A : Type u} (cells : List A) (f : A → QProb) :
    Equiv (listSum (cells.map (fun x => qreal (f x)))) (qreal (QProb.listSum (cells.map f))) := by
  induction cells with
  | nil => exact equiv_refl _
  | cons _ _ ih => exact equiv_trans (add_congr (equiv_refl _) ih) (qreal_add _ _)

/-- The upper error of the reference-to-modal entropy difference has
a quadratic KL term and a first variation bounded by the maximum outgoing
displacement times the sum of the relative widths. A negative displacement
does not require a separate log estimate because every score is nonnegative. -/
theorem Distro.entropy_gain_le_sum_width {A : Type u} [DecidableEq A]
    (μ reference : Distro A) (grid : EntropyGrid A)
    (support : μ.AlmostSurely (fun z => z ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun z => z ∈ grid.cells))
    (positive : reference.GridPositive grid)
    (floor : PositiveRatio) (width : A → QProb) (total radius : QProb)
    (small : ∀ z ∈ grid.cells, QProb.LE (width z) floor.toQProb)
    (lower : ∀ z ∈ grid.cells, QProb.LE floor.toQProb (reference.pmf z))
    (upper : ∀ z ∈ grid.cells, QProb.LE (reference.pmf z) (QProb.add floor.toQProb (width z)))
    (close : ∀ z ∈ grid.cells, QProb.LE (μ.pmf z) (QProb.add (reference.pmf z) radius))
    (tally : QProb.Equiv (QProb.listSum (grid.cells.map width)) total) :
    LE (sub (nats (reference.entropy grid referenceSupport)) (nats (μ.entropy grid support)))
      (add (nats (μ.relativeEntropy reference grid support referenceSupport positive))
        (qreal (QProb.mul radius (QProb.div total floor.toQProb floor.num_pos)))) := by
  let refRatio := fun (z : A) (live : 0 < (reference.pmf z).num) =>
    (⟨(reference.pmf z).num,(reference.pmf z).den,live,(reference.pmf z).den_pos⟩ : PositiveRatio)
  let score := fun z => if live : 0 < (reference.pmf z).num then
    ExactLog.log ((refRatio z live).mul floor.inv) else ExactLog.zero
  let offset := ExactLog.log floor.inv
  have repr (z : A) (listed : z ∈ grid.cells) :
      ExactLog.Equiv (ExactLog.log (refRatio z (positive z listed)).inv) (ExactLog.sub offset (score z)) := by
    let ref := refRatio z (positive z listed)
    have ratioEq : PositiveRatio.Equiv ((ref.mul floor.inv).mul ref.inv) floor.inv := by
      simp only [PositiveRatio.Equiv,PositiveRatio.mul,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv]
      ac_rfl
    exact ExactLog.equiv_symm (ExactLog.sub_eq_of_add
      (show ExactLog.Equiv offset (ExactLog.add (score z) (ExactLog.log ref.inv)) from by
        rw [show score z = ExactLog.log (ref.mul floor.inv) from dif_pos (positive z listed),ExactLog.log_mul]
        exact (ExactLog.log_equiv_log_iff _ _).mpr (PositiveRatio.equiv_symm ratioEq)))
  let bound := fun w => QProb.mul radius (QProb.div (width w) floor.toQProb floor.num_pos)
  have each (z : A) (listed : z ∈ grid.cells) :
      LE (mul (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (nats (score z))) (qreal (bound z)) := by
    have est : LE zero (nats (score z)) ∧ LE (nats (score z)) (qreal (QProb.div (width z) floor.toQProb floor.num_pos)) := by
      rw [show score z = ExactLog.log ((refRatio z (positive z listed)).mul floor.inv) from dif_pos (positive z listed)]
      exact natural_log_ratio_le_relative_width floor (refRatio z (positive z listed)) (width z)
        (lower z listed) (upper z listed) (small z listed)
    have step := (le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le (close z listed))
    have delta : LE (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (qreal radius) :=
      (le_congr (equiv_refl _) (add_sub_cancel _ _)).mp (add_le_add step (le_refl (neg (qreal (reference.pmf z)))))
    exact le_trans (mul_le_mul_nonnegative_right est.1 delta)
      ((le_congr (equiv_refl _) (qreal_mul _ _)).mp
        (mul_le_mul_nonnegative (qreal_le (QProb.zero_le radius)) est.2))
  have lift := listSum_map_mono grid.cells _ _ each
  let c := QProb.div radius floor.toQProb floor.num_pos
  have partialSum : QProb.Equiv (QProb.listSum (grid.cells.map bound))
      (QProb.mul c (QProb.listSum (grid.cells.map width))) := by
    have distribute := QProb.mul_listSum c (grid.cells.map width)
    rw [List.map_map] at distribute
    refine QProb.equiv_trans (QProb.listSum_map_congr _ _ _ (fun z => ?_)) (QProb.equiv_symm distribute)
    simp only [bound,c,Function.comp_apply,QProb.Equiv,QProb.mul,QProb.div]
    ac_rfl
  have whole : QProb.Equiv (QProb.listSum (grid.cells.map bound))
      (QProb.mul radius (QProb.div total floor.toQProb floor.num_pos)) := by
    refine QProb.equiv_trans partialSum (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) tally) ?_)
    simp only [c,QProb.Equiv,QProb.mul,QProb.div]
    ac_rfl
  have gain := μ.entropy_gain_eq_KL_add_shift reference grid support referenceSupport positive offset score repr
  exact (le_congr (equiv_symm gain) (add_congr (equiv_refl _)
    (equiv_trans (sum_lift _ _) (qreal_eq whole)))).mp (add_le_add (le_refl _) lift)

namespace SharedSeedAcceptance.Code

open FiniteProduct

local instance weightedLedgerWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

/-- Directed accepted transfer controls the entropy comparison with the
exact rejection ledger. Each outgoing cell mass may be bounded by a
common radius U. The first-variation term is U δ/b, where b is the
actual accepted mass per cell. The KL remainder uses the total transfer. -/
theorem rejectionLedger_modal_entropy_error_directed {threshold : QProb} (fit : code.Feasible model threshold)
    (small : QProb.LE (QProb.scale (n+1) (code.rejection model)) (code.baseline model))
    (inverseBound : Nat) (inverseFloor : (code.baseline model).den ≤ inverseBound*(code.baseline model).num)
    (U : QProb) (outgoing : ∀ w ∈ code.grid.cells, QProb.LE (code.transferFrom model w) U) :
    let b := code.baseline model
    let d := code.rejection model
    let T := code.transfer model
    let N := code.grid.cells.length
    LE (sub (nats ((code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)))
        (nats (code.modalEntropy model)))
      (add (qreal (QProb.scale (N*inverseBound) (QProb.mul T T)))
        (qreal (QProb.mul U (QProb.div d b fit.supported)))) := by
  intro b d T N
  let μ := model.seed.map (code.modal model)
  let ref := code.rejectionLedger model
  let floor : PositiveRatio := ⟨b.num,b.den,fit.supported,b.den_pos⟩
  let width := code.rejectionAt model
  have dBound : QProb.LE d b := by
    have grow : QProb.LE d (QProb.scale (n+1) d) :=
      QProb.le_of_same_den rfl (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    exact QProb.le_trans grow small
  have transferBound := QProb.le_trans (code.transfer_le_linear_rejection model) small
  have eq (w : Word n) (listed : w ∈ code.grid.cells) := code.rejectionLedger_pmf model fit w listed
  have lo (w : Word n) (listed : w ∈ code.grid.cells) : QProb.LE b (ref.pmf w) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (eq w listed)) (QProb.le_add_left _ _)
  have hi (w : Word n) (listed : w ∈ code.grid.cells) : QProb.LE (ref.pmf w) (QProb.add b (width w)) :=
    QProb.le_congr (QProb.equiv_symm (eq w listed)) (QProb.equiv_refl _) (QProb.le_refl _)
  have widthBound (w : Word n) (listed : w ∈ code.grid.cells) : QProb.LE (width w) b :=
    QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (code.rejectionAt_sum model)
      (QProb.le_listSum_of_mem _ (List.mem_map_of_mem listed))) dBound
  have close (w : Word n) (listed : w ∈ code.grid.cells) :
      QProb.LE (μ.pmf w) (QProb.add (ref.pmf w) T) ∧ QProb.LE (ref.pmf w) (QProb.add (μ.pmf w) T) := by
    have same := QProb.equiv_symm (eq w listed)
    have both := code.modal_cell_bounds model fit w listed
    exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr same (QProb.equiv_refl _)) both.1,
      QProb.le_congr same (QProb.equiv_refl _) both.2⟩
  have positive : ref.GridPositive code.grid := by
    intro w listed
    have carry := lo w listed
    have live : 0 < b.num*(ref.pmf w).den := Nat.mul_pos fit.supported (ref.pmf w).den_pos
    by_cases zero : (ref.pmf w).num = 0
    · change b.num*(ref.pmf w).den ≤ (ref.pmf w).num*b.den at carry
      rw [zero,Nat.zero_mul] at carry
      exact False.elim (Nat.not_lt_of_ge carry live)
    · exact Nat.pos_of_ne_zero zero
  have ratios (w : Word n) (listed : w ∈ code.grid.cells) :
      QProb.LE (μ.pmf w) (QProb.scale 2 (ref.pmf w)) := by
    have cmp := QProb.le_trans (close w listed).1
      (QProb.add_le_add (QProb.le_refl _) (QProb.le_trans transferBound (lo w listed)))
    exact QProb.le_congr (QProb.equiv_refl _) (by
      simp only [QProb.Equiv,QProb.scale,QProb.add,Nat.two_mul,Nat.add_mul]
      ac_rfl) cmp
  have inverse (w : Word n) (listed : w ∈ code.grid.cells) :
      (ref.pmf w).den ≤ inverseBound*(ref.pmf w).num := by
    have bound := Nat.mul_le_mul_right (ref.pmf w).den inverseFloor
    have order : b.num*(ref.pmf w).den ≤ (ref.pmf w).num*b.den := lo w listed
    have normalized : inverseBound*b.num*(ref.pmf w).den ≤
        (inverseBound*(ref.pmf w).num)*b.den := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left inverseBound order
    have sum := Nat.le_trans bound normalized
    rw [Nat.mul_comm b.den (ref.pmf w).den] at sum
    exact Nat.le_of_mul_le_mul_right sum b.den_pos
  have directed (w : Word n) (listed : w ∈ code.grid.cells) :
      QProb.LE (μ.pmf w) (QProb.add (ref.pmf w) U) := by
    have balance := code.modal_balance model fit w listed
    apply QProb.le_trans (QProb.le_add_left (code.modalMass model w) (code.transferTo model w))
    exact QProb.le_congr (QProb.equiv_symm balance) (QProb.equiv_refl _)
      (QProb.add_le_add (QProb.le_congr
        (QProb.equiv_refl _) (QProb.equiv_symm (eq w listed)) (QProb.le_refl _)) (outgoing w listed))
  have KL := μ.relativeEntropy_natural_le_quadratic ref code.grid (code.modalSupport model)
    (code.rejectionLedger_support model) positive T inverseBound ratios inverse close
  have gain := μ.entropy_gain_le_sum_width ref code.grid (code.modalSupport model)
    (code.rejectionLedger_support model) positive floor width d U widthBound lo hi directed (code.rejectionAt_sum model)
  exact le_trans gain (add_le_add KL (le_refl _))

end SharedSeedAcceptance.Code
end Thesis.Probability.Distros
