import Thesis.Probability.Distros.LogExpectation
import Thesis.Probability.Distros.RelativeEntropyQuadratic
import Thesis.Probability.ConstructiveRealRationalScaling
import Thesis.Probability.Distros.SharedSeedExactRejectionConcentration
import Thesis.Probability.Distros.SharedSeedDominantTransfer
import Thesis.Probability.Distros.SharedSeedCodeOneFlip
import Thesis.Probability.Distros.SharedSeedLocalTransfer
import Thesis.Probability.Distros.SharedSeedModalQuadratic

/-!
# Entropy gain from bounded changes in cell masses

When reference surprisal is nearly constant, normalization cancels
the constant term in the entropy comparison. The first variation is
then bounded by the range of the remaining score times the mass
change. The only other term is the exact KL divergence.
-/

namespace Thesis.Probability.Distros

open ConstructiveReal

/-- Value of an exact logarithmic expression in natural units. -/
private def nats (x : ExactLog) : ConstructiveReal := mul x.interpret lnTwo

private def qreal (x : QProb) : ConstructiveReal := ofSignedRatio x.toSignedRatio

private theorem qreal_le {x y : QProb} (order : QProb.LE x y) : LE (qreal x) (qreal y) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_add (x y : QProb) :
    Equiv (add (qreal x) (qreal y)) (qreal (QProb.add x y)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem nats_congr {x y : ExactLog} (same : ExactLog.Equiv x y) : Equiv (nats x) (nats y) :=
  mul_congr (ExactLog.interpret_congr same) (equiv_refl _)

private theorem nats_sub (x y : ExactLog) :
    Equiv (nats (ExactLog.sub x y)) (sub (nats x) (nats y)) := by
  unfold nats ExactLog.sub
  refine equiv_trans (mul_congr (ExactLog.interpret_add _ _) (equiv_refl _)) ?_
  refine equiv_trans (add_mul _ _ _) (add_congr (equiv_refl _) ?_)
  exact equiv_trans (mul_congr (ExactLog.interpret_neg _) (equiv_refl _)) (neg_mul _ _)

private theorem nats_scale_ratio (p : QProb) (score : ExactLog) :
    Equiv (nats (ExactLog.scaleRatio p score)) (mul (qreal p) (nats score)) :=
  equiv_trans (mul_congr (ExactLog.interpret_scaleRatio _ _) (equiv_refl _))
    (equiv_trans (mul_congr (scaleRatio_mul _ _) (equiv_refl _)) (mul_assoc _ _ _))

private theorem nats_listSum (xs : List A) (f : A → ExactLog) :
    Equiv (nats (ExactLog.listSum (xs.map f))) (listSum (xs.map (fun x => nats (f x)))) := by
  have sum := ExactLog.interpret_listSum (xs.map f)
  unfold nats
  refine equiv_trans (mul_congr sum (equiv_refl _)) ?_
  have spread := listSum_mul ((xs.map f).map ExactLog.interpret) lnTwo
  simpa only [List.map_map,Function.comp_def] using spread

private theorem crossEntropy_sub_score [DecidableEq A] (μ reference : Distro A) (grid : EntropyGrid A)
    (support : μ.AlmostSurely (fun z => z ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun z => z ∈ grid.cells))
    (positive : reference.GridPositive grid)
    (offset : ExactLog) (score : A → ExactLog)
    (represented : ∀ z (inside : z ∈ grid.cells),
      ExactLog.Equiv (ExactLog.log ⟨(reference.pmf z).den,(reference.pmf z).num,
        (reference.pmf z).den_pos,positive z inside⟩) (ExactLog.sub offset (score z))) :
    ExactLog.Equiv (μ.crossEntropy reference grid support referenceSupport positive)
      (ExactLog.sub offset (μ.logExpectation grid support score)) := by
  refine ExactLog.equiv_trans (μ.crossEntropy_eq_logExpectation reference grid support referenceSupport positive _ represented) ?_
  refine ExactLog.equiv_trans (μ.logExpectation_add grid support (fun _ => offset) (fun z => ExactLog.neg (score z))) ?_
  refine ExactLog.add_congr (μ.logExpectation_constant grid support offset) ?_
  unfold Distro.logExpectation
  have terms := ExactLog.listSum_map_congr grid.cells (fun z => ExactLog.scaleRatio (μ.pmf z) (ExactLog.neg (score z)))
    (fun z => ExactLog.neg (ExactLog.scaleRatio (μ.pmf z) (score z)))
    (fun z _ => by
      change ExactLog.Equiv (ExactLog.scaleRatio (μ.pmf z) (ExactLog.neg (score z))) _
      rw [ExactLog.scaleRatio_neg]
      exact ExactLog.equiv_refl _)
  rw [ExactLog.listSum_map_neg] at terms
  exact terms

private theorem real_gain_identity (m r c a b : ConstructiveReal)
    (ref : Equiv r (sub c b)) :
    Equiv (sub r m) (add (sub (sub c a) m) (sub a b)) := by
  refine equiv_trans (add_congr ref (equiv_refl _)) ?_
  let Expr := RationalPolynomial.Expression 4
  let M : Expr := .coordinate 0
  let C : Expr := .coordinate 1
  let A : Expr := .coordinate 2
  let B : Expr := .coordinate 3
  exact RationalPolynomial.Expression.equalityCheck_sound_real (.sub (.sub C B) M)
    (.add (.sub (.sub C A) M) (.sub A B)) (by decide +kernel)
    (fun i => match i.val with | 0 => m | 1 => c | 2 => a | _ => b)

/-- Exact transfer identity at the reference law. The declared score
is a constant minus reference surprisal, so only changes in PMF
multiply its varying part. The reference must be positive throughout
the grid. The observed law may have zero cells. -/
theorem Distro.entropy_gain_eq_KL_add_shift [DecidableEq A] (μ reference : Distro A) (grid : EntropyGrid A)
    (support : μ.AlmostSurely (fun z => z ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun z => z ∈ grid.cells))
    (positive : reference.GridPositive grid) (offset : ExactLog) (score : A → ExactLog)
    (represented : ∀ z (inside : z ∈ grid.cells),
      ExactLog.Equiv (ExactLog.log ⟨(reference.pmf z).den,(reference.pmf z).num,
        (reference.pmf z).den_pos,positive z inside⟩) (ExactLog.sub offset (score z))) :
    Equiv (sub (nats (reference.entropy grid referenceSupport)) (nats (μ.entropy grid support)))
      (add (nats (μ.relativeEntropy reference grid support referenceSupport positive))
        (listSum (grid.cells.map (fun z => mul (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (nats (score z)))))) := by
  let hx := nats (μ.entropy grid support)
  let hy := nats (reference.entropy grid referenceSupport)
  let c := nats offset
  let a := nats (μ.logExpectation grid support score)
  let b := nats (reference.logExpectation grid referenceSupport score)
  let K := nats (μ.relativeEntropy reference grid support referenceSupport positive)
  have hyEq : Equiv hy (sub c b) :=
    equiv_trans (nats_congr (ExactLog.equiv_trans
      (ExactLog.equiv_symm (reference.crossEntropy_self grid referenceSupport positive))
      (crossEntropy_sub_score reference reference grid referenceSupport referenceSupport positive offset score represented)))
      (nats_sub _ _)
  have KlEq : Equiv K (sub (sub c a) hx) := by
    refine equiv_trans (nats_congr (μ.relativeEntropy_cross_sub reference grid support referenceSupport positive)) ?_
    exact equiv_trans (nats_sub _ _) (add_congr
      (equiv_trans (nats_congr (crossEntropy_sub_score μ reference grid support referenceSupport positive offset score represented))
        (nats_sub _ _)) (equiv_refl _))
  have scoreTerms :
      Equiv (sub a b)
        (listSum (grid.cells.map (fun z => mul (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (nats (score z))))) := by
    have eq (z : A) : Equiv (sub (nats (ExactLog.scaleRatio (μ.pmf z) (score z)))
          (nats (ExactLog.scaleRatio (reference.pmf z) (score z))))
        (mul (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (nats (score z))) :=
      equiv_trans (add_congr (nats_scale_ratio _ _) (neg_congr (nats_scale_ratio _ _)))
        (equiv_symm (sub_mul _ _ _))
    have scoreDifference := ExactLog.listSum_map_sub grid.cells
      (fun z => ExactLog.scaleRatio (μ.pmf z) (score z))
      (fun z => ExactLog.scaleRatio (reference.pmf z) (score z))
    exact equiv_trans (equiv_symm (equiv_trans (nats_congr scoreDifference) (nats_sub _ _)))
      (equiv_trans (nats_listSum _ _) (listSum_map_congr _ _ _ (fun z _ => equiv_trans (nats_sub _ _) (eq z))))
  exact equiv_trans (real_gain_identity hx hy c a b hyEq)
    (add_congr (equiv_symm KlEq) scoreTerms)

/-- A score upper bound times the largest cell displacement controls
the linear term. We retain the exact quadratic KL residual so this
lemma can be used with any horizon-specific inverse reference bound. -/
theorem Distro.entropy_gain_le_KL_add_displacement [DecidableEq A] (μ reference : Distro A) (grid : EntropyGrid A)
    (support : μ.AlmostSurely (fun z => z ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun z => z ∈ grid.cells))
    (positive : reference.GridPositive grid) (offset : ExactLog) (score : A → ExactLog)
    (represented : ∀ z (inside : z ∈ grid.cells),
      ExactLog.Equiv (ExactLog.log ⟨(reference.pmf z).den,(reference.pmf z).num,
        (reference.pmf z).den_pos,positive z inside⟩) (ExactLog.sub offset (score z)))
    (radius : QProb) (scoreCap : ConstructiveReal)
    (close : ∀ z ∈ grid.cells, QProb.LE (μ.pmf z) (QProb.add (reference.pmf z) radius))
    (bounds : ∀ z ∈ grid.cells, LE zero (nats (score z)) ∧ LE (nats (score z)) scoreCap) :
    LE (sub (nats (reference.entropy grid referenceSupport)) (nats (μ.entropy grid support)))
      (add (nats (μ.relativeEntropy reference grid support referenceSupport positive))
        (scaleNat grid.cells.length (mul (qreal radius) scoreCap))) := by
  have eq := μ.entropy_gain_eq_KL_add_shift reference grid support referenceSupport positive offset score represented
  have each (z : A) (listed : z ∈ grid.cells) :
      LE (mul (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (nats (score z)))
        (mul (qreal radius) scoreCap) := by
    have step := (le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le (close z listed))
    have delta : LE (sub (qreal (μ.pmf z)) (qreal (reference.pmf z))) (qreal radius) :=
      (le_congr (equiv_refl _) (add_sub_cancel _ _)).mp (add_le_add step (le_refl (neg (qreal (reference.pmf z)))))
    exact le_trans (mul_le_mul_nonnegative_right (bounds z listed).1 delta)
      (mul_le_mul_nonnegative (qreal_le (QProb.zero_le radius)) (bounds z listed).2)
  have lift := listSum_map_mono grid.cells _ _ each
  have tally (xs : List A) : Equiv (listSum (xs.map (fun _ => mul (qreal radius) scoreCap)))
      (scaleNat xs.length (mul (qreal radius) scoreCap)) := by
    induction xs with
    | nil => exact equiv_refl _
    | cons z rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (add_comm _ _)
  exact (le_congr (equiv_symm eq) (add_congr (equiv_refl _) (tally grid.cells))).mp
    (add_le_add (le_refl _) lift)

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem div_mono_numerator {a b : QProb} (floor : PositiveRatio) (order : QProb.LE a b) :
    QProb.LE (QProb.div a floor.toQProb floor.num_pos) (QProb.div b floor.toQProb floor.num_pos) := by
  change (a.num*floor.den)*(b.den*floor.num) ≤ (b.num*floor.den)*(a.den*floor.num)
  calc
    _ = (a.num*b.den)*(floor.den*floor.num) := by ac_rfl
    _ ≤ (b.num*a.den)*(floor.den*floor.num) := Nat.mul_le_mul_right _ order
    _ = _ := by ac_rfl

/-- On a positive floor interval of relative width at most one, the
natural log score above the floor is between zero and the relative
width. This numerical certificate is independent of the recorded
denominator of any probability cell in the interval. -/
theorem natural_log_ratio_le_relative_width (floor value : PositiveRatio) (width : QProb)
    (above : PositiveRatio.LE floor value)
    (inside : QProb.LE value.toQProb (QProb.add floor.toQProb width))
    (small : QProb.LE width floor.toQProb) :
    let ratio := value.mul floor.inv
    let upper := QProb.div width floor.toQProb floor.num_pos
    LE zero (nats (ExactLog.log ratio)) ∧ LE (nats (ExactLog.log ratio)) (qreal upper) := by
  intro ratio upper
  let x := qreal ratio.toQProb
  have aboveOne : QProb.LE QProb.one ratio.toQProb := by
    change 1*(value.den*floor.num) ≤ (value.num*floor.den)*1
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm] using above
  have interval := div_mono_numerator floor inside
  have split := QProb.equiv_trans (QProb.div_add_same_denominator floor.toQProb width floor.toQProb floor.num_pos)
    (QProb.add_congr (QProb.div_self floor.toQProb floor.num_pos) (QProb.equiv_refl upper))
  have cap : QProb.LE ratio.toQProb (QProb.add QProb.one upper) :=
    QProb.le_congr (QProb.equiv_refl _) split interval
  have close := QProb.div_le_one_of_le width floor.toQProb floor.num_pos small
  have two : QProb.Equiv (QProb.add QProb.one QProb.one) (QProb.ofNat 2) := by decide +kernel
  have belowTwo := QProb.le_trans cap (QProb.le_congr (QProb.equiv_refl _) two
    (QProb.add_le_add (QProb.le_refl _) close))
  have xLower : LE one x := qreal_le aboveOne
  have xUpper : LE x (ofSignedRatio ⟨2,1,by decide⟩) := qreal_le belowTwo
  have tangent := positiveLn_le_sub_one x PositiveRatio.one xLower (le_refl one) xUpper (Or.inl xLower)
  have read : Equiv (nats (ExactLog.log ratio)) (x.positiveLn PositiveRatio.one xLower) :=
    mul_congr (equiv_symm (positiveLog2_ofPositiveRatio ratio PositiveRatio.one xLower)) (equiv_refl _)
  have upperReal := (le_congr (equiv_refl _) (equiv_symm (qreal_add _ _))).mp (qreal_le cap)
  have compare : LE (sub x one) (qreal upper) :=
    (le_congr (equiv_refl _) (add_sub_cancel _ _)).mp (add_le_add upperReal (le_refl (neg one)))
  have sign := positiveLog2_nonnegative x PositiveRatio.one xLower xLower
  have lnSign := le_trans (qreal_le (QProb.zero_le _)) lnTwo_lower
  exact ⟨(le_congr (equiv_refl _) (equiv_symm read)).mp (mul_nonnegative sign lnSign),
    le_trans ((le_congr (equiv_symm read) (equiv_refl _)).mp tangent) compare⟩

/-- The gap between two entropies with nearly uniform reference cells
is at most a KL term plus a product of the cell displacement and the
relative width of the reference masses. A separate likelihood-ratio
bound can then make the KL term quadratic. -/
theorem Distro.entropy_gain_le_relative_width [DecidableEq A] (μ reference : Distro A) (grid : EntropyGrid A)
    (support : μ.AlmostSurely (fun z => z ∈ grid.cells))
    (referenceSupport : reference.AlmostSurely (fun z => z ∈ grid.cells))
    (floor : PositiveRatio) (width radius : QProb) (small : QProb.LE width floor.toQProb)
    (lower : ∀ z ∈ grid.cells, QProb.LE floor.toQProb (reference.pmf z))
    (upper : ∀ z ∈ grid.cells, QProb.LE (reference.pmf z) (QProb.add floor.toQProb width))
    (close : ∀ z ∈ grid.cells, QProb.LE (μ.pmf z) (QProb.add (reference.pmf z) radius)) :
    let positive : reference.GridPositive grid := fun z listed => by
      have order := lower z listed
      change floor.num*(reference.pmf z).den ≤ (reference.pmf z).num*floor.den at order
      by_cases null : (reference.pmf z).num = 0
      · rw [null,Nat.zero_mul] at order
        exact False.elim (Nat.not_lt_of_ge order (Nat.mul_pos floor.num_pos (reference.pmf z).den_pos))
      · exact Nat.pos_of_ne_zero null
    LE (sub (nats (reference.entropy grid referenceSupport)) (nats (μ.entropy grid support)))
      (add (nats (μ.relativeEntropy reference grid support referenceSupport positive))
        (scaleNat grid.cells.length (mul (qreal radius) (qreal (QProb.div width floor.toQProb floor.num_pos))))) := by
  intro positive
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
  apply μ.entropy_gain_le_KL_add_displacement reference grid support referenceSupport positive offset score repr radius _ close
  intro z listed
  change LE zero (nats (score z)) ∧ LE (nats (score z)) (qreal (QProb.div width floor.toQProb floor.num_pos))
  rw [show score z = ExactLog.log ((refRatio z (positive z listed)).mul floor.inv) from dif_pos (positive z listed)]
  exact natural_log_ratio_le_relative_width floor (refRatio z (positive z listed)) width (lower z listed) (upper z listed) small

end Thesis.Probability.Distros

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance perturbationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

/-- An accepted transfer is a disagreement with the accepted seed
readout. The general mismatch bound therefore also controls the
total transfer by `(n+1) δ`, independently of any entropy premise. -/
theorem transfer_le_linear_rejection :
    QProb.LE (code.transfer model) (QProb.scale (n+1) (code.rejection model)) := by
  refine QProb.le_trans (model.tagged.probVal_mono
    (fun pair => code.accept pair.2 && decide (pair.2 ≠ code.modal model pair.1))
    (fun pair => decide (pair.2 ≠ code.modal model pair.1))
    (fun pair accepted => (Bool.and_eq_true_iff.mp accepted).2)) ?_
  exact model.tagged_acceptedMode_error_le code.accept (fun _ => code.defaultWord) code.flip_rejected

private theorem ledger_lower {threshold : QProb} (fit : code.Feasible model threshold)
    (w : Word n) (listed : w ∈ code.grid.cells) :
    QProb.LE (code.baseline model) ((code.rejectionLedger model).pmf w) :=
  QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (code.rejectionLedger_pmf model fit w listed))
    (QProb.le_add_left _ _)

private theorem ledger_upper {threshold : QProb} (fit : code.Feasible model threshold)
    (w : Word n) (listed : w ∈ code.grid.cells) :
    QProb.LE ((code.rejectionLedger model).pmf w) (QProb.add (code.baseline model) (code.rejection model)) := by
  have sub : QProb.LE (code.rejectionAt model w) (code.rejection model) :=
    QProb.le_congr (QProb.equiv_refl _) (model.tagged_output (complement code.accept))
      (model.tagged.probVal_mono _ _ (fun _ found => (Bool.and_eq_true_iff.mp found).2))
  exact QProb.le_congr (QProb.equiv_symm (code.rejectionLedger_pmf model fit w listed)) (QProb.equiv_refl _)
    (QProb.add_le_add (QProb.le_refl _) sub)

private theorem ledger_close {threshold : QProb} (fit : code.Feasible model threshold)
    (w : Word n) (listed : w ∈ code.grid.cells) :
    QProb.LE (code.modalMass model w) (QProb.add ((code.rejectionLedger model).pmf w) (code.transfer model)) ∧
      QProb.LE ((code.rejectionLedger model).pmf w) (QProb.add (code.modalMass model w) (code.transfer model)) := by
  have eq := QProb.equiv_symm (code.rejectionLedger_pmf model fit w listed)
  have both := code.modal_cell_bounds model fit w listed
  exact ⟨QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr eq (QProb.equiv_refl _)) both.1,
    QProb.le_congr eq (QProb.equiv_refl _) both.2⟩

/-- Uniform accepted cells make the first-variation term of the
actual modal entropy comparison proportional to rejection times
transfer. The residual is quadratic in the transfer alone. At a
positive acceptance `a`, the floor is `a/N`. -/
theorem rejectionLedger_modal_entropy_error {threshold : QProb} (fit : code.Feasible model threshold)
    (small : QProb.LE (QProb.scale (n+1) (code.rejection model)) (code.baseline model))
    (inverseBound : Nat) (inverseFloor : (code.baseline model).den ≤ inverseBound*(code.baseline model).num) :
    let b := code.baseline model
    let d := code.rejection model
    let T := code.transfer model
    let N := code.grid.cells.length
    LE (sub (nats ((code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)))
        (nats (code.modalEntropy model)))
      (add (qreal (QProb.scale (N*inverseBound) (QProb.mul T T)))
        (scaleNat N (mul (qreal T) (qreal (QProb.div d b fit.supported))))) := by
  intro b d T N
  let μ := model.seed.map (code.modal model)
  let ref := code.rejectionLedger model
  let floor : PositiveRatio := ⟨b.num,b.den,fit.supported,b.den_pos⟩
  have dBound : QProb.LE d b := by
    have grow : QProb.LE d (QProb.scale (n+1) d) :=
      QProb.le_of_same_den rfl (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
    exact QProb.le_trans grow small
  have transferBound := QProb.le_trans (code.transfer_le_linear_rejection model) small
  have close := code.ledger_close model fit
  have lo := code.ledger_lower model fit
  have hi := code.ledger_upper model fit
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
  have KL := μ.relativeEntropy_natural_le_quadratic ref code.grid (code.modalSupport model)
    (code.rejectionLedger_support model) positive T inverseBound ratios inverse close
  have gain := μ.entropy_gain_le_relative_width ref code.grid (code.modalSupport model)
    (code.rejectionLedger_support model) floor d T dBound lo hi (fun w listed => (close w listed).1)
  exact le_trans gain (add_le_add KL (le_refl _))

private theorem qreal_mul (a b : QProb) :
    Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _


private theorem weighted_rate_floor
    (small : QProb.LE (QProb.scale (2*code.grid.cells.length*(n+1)) (code.rejection model)) QProb.one) :
    let N := code.grid.cells.length
    let d := code.rejection model
    let floor : QProb := ⟨1,2*N,Nat.mul_pos (by decide) code.positive⟩
    QProb.LE floor (code.baseline model) ∧ QProb.LE (QProb.scale (n+1) d) floor := by
  intro N d floor
  let a := model.proposal.probVal code.accept
  have split : a.num+d.num = a.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have twoN : 2 ≤ 2*N := Nat.le_mul_of_pos_right _ code.positive
  have factor : 2 ≤ 2*N*(n+1) := Nat.le_trans twoN (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
  have smallNat : 2*N*(n+1)*d.num ≤ d.den := by
    simpa only [QProb.LE,QProb.scale,QProb.one,Nat.mul_one,Nat.one_mul] using small
  have halfReject : d.num*2 ≤ a.den := by
    have order := Nat.le_trans (Nat.mul_le_mul_right d.num factor) smallNat
    simpa only [Nat.mul_comm d.num 2] using order
  have halfAccept : a.den ≤ a.num*2 := by omega
  constructor
  · change 1*(a.den*N) ≤ a.num*(2*N)
    simpa only [Nat.one_mul,Nat.mul_assoc] using Nat.mul_le_mul_right N halfAccept
  · change ((n+1)*d.num)*(2*N) ≤ 1*d.den
    simpa only [Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using smallNat

/-- An explicit `O(δ T)` entropy comparison on the original proposal
ledger, with `δ` its rejection and `T` its total accepted transfer.
The error does not have a fixed cubic or quartic remainder. Degree
bounds on the transferred mass can therefore improve its order. -/
theorem rejectionLedger_modal_entropy_error_linear {threshold : QProb} (fit : code.Feasible model threshold)
    (small : QProb.LE (QProb.scale (2*code.grid.cells.length*(n+1)) (code.rejection model)) QProb.one) :
    let d := code.rejection model
    let T := code.transfer model
    let N := code.grid.cells.length
    LE (sub (nats ((code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)))
        (nats (code.modalEntropy model)))
      (qreal (QProb.scale (2*N*N*(n+2)) (QProb.mul d T))) := by
  intro d T N
  let b := code.baseline model
  let f : QProb := ⟨1,2*N,Nat.mul_pos (by decide) code.positive⟩
  let I := 2*N
  have floors := code.weighted_rate_floor model small
  have floorOrder : QProb.LE f b := floors.1
  have width : QProb.LE (QProb.scale (n+1) d) b := QProb.le_trans floors.2 floorOrder
  have inverseBound : b.den ≤ I*b.num := by
    simpa only [QProb.LE,f,Nat.one_mul,Nat.mul_comm] using floorOrder
  have base := code.rejectionLedger_modal_entropy_error model fit width I inverseBound
  have ratio : QProb.LE (QProb.div d b fit.supported) (QProb.scale I d) := by
    change (d.num*b.den)*d.den ≤ (I*d.num)*(d.den*b.num)
    calc
      _ = b.den*(d.num*d.den) := by ac_rfl
      _ ≤ (I*b.num)*(d.num*d.den) := Nat.mul_le_mul_right _ inverseBound
      _ = _ := by ac_rfl
  have square : QProb.LE (QProb.mul T T) (QProb.mul (QProb.scale (n+1) d) T) :=
    QProb.mul_le_mul (code.transfer_le_linear_rejection model) (QProb.le_refl T)
  have joined := add_le_add (qreal_le (QProb.scale_le_scale (N*I) square))
    (scaleNat_mono (mul_le_mul_nonnegative (qreal_le (QProb.zero_le T)) (qreal_le ratio)) N)
  have linear : Equiv (scaleNat N (mul (qreal T) (qreal (QProb.scale I d))))
      (qreal (QProb.scale (N*I) (QProb.mul d T))) := by
    refine equiv_trans (scaleNat_mul _ _) (equiv_trans
      (mul_congr (equiv_refl _) (qreal_mul _ _)) (equiv_trans (qreal_mul _ _) (qreal_equiv ?_)))
    simp only [QProb.Equiv,QProb.scale,QProb.mul,QProb.ofNat,Nat.one_mul]
    ac_rfl
  have quadratic : QProb.Equiv (QProb.scale (N*I) (QProb.mul (QProb.scale (n+1) d) T))
      (QProb.scale (N*I*(n+1)) (QProb.mul d T)) := by
    simp only [QProb.Equiv,QProb.scale,QProb.mul]
    ac_rfl
  have combined : QProb.Equiv
      (QProb.add (QProb.scale (N*I*(n+1)) (QProb.mul d T)) (QProb.scale (N*I) (QProb.mul d T)))
      (QProb.scale (2*N*N*(n+2)) (QProb.mul d T)) := by
    refine QProb.equiv_trans (QProb.equiv_symm (by
      have distrib (p : QProb) (k l : Nat) :
          QProb.Equiv (QProb.scale (k+l) p) (QProb.add (QProb.scale k p) (QProb.scale l p)) := by
        simp only [QProb.Equiv,QProb.scale,QProb.add,Nat.add_mul]
        ac_rfl
      exact distrib _ _ _)) ?_
    have coefficient : N*I*(n+1)+N*I = 2*N*N*(n+2) := by
      calc
        _ = (N*I)*((n+1)+1) := by simp only [Nat.mul_add,Nat.mul_one]
        _ = _ := by change N*(2*N)*(n+2) = 2*N*N*(n+2); ac_rfl
    rw [coefficient]
    exact QProb.equiv_refl _
  have final := equiv_trans (add_congr (qreal_equiv quadratic) linear)
    (equiv_trans (qreal_add _ _) (qreal_equiv combined))
  exact le_trans base ((le_congr (equiv_refl _) final).mp joined)

private theorem listSum_constant (xs : List A) (v : ConstructiveReal) :
    Equiv (listSum (xs.map (fun _ => v))) (scaleNat xs.length v) := by
  induction xs with
  | nil => exact equiv_refl _
  | cons _ rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (add_comm _ _)

private theorem listSum_one_at {A : Type u} [DecidableEq A] (row : A) (regular special : ConstructiveReal)
    (xs : List A) (distinct : xs.Nodup) (inGrid : row ∈ xs) :
    Equiv (listSum (xs.map (fun z => if z = row then special else regular)))
      (add (scaleNat (xs.length-1) regular) special) := by
  induction xs with
  | nil => cases inGrid
  | cons head rest ih =>
    have nodup := List.nodup_cons.mp distinct
    by_cases same : head = row
    · subst head
      have off : ∀ z ∈ rest, z ≠ row := fun z listed eq => nodup.1 (eq ▸ listed)
      simp only [List.map_cons,List.length_cons,Nat.add_sub_cancel,if_true,listSum]
      refine equiv_trans (add_congr (equiv_refl _) (equiv_trans
        (listSum_map_congr rest _ _ (fun z listed => by rw [if_neg (off z listed)]; exact equiv_refl _))
        (listSum_constant rest regular))) (add_comm _ _)
    · have elsewhere := (List.mem_cons.mp inGrid).resolve_left (Ne.symm same)
      have positive : 0 < rest.length := List.length_pos_of_mem elsewhere
      simp only [List.map_cons,List.length_cons,Nat.add_sub_cancel,if_neg same,listSum]
      have size : rest.length-1+1 = rest.length := by omega
      refine equiv_trans (add_congr (equiv_refl _) (ih nodup.2 elsewhere)) ?_
      refine equiv_trans (equiv_symm (add_assoc _ _ _)) (add_congr ?_ (equiv_refl _))
      refine equiv_trans (add_comm _ _) ?_
      conv => rhs; rw [← size]
      exact equiv_refl _

/-- The actual entropy of the one-flip seed depends only on the accepted
rate and the code size. The favoured label and the flipped coordinate
select a realization of the same entropy profile. -/
theorem oneFlipWitness_cost_center (a : QProb) (live : 0 < a.num) (unit : QProb.LE a QProb.one)
    (first second : Word n) (inFirst : first ∈ code.grid.cells) (inSecond : second ∈ code.grid.cells)
    (i j : Fin n) :
    Equiv (code.oneFlipWitness first a live unit inFirst i).cost.interpret
      (code.oneFlipWitness second a live unit inSecond j).cost.interpret := by
  let N := code.grid.cells.length
  let light := rationalEntropyTerm (⟨a.num,N*a.den,Nat.mul_pos code.positive a.den_pos⟩ : QProb)
  let heavy := rationalEntropyTerm (⟨N*(a.den-a.num)+a.num,N*a.den,Nat.mul_pos code.positive a.den_pos⟩ : QProb)
  have read (x : Word n) (inX : x ∈ code.grid.cells) (pivot : Fin n) :
      Equiv (code.oneFlipWitness x a live unit inX pivot).cost.interpret
        (add (scaleNat (N-1) light) heavy) := by
    have form := ExactLog.interpret_congr (code.oneFlipWitness_cost x a live unit inX pivot)
    have terms := ExactLog.interpret_listSum (code.grid.cells.map (fun z => entropyTerm (code.oneFlipSeedMass x a z)))
    rw [List.map_map] at terms
    have cell (z : Word n) : Equiv (rationalEntropyTerm (code.oneFlipSeedMass x a z))
        (if z = x then heavy else light) := by
      by_cases same : z = x
      · subst z
        rw [if_pos rfl,code.oneFlipSeedMass_favoured]
        exact equiv_refl _
      · rw [if_neg same,code.oneFlipSeedMass_other x a z same]
        exact equiv_refl _
    exact equiv_trans form (equiv_trans terms (equiv_trans
      (listSum_map_congr code.grid.cells _ _ (fun z _ => cell z))
      (listSum_one_at x light heavy code.grid.cells code.grid.distinct inX)))
  exact equiv_trans (read first inFirst i) (equiv_symm (read second inSecond j))

/-- The concentrated reference entropy is exactly the entropy of an
actual rational one-flip sampler at the proposal's measured rate.
Every declared choice of centre and pivot gives this same entropy. -/
theorem concentratedRejectionEntropy_oneFlip (accepted : 0 < (model.proposal.probVal code.accept).num)
    (favoured : Word n) (listed : favoured ∈ code.grid.cells) (pivot : Fin n) :
    let a := model.proposal.probVal code.accept
    let unit := model.proposal.probVal_le_one code.accept
    Equiv (code.concentratedRejectionEntropy model)
      ((code.oneFlipWitness favoured a accepted unit listed pivot).cost).interpret := by
  intro a unit
  let b := code.baseline model
  let r := code.rejection model
  let N := code.grid.cells.length
  have split : a.num+r.num = a.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have delta : a.den-a.num = r.num := by omega
  have high : QProb.Equiv (code.oneFlipSeedMass favoured a favoured) (QProb.add b r) := by
    rw [code.oneFlipSeedMass_favoured]
    change (N*(a.den-a.num)+a.num)*((a.den*N)*a.den) =
      (a.num*a.den+r.num*(a.den*N))*(N*a.den)
    rw [delta]
    simp only [Nat.add_mul]
    ac_rfl
  have low (z : Word n) (apart : z ≠ favoured) : QProb.Equiv (code.oneFlipSeedMass favoured a z) b := by
    rw [code.oneFlipSeedMass_other favoured a z apart]
    change a.num*(a.den*N) = a.num*(N*a.den)
    ac_rfl
  have read := ExactLog.interpret_congr (code.oneFlipWitness_cost favoured a accepted unit listed pivot)
  have terms := ExactLog.interpret_listSum (code.grid.cells.map (fun z => entropyTerm (code.oneFlipSeedMass favoured a z)))
  rw [List.map_map] at terms
  have cell (z : Word n) : Equiv (rationalEntropyTerm (code.oneFlipSeedMass favoured a z))
      (if z = favoured then rationalEntropyTerm (QProb.add b r) else rationalEntropyTerm b) := by
    by_cases same : z = favoured
    · subst z
      simp only [if_true]
      exact rationalEntropyTerm_congr high
    · simp only [if_neg same]
      exact rationalEntropyTerm_congr (low z same)
  exact equiv_symm (equiv_trans read (equiv_trans terms (equiv_trans
    (listSum_map_congr code.grid.cells _ _ (fun z _ => cell z))
    (listSum_one_at favoured (rationalEntropyTerm b) (rationalEntropyTerm (QProb.add b r)) code.grid.cells code.grid.distinct listed))))

/-- The bit coefficient of the conservative entropy comparison.
Converting the natural estimate to bits uses `1 / ln 2 ≤ 3`. -/
def ledgerTransferConstant : Nat := 6*code.grid.cells.length*code.grid.cells.length*(n+2)

private theorem rejectionLedger_bits_error {threshold : QProb} (fit : code.Feasible model threshold)
    (small : QProb.LE (QProb.scale (2*code.grid.cells.length*(n+1)) (code.rejection model)) QProb.one) :
    let ledger := (code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)
    LE (sub ledger.interpret (code.modalEntropy model).interpret)
      (qreal (QProb.scale code.ledgerTransferConstant (QProb.mul (code.rejection model) (code.transfer model)))) := by
  intro ledger
  let d := code.rejection model
  let T := code.transfer model
  let N := code.grid.cells.length
  let c := RationalLogSecant.limit
  let bits := sub ledger.interpret (code.modalEntropy model).interpret
  let error := QProb.scale (2*N*N*(n+2)) (QProb.mul d T)
  have natural := code.rejectionLedger_modal_entropy_error_linear model fit small
  have realC : LE zero c := le_trans (qreal_le (QProb.zero_le QProb.one)) RationalLogSecant.one_le_limit
  have applyC := mul_le_mul_nonnegative realC natural
  have natRead : Equiv (sub (nats ledger) (nats (code.modalEntropy model))) (mul bits lnTwo) :=
    equiv_symm (sub_mul _ _ _)
  have cancel : Equiv (mul c (sub (nats ledger) (nats (code.modalEntropy model)))) bits := by
    refine equiv_trans (mul_congr (equiv_refl _) natRead) ?_
    refine equiv_trans (mul_congr (equiv_refl _) (mul_comm bits lnTwo)) ?_
    exact equiv_trans (equiv_symm (mul_assoc _ _ _))
      (equiv_trans (mul_congr coefficient_mul_lnTwo (equiv_refl _)) (one_mul _))
  have cap := mul_le_mul_nonnegative_right (qreal_le (QProb.zero_le error)) RationalLogSecant.limit_le_three
  have bound : Equiv (mul (qreal (QProb.ofNat 3)) (qreal error))
      (qreal (QProb.scale code.ledgerTransferConstant (QProb.mul d T))) := by
    refine equiv_trans (qreal_mul _ _) (qreal_equiv ?_)
    change QProb.Equiv (QProb.mul (QProb.ofNat 3) (QProb.scale (2*N*N*(n+2)) (QProb.mul d T)))
      (QProb.scale (6*N*N*(n+2)) (QProb.mul d T))
    simp only [show 6 = 3*2 from rfl,QProb.Equiv,QProb.mul,QProb.scale,QProb.ofNat,Nat.one_mul]
    ac_rfl
  exact le_trans ((le_congr cancel (equiv_refl _)).mp applyC) ((le_congr (equiv_refl _) bound).mp cap)

/-- A proposal competitive with the one-flip sampler at the same
actual rate must pay both the lost seed information and the spread of
rejection out of the accepted transfers. The bound preserves the
exact one-flip entropy, so there is no fixed absolute Taylor error. -/
theorem competitive_rejection_charge {threshold : QProb} (fit : code.Feasible model threshold)
    (positive : 0 < (code.rejection model).num)
    (small : QProb.LE (QProb.scale (2*code.grid.cells.length*(n+1)) (code.rejection model)) QProb.one)
    (favoured : Word n) (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (competitive : ExactLog.LE model.cost
      (code.oneFlipWitness favoured (model.proposal.probVal code.accept) fit.supported
        (model.proposal.probVal_le_one code.accept) listed pivot).cost) :
    LE (add (qreal (code.outsideMass model))
        (listSum (code.grid.cells.map (code.rejectionSpreadPenalty model positive))))
      (qreal (QProb.scale code.ledgerTransferConstant (QProb.mul (code.rejection model) (code.transfer model)))) := by
  let A := qreal (code.outsideMass model)
  let modal := (code.modalEntropy model).interpret
  let E := code.concentratedRejectionEntropy model
  let P := listSum (code.grid.cells.map (code.rejectionSpreadPenalty model positive))
  let B := ((code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)).interpret
  have seed : LE (add modal A) model.cost.interpret :=
    (le_congr (equiv_refl _) (equiv_symm
      (equiv_trans (ExactLog.interpret_congr (code.modal_entropy_chain model)) (ExactLog.interpret_add _ _)))).mp
      (add_le_add (le_refl modal) (code.outsideMass_le_modalLoss model))
  have beat : LE model.cost.interpret E := (le_congr (equiv_refl _)
    (equiv_symm (code.concentratedRejectionEntropy_oneFlip model fit.supported favoured listed pivot))).mp
      (ExactLog.interpret_mono competitive)
  have compare : LE (add (add modal A) P) B :=
    le_trans (add_le_add (le_trans seed beat) (le_refl P))
      (code.exact_rejection_concentration model fit positive)
  have merged : Equiv (sub (add (add modal A) P) modal) (add A P) :=
    equiv_trans (add_congr (add_assoc _ _ _) (equiv_refl _)) (add_sub_cancel _ _)
  have slack : LE (add A P) (sub B modal) :=
    (le_congr merged (equiv_refl _)).mp (add_le_add compare (le_refl (neg modal)))
  exact le_trans slack (code.rejectionLedger_bits_error model fit small)

private theorem absorb_transfer_charge (A P K u : ConstructiveReal)
    (live : LE zero A) (small : LE u (qreal half))
    (charge : LE (add A P) (mul u (add A K))) :
    LE (add (mul (qreal half) A) P) (mul u K) := by
  have order := mul_le_mul_nonnegative_right live small
  have enlarge : LE (mul u (add A K)) (add (mul (qreal half) A) (mul u K)) :=
    (le_congr (mul_add _ _ _) (equiv_refl _)).mpr (add_le_add order (le_refl _))
  have shifted := add_le_add (le_trans charge enlarge) (le_refl (neg (mul (qreal half) A)))
  let Expr := RationalPolynomial.Expression 3
  let X : Expr := .coordinate 0
  let Y : Expr := .coordinate 1
  let H : Expr := .mul (.constant ⟨1,2,by decide⟩) X
  have lhs : Equiv (sub (add A P) (mul (qreal half) A)) (add (mul (qreal half) A) P) :=
    RationalPolynomial.Expression.equalityCheck_sound_real (.sub (.add X Y) H) (.add H Y)
      (by decide +kernel) (fun i => match i.val with | 0 => A | 1 => P | _ => mul u K)
  have rhs : Equiv (sub (add (mul (qreal half) A) (mul u K)) (mul (qreal half) A)) (mul u K) :=
    add_sub_cancel _ _
  exact (le_congr lhs rhs).mp shifted

/-- A common rational radius for dominance, the log comparison and
absorption of nondominant transfers. Its constants depend on the
word width and code size, never on a seed's smallest mass. -/
def distanceConcentrationRadius : QProb :=
  let N := code.grid.cells.length
  ⟨1,60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1,Nat.zero_lt_succ _⟩

private theorem scale_le_one_of_radius (budget : QProb) (factor : Nat)
    (near : QProb.LE (code.rejection model) budget) (single : budget.num = 1) (within : factor ≤ budget.den) :
    QProb.LE (QProb.scale factor (code.rejection model)) QProb.one := by
  let d := code.rejection model
  change d.num*budget.den ≤ budget.num*d.den at near
  rw [single,Nat.one_mul] at near
  have bound := Nat.le_trans (Nat.mul_le_mul_left d.num within) near
  change (factor*d.num)*1 ≤ 1*d.den
  simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm] using bound

private theorem scale_factor_mono (d : QProb) {a b : Nat} (ordered : a ≤ b) :
    QProb.LE (QProb.scale a d) (QProb.scale b d) :=
  QProb.le_of_same_den rfl (Nat.mul_le_mul_right d.num ordered)

/-- At every distance `k+1`, a protocol competitive with the exact
one-flip cost must concentrate its rejection. Nondominant seed weight
and the rejection spread have a joint bound of order `k+2`.
Equivalently, the mass outside a maximal rejected fibre is of order
`k+1`, after dividing by positive actual rejection. -/
theorem competitive_distance_concentration {threshold : QProb} (fit : code.Feasible model threshold)
    (k : Nat) (separated : Distance.SeparatedAt code (k+1))
    (near : QProb.LE (code.rejection model) code.distanceConcentrationRadius)
    (rejected : 0 < (code.rejection model).num)
    (favoured : Word n) (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (competitive : ExactLog.LE model.cost
      (code.oneFlipWitness favoured (model.proposal.probVal code.accept) fit.supported
        (model.proposal.probVal_le_one code.accept) listed pivot).cost)
    (peak : QProb) (maximum : ∀ w ∈ code.grid.cells, QProb.LE (code.rejectionAt model w) peak) :
    let N := code.grid.cells.length
    let d := code.rejection model
    let K := QProb.mul (QProb.scale N (Distance.oddsPower (QProb.scale (8*N) d) k)) d
    LE (add (mul (qreal half) (qreal (code.outsideMass model)))
        (mul (mul (qreal d) (sub (qreal d) (qreal peak))) (qreal half)))
      (qreal (QProb.mul (QProb.scale code.ledgerTransferConstant d) K)) := by
  intro N d K
  let f : QProb := ⟨1,4*N,Nat.mul_pos (by decide) code.positive⟩
  let cap := QProb.div d f Nat.zero_lt_one
  let u := QProb.scale code.ledgerTransferConstant d
  let W := code.oneFlipWitness favoured (model.proposal.probVal code.accept) fit.supported
    (model.proposal.probVal_le_one code.accept) listed pivot
  have cost : ExactLog.LE model.cost code.logSize :=
    ExactLog.le_trans competitive (W.seed.entropy_le_log_card W.grid W.support code.positive)
  have oldNear : QProb.LE d code.quadraticRejectionRadius := by
    apply QProb.le_trans near
    change 1*(60*N*N*(n+2)) ≤ 1*(60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1)
    omega
  have raw := code.quadraticDominant_geometry model fit cost oldNear
  have capShape : QProb.Equiv cap (QProb.scale (4*N) d) := by
    simp only [cap,f,QProb.Equiv,QProb.div,QProb.scale,Nat.mul_one]
    ac_rfl
  have budget8 := code.scale_le_one_of_radius model code.distanceConcentrationRadius (8*N*(n+2)) near rfl
    (by change 8*N*(n+2) ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1; omega)
  have budgetU := code.scale_le_one_of_radius model code.distanceConcentrationRadius (2*code.ledgerTransferConstant) near rfl
    (by change 2*code.ledgerTransferConstant ≤ 60*N*N*(n+2)+2*code.ledgerTransferConstant+8*N*(n+2)+1; omega)
  have factors : 2*N*(n+1) ≤ 8*N*(n+2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right N (by decide)) (Nat.le_succ _)
  have budget : QProb.LE (QProb.scale (2*N*(n+1)) d) QProb.one :=
    QProb.le_trans (scale_factor_mono d factors) budget8
  have smallU : QProb.LE u half := by
    change (code.ledgerTransferConstant*d.num)*2 ≤ 1*d.den
    simpa only [QProb.LE,QProb.one,QProb.scale,Nat.mul_one,Nat.one_mul,
      Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using budgetU
  have halfCap : QProb.LE (QProb.scale n cap) half := by
    have factors : 8*N*n ≤ 8*N*(n+2) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have reduced : QProb.LE (QProb.scale (8*N*n) d) QProb.one :=
      QProb.le_trans (scale_factor_mono d factors) budget8
    apply QProb.le_congr (QProb.scale_congr n (QProb.equiv_symm capShape)) (QProb.equiv_refl _)
    change (n*(4*N*d.num))*2 ≤ 1*d.den
    calc
      _ = ((2*4)*N*n)*d.num := by ac_rfl
      _ ≤ _ := by simpa only [QProb.LE,QProb.one,QProb.scale,Nat.mul_one] using reduced
  have capDouble : QProb.Equiv (QProb.scale 2 cap) (QProb.scale (8*N) d) := by
    refine QProb.equiv_trans (QProb.scale_congr 2 capShape) ?_
    simp only [QProb.Equiv,QProb.scale]
    change (2*((4*N)*d.num))*d.den = (((2*4)*N)*d.num)*d.den
    ac_rfl
  have halfUnit : QProb.LE (QProb.scale 2 cap) QProb.one := by
    have f : 8*N ≤ 8*N*(n+2) := Nat.le_mul_of_pos_right _ (by omega)
    exact QProb.le_congr (QProb.equiv_symm capDouble) (QProb.equiv_refl _)
      (QProb.le_trans (scale_factor_mono d f) budget8)
  have transfer := Distance.transfer_le_of_dominant_distance model code k separated f Nat.zero_lt_one raw.1 raw.2.1 halfCap halfUnit
  have powers {a b : QProb} (same : QProb.Equiv a b) (j : Nat) :
      QProb.Equiv (Distance.oddsPower a j) (Distance.oddsPower b j) := by
    induction j with
    | zero => exact QProb.equiv_refl _
    | succ k ih => exact QProb.mul_congr same ih
  have transferK : QProb.LE (code.transfer model) (QProb.add (code.outsideMass model) K) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_refl _)
      (QProb.mul_congr (QProb.scale_congr N (powers capDouble k)) (QProb.equiv_refl _))) transfer
  have charge := code.competitive_rejection_charge model fit rejected budget favoured listed pivot competitive
  have scaled : QProb.Equiv (QProb.scale code.ledgerTransferConstant (QProb.mul d (code.transfer model)))
      (QProb.mul u (code.transfer model)) := by
    simp only [u,QProb.Equiv,QProb.scale,QProb.mul]
    ac_rfl
  have rhs : LE (qreal (QProb.scale code.ledgerTransferConstant (QProb.mul d (code.transfer model))))
      (mul (qreal u) (add (qreal (code.outsideMass model)) (qreal K))) := by
    have order := mul_le_mul_nonnegative (qreal_le (QProb.zero_le u)) (qreal_le transferK)
    have this := equiv_trans (qreal_equiv scaled) (equiv_symm (qreal_mul _ _))
    exact (le_congr (equiv_symm this) (mul_congr (equiv_refl _) (equiv_symm (qreal_add _ _)))).mp order
  have absorbed := absorb_transfer_charge _ _ _ _ (qreal_le (QProb.zero_le _)) (qreal_le smallU) (le_trans charge rhs)
  have penalty := code.rejectionSpreadPenalty_ge_outside model rejected peak maximum
  exact (le_congr (equiv_refl _) (qreal_mul _ _)).mp
    (le_trans (add_le_add (le_refl _) penalty) absorbed)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
