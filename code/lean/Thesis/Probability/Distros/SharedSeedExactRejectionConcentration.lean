import Thesis.Probability.Distros.SharedSeedTransferLedger
import Thesis.Probability.ConstructiveRealEntropyVectorConcavity

/-!
# Exact entropy charge for a spread-out rejection ledger

Under exact conditioned uniformity, the reference mass of each
accepted cell is the same. Add each cell's share of actual rejection
before moving any accepted transfers. The finite chord inequality
compares that reference entropy to putting all rejection in one cell.
The gap is independent of the order of the later transfer estimate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance exactRejectionWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

/-- Record accepted proposals at the output word. Each rejected
proposal is recorded at its seed's accepted modal readout. The
resulting rational law accounts for rejection exactly and has no
accepted transfers to undo. -/
def rejectionLedger : Distro (Word n) :=
  ⟨model.tagged.map (fun pair => if code.accept pair.2 then pair.2 else code.modal model pair.1)⟩

/-- The accounting law is supported on the code, including when some
raw modal words were replaced by the agreed accepted fallback. -/
theorem rejectionLedger_support : (code.rejectionLedger model).AlmostSurely (fun w => w ∈ code.grid.cells) := by
  intro atom listed _
  change atom ∈ model.tagged.atoms.map _ at listed
  obtain ⟨pair, _, same⟩ := List.mem_map.mp listed
  rw [← same]
  change (if code.accept pair.1.2 then pair.1.2 else code.modal model pair.1.1) ∈ code.grid.cells
  by_cases accept : code.accept pair.1.2 = true
  · rw [if_pos accept]
    exact (code.accepts_iff _).mp accept
  · rw [if_neg accept]
    exact code.modal_in model _

/-- The accounted mass of every accepted word is its actual
unconditional accepted mass plus its actual rejection fibre. -/
theorem rejectionLedger_pmf_actual (w : Word n) (listed : w ∈ code.grid.cells) :
    QProb.Equiv ((code.rejectionLedger model).pmf w)
      (QProb.add (model.proposal.probVal (singletonEvent w)) (code.rejectionAt model w)) := by
  let R := model.tagged
  let report := fun pair : Z × Word n => if code.accept pair.2 then pair.2 else code.modal model pair.1
  let accepted := fun pair : Z × Word n => singletonEvent w pair.2
  let rejected := fibreEvent (fun pair : Z × Word n => code.modal model pair.1)
    (fun pair => !code.accept pair.2) w
  have membership : ∀ pair, accepted pair = true → code.accept pair.2 = true := by
    intro pair found
    change decide (pair.2 = w) = true at found
    rw [of_decide_eq_true found]
    exact (code.accepts_iff w).mpr listed
  have separate : disjoint accepted rejected := by
    intro pair first second
    have accept := membership pair first
    have bad : (!code.accept pair.2) = true := (Bool.and_eq_true_iff.mp second).2
    rw [accept] at bad
    cases bad
  have read : (fun pair => singletonEvent w (report pair)) = union accepted rejected := by
    funext pair
    cases yes : code.accept pair.2
    · have off : accepted pair = false := by
        cases selected : accepted pair
        · rfl
        · exact Bool.noConfusion (yes.symm.trans (membership pair selected))
      simp only [report,yes,Bool.false_eq_true,if_false,rejected,fibreEvent,Bool.not_false,Bool.and_true,union,off,Bool.false_or,singletonEvent]
    · simp only [report,yes,if_true,rejected,fibreEvent,Bool.not_true,Bool.and_false,union,Bool.or_false,accepted]
  have observed := model.tagged_output (singletonEvent w)
  have readLaw := R.map_probVal report (singletonEvent w)
  rw [read] at readLaw
  exact QProb.equiv_trans readLaw (QProb.equiv_trans (R.probVal_union_disjoint accepted rejected separate)
    (QProb.add_congr observed (QProb.equiv_refl _)))

/-- Exact uniformity specializes every retained singleton in the
rejection ledger to the same mass. The rejection fibres themselves
still come from the supplied protocol. -/
theorem rejectionLedger_pmf {threshold : QProb} (fit : code.Feasible model threshold)
    (w : Word n) (listed : w ∈ code.grid.cells) :
    QProb.Equiv ((code.rejectionLedger model).pmf w)
      (QProb.add (code.baseline model) (code.rejectionAt model w)) :=
  QProb.equiv_trans (code.rejectionLedger_pmf_actual model w listed)
    (QProb.add_congr (code.proposal_accepted_mass model fit w listed) (QProb.equiv_refl _))

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem qreal_le {a b : QProb} (ordered : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr ordered)

private theorem qreal_eq {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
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

private theorem qreal_sum (xs : List A) (f : A → QProb) :
    Equiv (listSum (xs.map (fun x => qreal (f x)))) (qreal (QProb.listSum (xs.map f))) := by
  induction xs with
  | nil => exact equiv_refl _
  | cons z rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (qreal_add _ _)

private theorem rejection_fibre_le (w : Word n) :
    QProb.LE (code.rejectionAt model w) (code.rejection model) :=
  QProb.le_congr (QProb.equiv_refl _) (model.tagged_output (complement code.accept))
    (model.tagged.probVal_mono _ _ (fun _ found => (Bool.and_eq_true_iff.mp found).2))

private theorem base_plus_rejection_le :
    QProb.LE (QProb.add (code.baseline model) (code.rejection model)) QProb.one := by
  let a := model.proposal.probVal code.accept
  let r := code.rejection model
  have split : a.num+r.num = a.den :=
    (eventMass_add_complement model.proposal.atoms code.accept).trans model.proposal.total_mass
  have sum : QProb.Equiv (QProb.add a r) QProb.one := by
    change (a.num*a.den+r.num*a.den)*1 = 1*(a.den*a.den)
    rw [← Nat.add_mul,split,Nat.mul_one,Nat.one_mul]
  have base : QProb.LE (code.baseline model) a := by
    change a.num*a.den ≤ a.num*(a.den*code.grid.cells.length)
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ code.positive)
  exact QProb.le_congr (QProb.equiv_refl _) sum (QProb.add_le_add base (QProb.le_refl _))

/-- The probability of a cell's rejection fibre divided by actual
rejection. This quotient is used only when the total event is supported. -/
def rejectionShare (positive : 0 < (code.rejection model).num) (w : Word n) : QProb :=
  QProb.div (code.rejectionAt model w) (code.rejection model) positive

private theorem rejectionShare_bounded (positive : 0 < (code.rejection model).num) (w : Word n) :
    QProb.LE (rejectionShare code model positive w) QProb.one :=
  QProb.div_le_one_of_le _ _ positive (rejection_fibre_le code model w)

private theorem rejectionShare_normalized (positive : 0 < (code.rejection model).num) :
    QProb.Equiv (QProb.listSum (code.grid.cells.map (rejectionShare code model positive))) QProb.one := by
  have split := QProb.div_listSum_same_denominator
    (code.grid.cells.map (code.rejectionAt model)) (code.rejection model) positive
  rw [List.map_map] at split
  refine QProb.equiv_trans (QProb.equiv_symm split) ?_
  exact QProb.equiv_trans (QProb.div_congr (code.rejectionAt_sum model) (QProb.equiv_refl _) positive positive)
    (QProb.div_self _ positive)

private theorem entropyChord_translation (x y t : ConstructiveReal) :
    Equiv (entropyChordPoint x (add x y) t) (add x (mul t y)) := by
  let Expr := RationalPolynomial.Expression 3
  let X : Expr := .coordinate 0
  let Y : Expr := .coordinate 1
  let T : Expr := .coordinate 2
  exact RationalPolynomial.Expression.equalityCheck_sound_real
    (.add (.mul (.sub (.constant ⟨1,1,by decide⟩) T) X) (.mul T (.add X Y))) (.add X (.mul T Y))
    (by decide +kernel) (fun i => match i.val with | 0 => x | 1 => y | _ => t)

/-- The normalized rejection ledger enters the exact chord from the
uniform accepted cell to that same cell plus total rejection. -/
theorem rejectionChord_point (positive : 0 < (code.rejection model).num) (w : Word n) :
    Equiv
      (entropyChordPoint (qreal (code.baseline model))
        (qreal (QProb.add (code.baseline model) (code.rejection model)))
        (qreal (rejectionShare code model positive w)))
      (qreal (QProb.add (code.baseline model) (code.rejectionAt model w))) := by
  let b := code.baseline model
  let r := code.rejection model
  let t := qreal (rejectionShare code model positive w)
  let a := code.rejectionAt model w
  have product := QProb.equiv_trans (QProb.mul_comm _ _) (QProb.mul_div_cancel a r positive)
  have intoChord : Equiv (entropyChordPoint (qreal b) (qreal (QProb.add b r)) t)
      (entropyChordPoint (qreal b) (add (qreal b) (qreal r)) t) :=
    add_congr (equiv_refl _) (mul_congr (equiv_refl _) (equiv_symm (qreal_add b r)))
  exact equiv_trans intoChord (equiv_trans (entropyChord_translation (qreal b) (qreal r) t)
    (equiv_trans (add_congr (equiv_refl _) (equiv_trans (qreal_mul _ _) (qreal_eq product))) (qreal_add _ _)))

/-- Per-cell entropy penalty for splitting the rejected mass. It is
zero when the cell receives none or all of it. -/
def rejectionSpreadPenalty (positive : 0 < (code.rejection model).num) (w : Word n) : ConstructiveReal :=
  let t := qreal (rejectionShare code model positive w)
  let r := qreal (code.rejection model)
  mul (mul (sub one t) t) (mul (mul r r) (qreal ⟨1,2,by decide⟩))

/-- Entropy of the all-rejection-in-one-cell profile at the exact
acceptance of the proposal. Which cell is chosen does not affect it. -/
def concentratedRejectionEntropy : ConstructiveReal :=
  let b := code.baseline model
  add (scaleNat (code.grid.cells.length-1) (rationalEntropyTerm b))
    (rationalEntropyTerm (QProb.add b (code.rejection model)))


set_option maxHeartbeats 950000 in
/-- Quantitative comparison before accepted transfers. Each side
uses the actual proposal's acceptance and rejection, and the error is
an exact nonnegative sum of per-cell rejection-spreading penalties. -/
private theorem rejection_mass_sum_concentration (accepted : 0 < (model.proposal.probVal code.accept).num)
    (positive : 0 < (code.rejection model).num) :
    LE (add (code.concentratedRejectionEntropy model)
        (listSum (code.grid.cells.map (code.rejectionSpreadPenalty model positive))))
      (listSum (code.grid.cells.map (fun w => rationalEntropyTerm
        (QProb.add (code.baseline model) (code.rejectionAt model w))))) := by
  let b := code.baseline model
  let r := code.rejection model
  let penalty := code.rejectionSpreadPenalty model positive
  let top := QProb.add b r
  let lower : PositiveRatio := ⟨b.num,b.den,accepted,b.den_pos⟩
  let x := qreal b
  let y := qreal top
  let weight := fun w => UnitIntervalValue.ofQProb (rejectionShare code model positive w)
    (num_le_den (rejectionShare_bounded code model positive w))
  let accounted := fun w => QProb.add b (code.rejectionAt model w)
  have bottom (w : Word n) : LE x (qreal (accounted w)) :=
    qreal_le (QProb.le_add_left _ _)
  have ceiling (w : Word n) : LE (qreal (accounted w)) y :=
    qreal_le (QProb.add_le_add (QProb.le_refl _) (rejection_fibre_le code model w))
  have topUnit : LE y one := qreal_le (base_plus_rejection_le code model)
  have xy : LE x y := qreal_le (QProb.le_add_left _ _)
  have domainX : entropyPositiveDomain lower x := ⟨le_refl _,le_trans xy topUnit⟩
  have domainY : entropyPositiveDomain lower y := ⟨xy,topUnit⟩
  have norm := equiv_trans (qreal_sum code.grid.cells (rejectionShare code model positive))
    (qreal_eq (rejectionShare_normalized code model positive))
  have above (w : Word n) : LE x (entropyChordPoint x y (weight w).value) :=
    (le_congr (equiv_refl _) (rejectionChord_point code model positive w)).mpr (bottom w)
  have below (w : Word n) : LE (entropyChordPoint x y (weight w).value) y :=
    (le_congr (rejectionChord_point code model positive w) (equiv_refl _)).mpr (ceiling w)
  have bound := entropy_uniform_rejection_concentration code.grid.cells code.positive weight x y lower
    domainX domainY norm above below
  have endpointGap : Equiv (sub y x) (qreal r) :=
    equiv_trans (add_congr (equiv_symm (qreal_add b r)) (equiv_refl _)) (add_sub_cancel _ _)
  have sameGap (w : Word n) : Equiv
      (mul (mul (sub one (weight w).value) (weight w).value)
        (mul (mul (sub y x) (sub y x)) (qreal ⟨1,2,by decide⟩)))
      (penalty w) :=
    mul_congr (equiv_refl _) (mul_congr (mul_congr endpointGap endpointGap) (equiv_refl _))
  have targetSide := add_congr (add_congr
    (scaleNat_congr (realEntropyTerm_ofQProb b (entropyPositiveNonnegative lower x domainX) domainX.2)
      (code.grid.cells.length-1))
    (realEntropyTerm_ofQProb top (entropyPositiveNonnegative lower y domainY) domainY.2))
    (listSum_map_congr code.grid.cells _ _ (fun w _ => sameGap w))
  let middle := fun w => entropyChordPoint x y (weight w).value
  let domainM (w : Word n) : entropyPositiveDomain lower (middle w) :=
    ⟨above w,le_trans (below w) topUnit⟩
  let midScore := fun w => (middle w).realEntropyTerm
    (entropyPositiveNonnegative lower (middle w) (domainM w)) (domainM w).2
  have resultSide : Equiv (listSum (code.grid.cells.map midScore))
      (listSum (code.grid.cells.map (fun w => rationalEntropyTerm (accounted w)))) := by
    apply listSum_map_congr
    intro w _
    have unit : QProb.LE (accounted w) QProb.one :=
      QProb.le_trans (QProb.add_le_add (QProb.le_refl _) (rejection_fibre_le code model w))
        (base_plus_rejection_le code model)
    let pp := UnitIntervalValue.ofQProb (accounted w) (num_le_den unit)
    have agree : Equiv (middle w) pp.value := rejectionChord_point code model positive w
    have same := realEntropyTerm_congr agree (entropyPositiveNonnegative lower (middle w) (domainM w))
      pp.nonnegative (domainM w).2 pp.bounded
    exact equiv_trans same (UnitIntervalValue.entropy_ofQProb (accounted w) (num_le_den unit))
  change LE _ (listSum (code.grid.cells.map midScore)) at bound
  exact (le_congr targetSide resultSide).mp bound


/-- Exact, support-aware entropy comparison for the actual accounting
law. The added penalty is the finite sum of per-cell chord gaps;
this keeps the cost of dispersed rejection visible at any order. -/
theorem exact_rejection_concentration {threshold : QProb} (fit : code.Feasible model threshold)
    (positive : 0 < (code.rejection model).num) :
    LE (add (code.concentratedRejectionEntropy model)
        (listSum (code.grid.cells.map (code.rejectionSpreadPenalty model positive))))
      ((code.rejectionLedger model).entropy code.grid (code.rejectionLedger_support model)).interpret := by
  let ledger := code.rejectionLedger model
  have bound := rejection_mass_sum_concentration code model fit.supported positive
  have same := listSum_map_congr code.grid.cells
    (fun w => rationalEntropyTerm (QProb.add (code.baseline model) (code.rejectionAt model w)))
    (fun w => rationalEntropyTerm (ledger.pmf w))
    (fun w listed => rationalEntropyTerm_congr (QProb.equiv_symm (code.rejectionLedger_pmf model fit w listed)))
  have read := ExactLog.interpret_listSum (code.grid.cells.map (fun w => entropyTerm (ledger.pmf w)))
  rw [List.map_map] at read
  exact (le_congr (equiv_refl _) (equiv_trans same (equiv_symm read))).mp bound

set_option maxHeartbeats 850000 in
/-- If `peak` is an upper bound on the rejection in each cell, the
spread penalty is at least half the total rejection times the mass
outside that peak. This formulation retains a certificate if there
are several maximizing cells. -/
theorem rejectionSpreadPenalty_ge_outside (positive : 0 < (code.rejection model).num)
    (peak : QProb) (maximum : ∀ w ∈ code.grid.cells, QProb.LE (code.rejectionAt model w) peak) :
    let r := qreal (code.rejection model)
    LE (mul (mul r (sub r (qreal peak))) (qreal ⟨1,2,by decide⟩))
      (listSum (code.grid.cells.map (code.rejectionSpreadPenalty model positive))) := by
  intro r
  let t := fun w => qreal (rejectionShare code model positive w)
  let peakShare := QProb.div peak (code.rejection model) positive
  let top := qreal peakShare
  let halfReal := qreal ⟨1,2,by decide⟩
  let coefficient := mul (mul r r) halfReal
  let lower := mul (sub one top) coefficient
  have within (w : Word n) (listed : w ∈ code.grid.cells) : LE (t w) top := by
    apply qreal_le
    let a := code.rejectionAt model w
    let rejected := code.rejection model
    have order : a.num*peak.den ≤ peak.num*a.den := maximum w listed
    change (a.num*rejected.den)*(peak.den*rejected.num)
      ≤ (peak.num*rejected.den)*(a.den*rejected.num)
    calc
      _ = (a.num*peak.den)*(rejected.den*rejected.num) := by ac_rfl
      _ ≤ (peak.num*a.den)*(rejected.den*rejected.num) := Nat.mul_le_mul_right _ order
      _ = _ := by ac_rfl
  have norm := equiv_trans (qreal_sum code.grid.cells (rejectionShare code model positive))
    (qreal_eq (rejectionShare_normalized code model positive))
  have squareNonneg := mul_nonnegative (qreal_le (QProb.zero_le (code.rejection model)))
    (qreal_le (QProb.zero_le (code.rejection model)))
  have coefNonneg := mul_nonnegative squareNonneg (qreal_le (QProb.zero_le (⟨1,2,by decide⟩ : QProb)))
  have compare : LE (listSum (code.grid.cells.map (fun w => mul (t w) lower)))
      (listSum (code.grid.cells.map (code.rejectionSpreadPenalty model positive))) := by
    apply listSum_map_mono
    intro w listed
    have comp : LE (sub one top) (sub one (t w)) :=
      add_le_add (le_refl one) ((neg_le_neg_iff (t w) top).mpr (within w listed))
    have weightNonnegative : LE zero (t w) := qreal_le (QProb.zero_le (rejectionShare code model positive w))
    have term := mul_le_mul_nonnegative_right coefNonneg (mul_le_mul_nonnegative_right weightNonnegative comp)
    have rearrange : Equiv (mul (t w) lower) (mul (mul (sub one top) (t w)) coefficient) :=
      equiv_trans (equiv_symm (mul_assoc (t w) (sub one top) coefficient))
        (mul_congr (mul_comm (t w) (sub one top)) (equiv_refl _))
    exact (le_congr rearrange (equiv_refl _)).mpr term
  have factor := listSum_mul (code.grid.cells.map t) lower
  rw [List.map_map] at factor
  have summed := equiv_trans (equiv_symm factor) (equiv_trans (mul_congr norm (equiv_refl _)) (one_mul _))
  have rTop : Equiv (mul r top) (qreal peak) :=
    equiv_trans (qreal_mul _ _) (qreal_eq (QProb.mul_div_cancel peak (code.rejection model) positive))
  have shape : Equiv lower (mul (mul r (sub r (qreal peak))) halfReal) := by
    let Expr := RationalPolynomial.Expression 3
    let D : Expr := .coordinate 0
    let T : Expr := .coordinate 1
    let H : Expr := .coordinate 2
    have poly : Equiv lower (mul (mul r (sub r (mul r top))) halfReal) :=
      RationalPolynomial.Expression.equalityCheck_sound_real
        (.mul (.sub (.constant ⟨1,1,by decide⟩) T) (.mul (.mul D D) H))
        (.mul (.mul D (.sub D (.mul D T))) H) (by decide +kernel)
        (fun i => match i.val with | 0 => r | 1 => top | _ => halfReal)
    exact equiv_trans poly (mul_congr (mul_congr (equiv_refl _) (add_congr (equiv_refl _) (neg_congr rTop))) (equiv_refl _))
  exact (le_congr (equiv_trans summed shape) (equiv_refl _)).mp compare

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
