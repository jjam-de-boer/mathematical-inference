import Thesis.Probability.Distros.SharedSeedTargetConcentration
import Thesis.Probability.ConstructiveRealEntropyTaylor

/-!
# Rational concentration charge for a strict maximum

Positive target masses on the original denominator have a
strict gap of at least one ticket. The actual ledger still has
a rational gap when rejection is small. A natural log ratio
between two probability masses is at least their absolute gap,
so we can charge every off-centre fibre at the same rational rate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance offRejectionWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem leReal {p q : QProb} (below : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr below)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

/-- Rejection belonging to all fibres other than the proposed
centre. Each fibre appears once in the declared code grid. -/
def targetOffRejection {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n)
    (model : Protocol Z n) (center : Word n) : QProb :=
  QProb.listSum (code.grid.cells.map (fun w => if w = center then QProb.zero else code.rejectionAt model w))

/-- The off-centre total bounds every noncentral fibre, including
an empty fibre. -/
theorem target_rejectionAt_le_off {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n)
    (model : Protocol Z n) (center w : Word n) (inside : w ∈ code.grid.cells) (apart : w ≠ center) :
    QProb.LE (code.rejectionAt model w) (targetOffRejection code model center) := by
  let row := fun x => if x = center then QProb.zero else code.rejectionAt model x
  have found := QProb.le_listSum_of_mem (code.grid.cells.map row) (List.mem_map_of_mem inside)
  simpa only [row,if_neg apart] using (show QProb.LE (row w) (targetOffRejection code model center) from found)

set_option maxHeartbeats 1300000 in
/-- Each unit of rejection outside the unique heaviest cell costs
at least `1/(4D)` nats in the repaired ledger, for target denominator
D. This charge remains valid at actual rejection zero. -/
theorem target_rational_rejection_charge {Z : Type u} [DecidableEq Z] {n : Nat}
    (code : Code n) (model : Protocol Z n) (target : Distro (Word n))
    {threshold : QProb} (fit : code.TargetFeasible model target threshold)
    (targetSupport : target.AlmostSurely (fun w => w ∈ code.grid.cells))
    (positive : target.GridPositive code.grid) (center : Word n) (listed : center ∈ code.grid.cells)
    (heaviest : ∀ w ∈ code.grid.cells, w ≠ center → QProb.LT (target.pmf w) (target.pmf center)) (pivot : Fin n)
    (near : QProb.LE (code.rejection model) (targetConcentrationRadius target).toQProb) :
    let a := model.proposal.probVal code.accept
    let B := code.rejectionLedger model
    let ref := code.nonuniformOneFlip center a fit.supported (model.proposal.probVal_le_one code.accept)
      target targetSupport (positive center listed) listed pivot
    LE (mul (qreal (targetOffRejection code model center)) (qreal (targetConcentrationRadius target).toQProb))
      (sub (nats (B.entropy code.grid (code.rejectionLedger_support model))) (nats ref.cost)) := by
  intro a B ref
  let live := targetRejectionLedger_positive code model target fit positive
  let δ := (targetConcentrationRadius target).toQProb
  let high : PositiveRatio := ⟨(B.pmf center).num,(B.pmf center).den,live center listed,(B.pmf center).den_pos⟩
  let row := fun w => if w = center then QProb.zero else code.rejectionAt model w
  have cmp (w : Word n) (inside : w ∈ code.grid.cells) (apart : w ≠ center) :
      LE (qreal δ) (nats (flipScore B center w)) := by
    let low : PositiveRatio := ⟨(B.pmf w).num,(B.pmf w).den,live w inside,(B.pmf w).den_pos⟩
    have gap : QProb.LE (QProb.add low.toQProb δ) high.toQProb :=
      target_rejection_gap code model target fit center w listed inside (heaviest w inside apart) near
    have ordered : PositiveRatio.LE low high := QProb.le_trans (QProb.le_add_left _ _) gap
    have p : LE (qreal δ) (sub (qreal high.toQProb) (qreal low.toQProb)) := by
      have mass := (le_congr (equiv_symm (addReal low.toQProb δ)) (equiv_refl _)).mp (leReal gap)
      have swapped := (le_congr (add_comm _ _) (equiv_refl _)).mp mass
      have deduct := add_le_add swapped (le_refl (neg (qreal low.toQProb)))
      have cancel : Equiv (add (add (qreal δ) (qreal low.toQProb)) (neg (qreal low.toQProb))) (qreal δ) :=
        equiv_trans (add_assoc _ _ _) (equiv_trans (add_congr (equiv_refl _) (add_neg _)) (add_zero _))
      exact (le_congr cancel (equiv_refl _)).mp deduct
    have logs := flipScore_log_ratio B center w (live center listed) (live w inside)
    have bound := natural_log_ratio_ge_mass_gap low high ordered (B.record.probVal_le_one (singletonEvent center))
    exact le_trans p ((le_congr (equiv_refl _) (mul_congr (equiv_symm (ExactLog.interpret_congr logs))
      (equiv_refl lnTwo))).mp bound)
  have paid := entropy_concentration_charge code.grid ref.seed B ref.support (code.rejectionLedger_support model)
    live center (code.rejectionAt model) (qreal δ) (fun w inside apart => by
      have profile := code.nonuniformOneFlip_seed_pmf center a fit.supported (model.proposal.probVal_le_one code.accept)
        target targetSupport (positive center listed) listed pivot w
      rw [if_neg apart] at profile
      exact QProb.equiv_trans (targetRejectionLedger_pmf code model target fit w inside)
        (QProb.add_congr (QProb.equiv_symm (QProb.equiv_trans profile (QProb.add_zero _))) (QProb.equiv_refl _))) cmp
  have terms : Equiv (mul (qreal (targetOffRejection code model center)) (qreal δ))
      (listSum (code.grid.cells.map (fun w => if w = center then zero else
        mul (qreal (code.rejectionAt model w)) (qreal δ)))) := by
    have embed : Equiv (qreal (targetOffRejection code model center))
        (listSum (code.grid.cells.map (fun w => qreal (row w)))) := by
      simpa only [List.map_map,Function.comp_def] using equiv_symm (EntropyTaylor.listSum_of_qprob (code.grid.cells.map row))
    refine equiv_trans (mul_congr embed (equiv_refl _)) ?_
    have f := listSum_mul (code.grid.cells.map (fun w => qreal (row w))) (qreal δ)
    simp only [List.map_map,Function.comp_def] at f
    refine equiv_trans f (listSum_map_congr code.grid.cells _ _ (fun w _ => ?_))
    by_cases same : w = center
    · simp only [row,if_pos same]
      exact zero_mul _
    · simp only [row,if_neg same]
      exact equiv_refl _
  exact (le_congr (equiv_symm terms) (equiv_refl _)).mp paid

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
