import Thesis.Probability.Distros.SharedSeedTargetFlipObjective
import Thesis.Probability.Distros.SharedSeedEntropyLedgerError
import Thesis.Probability.Distros.Pinsker

/-!
# Entropy cost of spreading rejection across target cells

The rejection ledger adds actual rejected mass to the accepted cell
of the seed's modal readout. For comparison, a concentrated ledger
adds the entire rejection to a single favoured word. The two
references differ away from that word by precisely the rejected
mass attributed there.

At the actual ledger law, subtract the log score of the favoured
word from every log score. The favoured term then vanishes even
though the two laws have different masses there. The exact entropy
gap is a KL term plus, for every other cell, its extra mass times the
natural log of the favoured mass divided by that cell's mass.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open ConstructiveReal FiniteProduct FiniteProbRecord

local instance targetEntropyWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def qreal (x : QProb) : ConstructiveReal := ofSignedRatio x.toSignedRatio

private def nats (x : ExactLog) : ConstructiveReal := mul x.interpret lnTwo

private theorem qreal_equiv {a b : QProb} (same : QProb.Equiv a b) :
    Equiv (qreal a) (qreal b) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) :
    Equiv (qreal (QProb.add a b)) (add (qreal a) (qreal b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact equiv_symm (ofSignedRatio_add _ _)

private theorem qreal_nonneg (p : QProb) : LE zero (qreal p) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le p))

private theorem nats_equiv {a b : ExactLog} (same : ExactLog.Equiv a b) :
    Equiv (nats a) (nats b) :=
  mul_congr (ExactLog.interpret_congr same) (equiv_refl _)

private theorem nats_neg (a : ExactLog) : Equiv (nats (ExactLog.neg a)) (neg (nats a)) :=
  equiv_trans (mul_congr (ExactLog.interpret_neg a) (equiv_refl _)) (neg_mul _ _)

private theorem nats_zero : Equiv (nats ExactLog.zero) zero :=
  equiv_trans (mul_congr (ExactLog.interpret_ofSignedRatio SignedRatio.zero) (equiv_refl _)) (zero_mul _)

private theorem nats_nonneg {a : ExactLog} (positive : ExactLog.LE ExactLog.zero a) : LE zero (nats a) :=
  (le_congr nats_zero (equiv_refl _)).mp (mul_le_mul_nonnegative_right
    (le_trans (qreal_nonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower)
    (ExactLog.interpret_mono positive))

/-- The gap is measured at the actual ledger, so the positive
reference condition is needed there. The concentrated law may
have zeros. The supplied `added` at the selected centre is ignored. -/
theorem entropy_concentration_identity {n : Nat} (grid : EntropyGrid (Word n))
    (concentrated spread : Distro (Word n))
    (concentratedSupport : concentrated.AlmostSurely (fun w => w ∈ grid.cells))
    (spreadSupport : spread.AlmostSurely (fun w => w ∈ grid.cells))
    (positive : spread.GridPositive grid)
    (center : Word n) (added : Word n → QProb)
    (accounted : ∀ w ∈ grid.cells, w ≠ center →
      QProb.Equiv (spread.pmf w) (QProb.add (concentrated.pmf w) (added w))) :
    Equiv (sub (nats (spread.entropy grid spreadSupport)) (nats (concentrated.entropy grid concentratedSupport)))
      (add (nats (concentrated.relativeEntropy spread grid concentratedSupport spreadSupport positive))
        (listSum (grid.cells.map (fun w => if w = center then zero else
          mul (qreal (added w)) (nats (flipScore spread center w)))))) := by
  let offset := Code.targetScore spread center
  let score := fun w => ExactLog.neg (flipScore spread center w)
  have represented (w : Word n) (inside : w ∈ grid.cells) :
      ExactLog.Equiv (ExactLog.log ⟨(spread.pmf w).den,(spread.pmf w).num,
        (spread.pmf w).den_pos,positive w inside⟩) (ExactLog.sub offset (score w)) := by
    have defined : Code.targetScore spread w = ExactLog.log
        ⟨(spread.pmf w).den,(spread.pmf w).num,(spread.pmf w).den_pos,positive w inside⟩ :=
      Code.targetScore_value spread w (positive w inside)
    rw [← defined]
    change ExactLog.Equiv _ (ExactLog.add offset (ExactLog.neg (ExactLog.neg (flipScore spread center w))))
    rw [ExactLog.neg_neg]
    exact ExactLog.equiv_symm (ExactLog.add_sub_cancel _ _)
  have identity := concentrated.entropy_gain_eq_KL_add_shift spread grid concentratedSupport
    spreadSupport positive offset score represented
  refine equiv_trans identity (add_congr (equiv_refl _) (listSum_map_congr _ _ _ ?_))
  intro w inside
  change Equiv (mul (sub (qreal (concentrated.pmf w)) (qreal (spread.pmf w))) (nats (score w))) _
  by_cases same : w = center
  · subst w
    rw [if_pos rfl]
    have flipZero : ExactLog.Equiv (flipScore spread center center) ExactLog.zero :=
      ExactLog.add_neg _
    have negZero : Equiv (neg zero) zero := equiv_symm (neg_unique zero zero (zero_add zero))
    have scoreZero := equiv_trans (nats_neg _) (equiv_trans
      (neg_congr (equiv_trans (nats_equiv flipZero) nats_zero)) negZero)
    exact equiv_trans (mul_congr (equiv_refl _) scoreZero) (mul_zero _)
  · rw [if_neg same]
    let r := qreal (added w)
    let c := qreal (concentrated.pmf w)
    have difference : Equiv (sub (qreal (concentrated.pmf w)) (qreal (spread.pmf w))) (neg r) := by
      have mass := equiv_trans (qreal_equiv (accounted w inside same)) (qreal_add _ _)
      refine equiv_trans (add_congr (equiv_refl _) (neg_congr mass)) ?_
      let Expr := RationalPolynomial.Expression 2
      let C : Expr := .coordinate 0
      let R : Expr := .coordinate 1
      have cancel := RationalPolynomial.Expression.equalityCheck_sound_real
        (.sub C (.add C R)) (.sub (.constant SignedRatio.zero) R)
        (by decide +kernel) (fun i => if i.val = 0 then c else r)
      exact equiv_trans cancel (zero_add _)
    refine equiv_trans (mul_congr difference (nats_neg _)) ?_
    exact equiv_trans (neg_mul _ _) (equiv_trans (neg_congr (mul_neg _ _)) (neg_neg _))

/-- A common lower log score margin bounds the entropy price of
each unit of rejection allocated outside the selected fibre. The
nonnegative KL residual is dropped here and retained in the identity
when a quadratic estimate is needed. -/
theorem entropy_concentration_charge {n : Nat} (grid : EntropyGrid (Word n))
    (concentrated spread : Distro (Word n))
    (concentratedSupport : concentrated.AlmostSurely (fun w => w ∈ grid.cells))
    (spreadSupport : spread.AlmostSurely (fun w => w ∈ grid.cells))
    (positive : spread.GridPositive grid)
    (center : Word n) (added : Word n → QProb) (margin : ConstructiveReal)
    (accounted : ∀ w ∈ grid.cells, w ≠ center →
      QProb.Equiv (spread.pmf w) (QProb.add (concentrated.pmf w) (added w)))
    (gap : ∀ w ∈ grid.cells, w ≠ center → LE margin (nats (flipScore spread center w))) :
    LE (listSum (grid.cells.map (fun w => if w = center then zero else mul (qreal (added w)) margin)))
      (sub (nats (spread.entropy grid spreadSupport)) (nats (concentrated.entropy grid concentratedSupport))) := by
  have identity := entropy_concentration_identity grid concentrated spread concentratedSupport
    spreadSupport positive center added accounted
  have kl := nats_nonneg (concentrated.relativeEntropy_nonnegative spread grid concentratedSupport spreadSupport positive)
  have each := listSum_map_mono grid.cells
    (fun w => if w = center then zero else mul (qreal (added w)) margin)
    (fun w => if w = center then zero else mul (qreal (added w)) (nats (flipScore spread center w)))
    (fun w inside => by
      by_cases same : w = center
      · simp only [if_pos same]
        exact le_refl _
      · simp only [if_neg same]
        exact mul_le_mul_nonnegative (qreal_nonneg _) (gap w inside same))
  exact (le_congr (zero_add _) (equiv_symm identity)).mp (add_le_add kl each)

private theorem qreal_le {a b : QProb} (order : QProb.LE a b) :
    LE (qreal a) (qreal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem qreal_mul (a b : QProb) :
    Equiv (mul (qreal a) (qreal b)) (qreal (QProb.mul a b)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

set_option maxHeartbeats 800000 in
/-- The natural log ratio is bounded below by the relative gap at
the larger mass. Apply the tangent at one to the inverse ratio,
which lies in the unit interval and is positive. -/
theorem natural_log_ratio_ge_relative_gap (low high : PositiveRatio)
    (ordered : PositiveRatio.LE low high) :
    LE (sub one (qreal (low.mul high.inv).toQProb)) (nats (ExactLog.log (high.mul low.inv))) := by
  let ratio := low.mul high.inv
  let X := qreal ratio.toQProb
  have rawUnit : QProb.LE ratio.toQProb QProb.one := by
    change (low.num*high.den)*1 ≤ 1*(low.den*high.num)
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm] using ordered
  have xUnit : LE X one := qreal_le rawUnit
  have xTwo : LE X (ofSignedRatio ⟨2,1,by decide⟩) :=
    le_trans xUnit (qreal_le (show QProb.LE QProb.one (QProb.ofNat 2) by decide +kernel))
  have floor : LE (ofSignedRatio ratio.toSignedRatio) X := le_refl _
  have base := positiveLn_le_sub_one X ratio floor xUnit xTwo (Or.inr xUnit)
  have read : Equiv (nats (ExactLog.log ratio)) (X.positiveLn ratio floor) :=
    mul_congr (equiv_symm (positiveLog2_ofPositiveRatio ratio ratio floor)) (equiv_refl _)
  have upper := (le_congr (equiv_symm read) (equiv_refl _)).mp base
  have inverseRatio : PositiveRatio.Equiv (high.mul low.inv) ratio.inv := by
    simp only [PositiveRatio.Equiv,PositiveRatio.mul,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv,ratio]
    ac_rfl
  have argumentLog : ExactLog.Equiv (ExactLog.log (high.mul low.inv)) (ExactLog.log ratio.inv) :=
    (ExactLog.log_equiv_log_iff (high.mul low.inv) ratio.inv).mpr inverseRatio
  have invert : Equiv (nats (ExactLog.log ratio.inv)) (neg (nats (ExactLog.log ratio))) := by
    rw [ExactLog.log_inv ratio]
    exact nats_neg (ExactLog.log ratio)
  have reverseLog := equiv_trans (nats_equiv argumentLog) invert
  have reverseGap : Equiv (neg (sub X one)) (sub one X) :=
    equiv_trans (neg_add _ _) (equiv_trans (add_congr (equiv_refl _) (neg_neg _)) (add_comm _ _))
  exact (le_congr reverseGap (equiv_symm reverseLog)).mp ((neg_le_neg_iff _ _).mpr upper)

/-- For probability masses the relative gap at the larger cell is at
least the absolute gap. No uniform positive lower bound on either
original mass is required. -/
theorem natural_log_ratio_ge_mass_gap (low high : PositiveRatio)
    (ordered : PositiveRatio.LE low high) (unit : QProb.LE high.toQProb QProb.one) :
    LE (sub (qreal high.toQProb) (qreal low.toQProb)) (nats (ExactLog.log (high.mul low.inv))) := by
  let ratio := low.mul high.inv
  let X := qreal ratio.toQProb
  let H := qreal high.toQProb
  let L := qreal low.toQProb
  have rawUnit : QProb.LE ratio.toQProb QProb.one := by
    change (low.num*high.den)*1 ≤ 1*(low.den*high.num)
    simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm] using ordered
  have xUnit : LE X one := qreal_le rawUnit
  have ratioBounds := natural_log_ratio_ge_relative_gap low high ordered
  have cancel : Equiv (mul H X) L := by
    refine equiv_trans (qreal_mul _ _) (qreal_equiv ?_)
    simp only [PositiveRatio.mul,PositiveRatio.inv,PositiveRatio.toQProb,QProb.Equiv,QProb.mul,ratio]
    ac_rfl
  have gap : Equiv (mul H (sub one X)) (sub H L) :=
    equiv_trans (mul_sub _ _ _) (add_congr (mul_one _) (neg_congr cancel))
  exact le_trans ((le_congr gap (one_mul _)).mp
    (mul_le_mul_nonnegative_right ((zero_le_sub_iff _ _).mpr xUnit) (qreal_le unit))) ratioBounds

/-- Keeping the KL term gives a quadratic charge for a change in a
single cell even when some of the first-order log ratios vanish.
The other cells contribute the same exact directed log terms as in
the ledger identity. -/
theorem entropy_concentration_with_squared_gap {n : Nat} (grid : EntropyGrid (Word n))
    (concentrated spread : Distro (Word n))
    (concentratedSupport : concentrated.AlmostSurely (fun w => w ∈ grid.cells))
    (spreadSupport : spread.AlmostSurely (fun w => w ∈ grid.cells))
    (positive : spread.GridPositive grid)
    (center : Word n) (added : Word n → QProb) (moved : QProb)
    (accounted : ∀ w ∈ grid.cells, w ≠ center →
      QProb.Equiv (spread.pmf w) (QProb.add (concentrated.pmf w) (added w)))
    (departed : QProb.Equiv (concentrated.pmf center) (QProb.add (spread.pmf center) moved)) :
    LE (add (mul (mul (qreal moved) (qreal moved)) (qreal (QProb.ofNat 2)))
      (listSum (grid.cells.map (fun w => if w = center then zero else
        mul (qreal (added w)) (nats (flipScore spread center w))))))
      (sub (nats (spread.entropy grid spreadSupport)) (nats (concentrated.entropy grid concentratedSupport))) := by
  let V := concentrated.totalVariation spread grid
  let D := concentrated.relativeEntropy spread grid concentratedSupport spreadSupport positive
  have eventBound := (concentrated.event_change_le_totalVariation spread grid concentratedSupport spreadSupport
    (singletonEvent center)).1
  have both : LE (add (qreal (spread.pmf center)) (qreal moved)) (add (qreal (spread.pmf center)) (qreal V)) :=
    (le_congr (qreal_add _ _) (qreal_add _ _)).mp (qreal_le (QProb.le_congr departed (QProb.equiv_refl _) eventBound))
  have moveBound := (add_le_add_right_iff _ _ _).mp ((le_congr (add_comm _ _) (add_comm _ _)).mp both)
  have moveSquare := mul_le_mul_nonnegative_right (qreal_nonneg (QProb.ofNat 2))
    (square_le_square (qreal_nonneg moved) moveBound)
  have absolute : concentrated.GridAbsolutelyContinuous spread grid := fun w inside _ => positive w inside
  have pinsker := concentrated.pinsker_natural spread grid concentratedSupport spreadSupport absolute
  have gridEq : spread.positiveGrid grid = grid := by
    cases grid with
    | mk cells distinct =>
      have keep : cells.filter (fun w => decide (0 < (spread.pmf w).num)) = cells :=
        List.filter_eq_self.mpr fun w inside => decide_eq_true (positive w inside)
      unfold Distro.positiveGrid EntropyGrid.restrict
      congr
  have klSame {first second : EntropyGrid (Word n)} (same : first = second)
      (cs1 : concentrated.AlmostSurely (fun w => w ∈ first.cells))
      (bs1 : spread.AlmostSurely (fun w => w ∈ first.cells)) (bp1 : spread.GridPositive first)
      (cs2 : concentrated.AlmostSurely (fun w => w ∈ second.cells))
      (bs2 : spread.AlmostSurely (fun w => w ∈ second.cells)) (bp2 : spread.GridPositive second) :
      concentrated.relativeEntropy spread first cs1 bs1 bp1 = concentrated.relativeEntropy spread second cs2 bs2 bp2 := by
    subst second
    rfl
  have full : concentrated.relativeEntropyOnSupport spread grid concentratedSupport spreadSupport absolute = D :=
    klSame gridEq _ _ _ _ _ _
  rw [full] at pinsker
  have bend := le_trans moveSquare pinsker
  have exactGap := entropy_concentration_identity grid concentrated spread concentratedSupport
    spreadSupport positive center added accounted
  exact (le_congr (equiv_refl _) (equiv_symm exactGap)).mp (add_le_add bend (le_refl _))

/-- A one-sided displacement by `width` increases a natural
logarithm by at most the width times an upper bound on the inverse
of the base. The estimate also covers decreases and equality. -/
theorem natural_log_increase_le_scaled_width (base value : PositiveRatio)
    (width : QProb) (factor : Nat) (inverse : base.den ≤ factor*base.num)
    (inside : QProb.LE value.toQProb (QProb.add base.toQProb width))
    (small : QProb.LE width base.toQProb) :
    LE (nats (ExactLog.log (value.mul base.inv))) (qreal (QProb.scale factor width)) := by
  rcases PositiveRatio.le_total base value with rising | falling
  · have upper := (natural_log_ratio_le_relative_width base value width rising inside small).2
    have rational : QProb.LE (QProb.div width base.toQProb base.num_pos) (QProb.scale factor width) := by
      change (width.num*base.den)*width.den ≤ (factor*width.num)*(width.den*base.num)
      calc
        _ = (width.num*width.den)*base.den := by ac_rfl
        _ ≤ (width.num*width.den)*(factor*base.num) := Nat.mul_le_mul_left _ inverse
        _ = _ := by ac_rfl
    exact le_trans upper (qreal_le rational)
  · have unit : PositiveRatio.LE (value.mul base.inv) PositiveRatio.one := by
      change (value.num*base.den)*1 ≤ 1*(value.den*base.num)
      simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm] using falling
    have upper : ExactLog.LE (ExactLog.log (value.mul base.inv)) ExactLog.zero :=
      (ExactLog.log_le_log_iff _ PositiveRatio.one).mpr unit
    have lnSign := le_trans (qreal_nonneg RationalLogSecant.limit.positiveInverseLower.toQProb) lnTwo_lower
    exact le_trans ((le_congr (equiv_refl _) nats_zero).mp
      (mul_le_mul_nonnegative_right lnSign (ExactLog.interpret_mono upper))) (qreal_nonneg _)

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
