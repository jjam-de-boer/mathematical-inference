import Thesis.Probability.Distros.SharedSeedOddsProductLedger
import Thesis.Probability.Distros.SharedSeedEntropyLedgerError
import Thesis.Probability.Distros.SharedSeedGeneralBound

/-!
# Entropy gain of a higher-distance rational witness

The corrected odds sampler moves accepted mass from other labels
into one designated label. Its entropy gain over the one-flip
baseline is at least the transferred mass times the log odds of
that baseline. Both the logarithm and the relevant odds scale have
a rational lower bound in terms of actual accepted and rejected
mass, yielding a finite witness certificate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct ConstructiveReal

local instance distanceWitnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 850000

variable {n : Nat} (code : Code n)

private theorem qreal_same {a b : QProb} (same : QProb.Equiv a b) :
    ConstructiveReal.Equiv (ofSignedRatio a.toSignedRatio) (ofSignedRatio b.toSignedRatio) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem qreal_add (a b : QProb) :
    ConstructiveReal.Equiv (add (ofSignedRatio a.toSignedRatio) (ofSignedRatio b.toSignedRatio))
      (ofSignedRatio (QProb.add a b).toSignedRatio) := by
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem listSum_one_nonzero {A : Type u} [DecidableEq A] (row : A) (amount : ConstructiveReal)
    (xs : List A) (distinct : xs.Nodup) (inGrid : row ∈ xs) :
    ConstructiveReal.Equiv (listSum (xs.map (fun z => if z = row then amount else zero))) amount := by
  induction xs with
  | nil => cases inGrid
  | cons first rest ih =>
    have nodup := List.nodup_cons.mp distinct
    by_cases same : first = row
    · subst first
      have off : ∀ z ∈ rest, z ≠ row := fun z listed eq => nodup.1 (eq ▸ listed)
      simp only [List.map_cons,if_true,listSum]
      have empty (xs : List A) :
          ConstructiveReal.Equiv (listSum (xs.map (fun _ => zero))) zero := by
        induction xs with
        | nil => exact equiv_refl _
        | cons z rest ih => exact equiv_trans (add_congr (equiv_refl _) ih) (zero_add _)
      refine equiv_trans (add_congr (equiv_refl _) (equiv_trans
        (listSum_map_congr rest _ _ (fun z listed => by rw [if_neg (off z listed)]; exact equiv_refl _))
        (empty rest))) (add_zero _)
    · have elsewhere := (List.mem_cons.mp inGrid).resolve_left (Ne.symm same)
      simp only [List.map_cons,if_neg same,listSum]
      exact equiv_trans (add_congr (equiv_refl _) (ih nodup.2 elsewhere)) (zero_add _)

private def positiveBaseline {n : Nat} {threshold : QProb} (code : Code n) (W : Protocol (Word n) n)
    (fit : code.Feasible W threshold) : PositiveRatio :=
  let b := code.baseline W
  ⟨b.num,b.den,fit.supported,b.den_pos⟩

private def positiveRaisedBaseline {n : Nat} {threshold : QProb} (code : Code n) (W : Protocol (Word n) n)
    (fit : code.Feasible W threshold) : PositiveRatio :=
  let b := code.baseline W
  let r := code.rejection W
  let high := QProb.add b r
  ⟨high.num,high.den,Nat.add_pos_left (Nat.mul_pos fit.supported r.den_pos) _,high.den_pos⟩

/-- Only the centre's varying log score survives in the exact entropy
transfer formula. Moving an unconditional mass `T` toward that label
saves at least `T · ln((b+δ)/b)` nats over the exact one-flip
profile. The remaining term in the identity is nonnegative KL
divergence. Both samplers use the same actual acceptance. -/
theorem oddsWitness_entropy_gain (c : Word n) (inside : c ∈ code.grid.cells)
    (odds : Fin n → QProb) (unit : ∀ i, QProb.LT (odds i) QProb.one) (pivot : Fin n) :
    let W := code.oddsProduct c odds inside
    let fit := code.oddsProduct_feasible c odds inside unit
    let a := W.proposal.probVal code.accept
    let oneFlip := code.oneFlipWitness c a fit.supported (W.proposal.probVal_le_one code.accept) inside pivot
    let ratio := (positiveRaisedBaseline code W fit).mul (positiveBaseline code W fit).inv
    LE (mul (ofSignedRatio (code.transfer W).toSignedRatio) (mul (ExactLog.log ratio).interpret lnTwo))
      (mul (ExactLog.sub oneFlip.cost W.cost).interpret lnTwo) := by
  intro W fit a oneFlip ratio
  let r := code.rejection W
  let b := code.baseline W
  let high := QProb.add b r
  let floor := positiveBaseline code W fit
  let raised := positiveRaisedBaseline code W fit
  let score := fun word => if word = c then ExactLog.log ratio else ExactLog.zero
  let offset := ExactLog.log floor.inv
  let ref := oneFlip.seed
  let seed := W.seed
  let N := code.grid.cells.length
  have split : a.num+r.num = a.den :=
    (eventMass_add_complement W.proposal.atoms code.accept).trans W.proposal.total_mass
  have deficit : a.den-a.num = r.num := by omega
  have refCenter : QProb.Equiv (ref.pmf c) high := by
    change QProb.Equiv (oneFlip.seed.pmf c) high
    rw [code.oneFlipWitness_seed_pmf c a fit.supported (W.proposal.probVal_le_one code.accept) inside pivot c inside,
      code.oneFlipSeedMass_favoured]
    change (N*(a.den-a.num)+a.num)*((a.den*N)*a.den) =
      (a.num*a.den+r.num*(a.den*N))*(N*a.den)
    rw [deficit]
    simp only [Nat.add_mul]
    ac_rfl
  have refCopy (w : Word n) (listed : w ∈ code.grid.cells) (apart : w ≠ c) :
      QProb.Equiv (ref.pmf w) b := by
    change QProb.Equiv (oneFlip.seed.pmf w) b
    rw [code.oneFlipWitness_seed_pmf c a fit.supported (W.proposal.probVal_le_one code.accept) inside pivot w listed,
      code.oneFlipSeedMass_other c a w apart]
    change a.num*(a.den*N) = a.num*(N*a.den)
    ac_rfl
  have positive : ref.GridPositive code.grid := by
    intro w listed
    by_cases same : w = c
    · subst w
      exact (QProb.equiv_num_pos_iff refCenter).mpr raised.num_pos
    · exact (QProb.equiv_num_pos_iff (refCopy w listed same)).mpr floor.num_pos
  have represented (w : Word n) (listed : w ∈ code.grid.cells) :
      ExactLog.Equiv (ExactLog.log ⟨(ref.pmf w).den,(ref.pmf w).num,(ref.pmf w).den_pos,positive w listed⟩)
        (ExactLog.sub offset (score w)) := by
    let q : PositiveRatio := ⟨(ref.pmf w).num,(ref.pmf w).den,positive w listed,(ref.pmf w).den_pos⟩
    change ExactLog.Equiv (ExactLog.log q.inv) (ExactLog.sub offset (score w))
    by_cases same : w = c
    · subst w
      have inverse : PositiveRatio.Equiv q.inv raised.inv := PositiveRatio.inv_congr refCenter
      have identity : PositiveRatio.Equiv (ratio.mul raised.inv) floor.inv := by
        change ((raised.num*floor.den)*raised.den)*floor.num =
          floor.den*((raised.den*floor.num)*raised.num)
        ac_rfl
      refine ExactLog.equiv_trans ((ExactLog.log_equiv_log_iff _ _).mpr inverse) ?_
      apply ExactLog.equiv_symm
      apply ExactLog.sub_eq_of_add
      rw [show score c = ExactLog.log ratio from if_pos rfl,ExactLog.log_mul]
      exact (ExactLog.log_equiv_log_iff _ _).mpr (PositiveRatio.equiv_symm identity)
    · have inverse : PositiveRatio.Equiv q.inv floor.inv := PositiveRatio.inv_congr (refCopy w listed same)
      refine ExactLog.equiv_trans ((ExactLog.log_equiv_log_iff _ _).mpr inverse) ?_
      change ExactLog.Equiv offset (ExactLog.add offset (ExactLog.neg (score w)))
      rw [show score w = ExactLog.zero from if_neg same,ExactLog.neg_zero,ExactLog.add_zero]
      exact ExactLog.equiv_refl _
  have shift : QProb.Equiv (seed.pmf c) (QProb.add (ref.pmf c) (code.transfer W)) :=
    QProb.equiv_trans (code.oddsWitness_center_shift c odds inside unit fit)
      (QProb.add_congr (QProb.equiv_symm refCenter) (QProb.equiv_refl _))
  let T := ofSignedRatio (code.transfer W).toSignedRatio
  let logValue := mul (ExactLog.log ratio).interpret lnTwo
  let changeAt := fun w =>
    mul (sub (ofSignedRatio (seed.pmf w).toSignedRatio) (ofSignedRatio (ref.pmf w).toSignedRatio))
      (mul (score w).interpret lnTwo)
  have terms (w : Word n) : ConstructiveReal.Equiv (changeAt w) (if w = c then mul T logValue else zero) := by
    by_cases same : w = c
    · subst w
      change ConstructiveReal.Equiv
        (mul (sub (ofSignedRatio (seed.pmf c).toSignedRatio) (ofSignedRatio (ref.pmf c).toSignedRatio))
          (mul (score c).interpret lnTwo)) _
      rw [if_pos rfl,show score c = ExactLog.log ratio from if_pos rfl]
      have difference := equiv_trans (add_congr (equiv_trans (qreal_same shift)
        (equiv_symm (qreal_add (ref.pmf c) (code.transfer W)))) (equiv_refl (neg (ofSignedRatio (ref.pmf c).toSignedRatio))))
        (add_sub_cancel (ofSignedRatio (ref.pmf c).toSignedRatio) T)
      exact mul_congr difference (equiv_refl _)
    · change ConstructiveReal.Equiv (mul _ (mul (score w).interpret lnTwo)) _
      rw [if_neg same,show score w = ExactLog.zero from if_neg same]
      have zeroRead := ExactLog.interpret_ofSignedRatio SignedRatio.zero
      rw [ExactLog.ofSignedRatio_zero] at zeroRead
      exact equiv_trans (mul_congr (equiv_refl _) (equiv_trans (mul_congr zeroRead (equiv_refl _)) (zero_mul _))) (mul_zero _)
  have linear := equiv_trans (listSum_map_congr code.grid.cells changeAt _ (fun w _ => terms w))
    (listSum_one_nonzero c (mul T logValue) code.grid.cells code.grid.distinct inside)
  have formula := seed.entropy_gain_eq_KL_add_shift ref code.grid W.support oneFlip.support positive offset score represented
  have KL := ExactLog.interpret_mono (seed.relativeEntropy_nonnegative ref code.grid W.support oneFlip.support positive)
  have zeroRead := ExactLog.interpret_ofSignedRatio SignedRatio.zero
  rw [ExactLog.ofSignedRatio_zero] at zeroRead
  have nonnegative := mul_nonnegative ((le_congr zeroRead (equiv_refl _)).mp KL)
    (le_trans ((ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr (QProb.zero_le _))) lnTwo_lower)
  have exactGain : ConstructiveReal.Equiv (mul (ExactLog.sub oneFlip.cost W.cost).interpret lnTwo)
      (add (mul (seed.relativeEntropy ref code.grid W.support oneFlip.support positive).interpret lnTwo)
        (mul T logValue)) := by
    have form : ConstructiveReal.Equiv (mul (ExactLog.sub oneFlip.cost W.cost).interpret lnTwo)
        (sub (mul oneFlip.cost.interpret lnTwo) (mul W.cost.interpret lnTwo)) :=
      equiv_trans (mul_congr (equiv_trans (ExactLog.interpret_add _ _) (add_congr (equiv_refl _) (ExactLog.interpret_neg _)))
        (equiv_refl _)) (sub_mul _ _ _)
    exact equiv_trans form (equiv_trans formula (add_congr (equiv_refl _) linear))
  exact (le_congr (zero_add _) (equiv_symm exactGain)).mp (add_le_add nonnegative (le_refl _))

private def witnessReal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private theorem witnessReal_le {a b : QProb} (order : QProb.LE a b) :
    LE (witnessReal a) (witnessReal b) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem witnessReal_mul (a b : QProb) :
    ConstructiveReal.Equiv (mul (witnessReal a) (witnessReal b)) (witnessReal (QProb.mul a b)) := by
  unfold witnessReal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

/-- With positive `b`, the log factor for concentrating rejection
is at least `δ/(b+δ)`. Apply the natural-log tangent bound to the
inverse ratio, which always lies in the positive unit interval. -/
theorem witness_log_gain_lower {n : Nat} {threshold : QProb} (code : Code n) (W : Protocol (Word n) n)
    (fit : code.Feasible W threshold) :
    let high := positiveRaisedBaseline code W fit
    let floor := positiveBaseline code W fit
    let ratio := high.mul floor.inv
    LE (witnessReal (QProb.div (code.rejection W) high.toQProb high.num_pos))
      (mul (ExactLog.log ratio).interpret lnTwo) := by
  intro high floor ratio
  let d := code.rejection W
  let b := code.baseline W
  let inverse := ratio.inv
  let x := witnessReal inverse.toQProb
  let y := QProb.div d high.toQProb high.num_pos
  have invEq : QProb.Equiv inverse.toQProb (QProb.div b high.toQProb high.num_pos) := by
    change (high.den*b.num)*(b.den*high.num) = (b.num*high.den)*(high.num*b.den)
    ac_rfl
  have sum : QProb.Equiv (QProb.add inverse.toQProb y) QProb.one := by
    refine QProb.equiv_trans (QProb.add_congr invEq (QProb.equiv_refl y)) ?_
    have split := QProb.div_add_same_denominator b d high.toQProb high.num_pos
    exact QProb.equiv_trans (QProb.equiv_symm split) (QProb.div_self high.toQProb high.num_pos)
  have bounded : QProb.LE inverse.toQProb QProb.one :=
    QProb.le_congr (QProb.equiv_refl _) sum (QProb.le_add_left _ _)
  have xUnit : LE x one := witnessReal_le bounded
  have xUpper : LE x (ofSignedRatio ⟨2,1,by decide⟩) :=
    le_trans xUnit (witnessReal_le (by decide +kernel : QProb.LE QProb.one (QProb.ofNat 2)))
  have tangent := positiveLn_le_sub_one x inverse (le_refl _) xUnit xUpper (Or.inr xUnit)
  have logRead : ConstructiveReal.Equiv (x.positiveLn inverse (le_refl _))
      (neg (mul (ExactLog.log ratio).interpret lnTwo)) := by
    have read := positiveLog2_ofPositiveRatio inverse inverse (le_refl x)
    refine equiv_trans (mul_congr read (equiv_refl _)) ?_
    change ConstructiveReal.Equiv (mul (ExactLog.log ratio.inv).interpret lnTwo) _
    rw [ExactLog.log_inv]
    exact equiv_trans (mul_congr (ExactLog.interpret_neg _) (equiv_refl _)) (neg_mul _ _)
  have compare := (le_congr logRead (equiv_refl _)).mp tangent
  have negative := (neg_le_neg_iff _ _).mpr compare
  have width : ConstructiveReal.Equiv (neg (sub x one)) (witnessReal y) := by
    have yes := equiv_trans (qreal_add inverse.toQProb y) (qreal_same sum)
    refine equiv_trans (neg_congr (add_congr (equiv_refl _) (neg_congr (equiv_symm yes)))) ?_
    refine equiv_trans (equiv_symm (zero_add _)) ?_
    let Expr := RationalPolynomial.Expression 2
    let X : Expr := .coordinate 0
    let Y : Expr := .coordinate 1
    exact RationalPolynomial.Expression.equalityCheck_sound_real
      (.sub (.constant SignedRatio.zero) (.sub X (.add X Y))) Y (by decide +kernel)
      (fun i => if i.val = 0 then x else witnessReal y)
  exact (le_congr width (neg_neg _)).mp negative

/-- A rational lower bound on the leading geometric entropy saving
at the witness's actual acceptance. The choice of flip weights
enters through its local hypergraph score. Both sides retain the
exact one-flip reference cost. -/
theorem oddsWitness_distance_entropy_lower (c : Word n) (inside : c ∈ code.grid.cells)
    (d : Nat) (positive : 0 < d) (separated : Distance.SeparatedAt code d)
    (weights : Distance.Weights n) (scale : QProb) (small : QProb.LT scale QProb.one)
    (oddsSmall : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one) (pivot : Fin n) :
    let odds := fun i => QProb.mul scale (weights.prob i)
    let W := code.oddsProduct c odds inside
    let fit := code.oddsProduct_feasible c odds inside oddsSmall
    let a := W.proposal.probVal code.accept
    let b := code.baseline W
    let r := code.rejection W
    let high := positiveRaisedBaseline code W fit
    let oneFlip := code.oneFlipWitness c a fit.supported (W.proposal.probVal_le_one code.accept) inside pivot
    let leading := QProb.mul (Distance.oddsPower scale d)
      (Distance.objective (Distance.hyperedges code c d) weights)
    LE (witnessReal (QProb.mul (QProb.mul b leading) (QProb.div r high.toQProb high.num_pos)))
      (mul (ExactLog.sub oneFlip.cost W.cost).interpret lnTwo) := by
  intro odds W fit a b r high oneFlip leading
  have move := (code.oddsWitness_distance_transfer c inside d positive separated weights scale small).1
  have logLower := witness_log_gain_lower code W fit
  have entropy := code.oddsWitness_entropy_gain c inside odds oddsSmall pivot
  have factor : LE zero (witnessReal (QProb.div r high.toQProb high.num_pos)) :=
    witnessReal_le (QProb.zero_le _)
  have leTransfer : LE (witnessReal (QProb.mul b leading)) (witnessReal (code.transfer W)) :=
    witnessReal_le move
  have lowerBound := mul_le_mul_nonnegative_right factor leTransfer
  have transferred := le_trans lowerBound
    (mul_le_mul_nonnegative (witnessReal_le (QProb.zero_le (code.transfer W))) logLower)
  exact le_trans ((le_congr (witnessReal_mul _ _) (equiv_refl _)).mp transferred) entropy


private theorem unionList_le_added_bounds (record : FiniteProbRecord W) (events : A → Event W)
    (indices : List A) (bounds : A → QProb)
    (individually : ∀ i ∈ indices, QProb.LE (record.probVal (events i)) (bounds i)) :
    QProb.LE (record.probVal (unionList (indices.map events))) (QProb.listSum (indices.map bounds)) := by
  induction indices with
  | nil => exact QProb.le_congr (QProb.equiv_symm record.probVal_false) (QProb.equiv_refl _) (QProb.zero_le _)
  | cons i rest ih =>
    exact QProb.le_trans (probVal_union_le record (events i) (unionList (rest.map events)))
      (QProb.add_le_add (individually i List.mem_cons_self)
        (ih (fun j present => individually j (List.mem_cons_of_mem _ present))))

/-- The probability of moving away from a component's raw mode is at
most the sum of its flip odds. This uses the variable-weight union
bound and allows deterministic coordinates. -/
theorem modalError_le_oddsTotal {Z : Type u} [DecidableEq Z] (protocol : Protocol Z n) (z : Z) :
    QProb.LE ((protocol.component z).probVal (fun w => decide (w ≠ protocol.modalWord z)))
      (Distance.oddsTotal (protocol.flipOdds z)) := by
  let tests : Fin n → Event (Word n) := fun i w => decide (w i ≠ protocol.modalWord z i)
  have same : unionList ((List.finRange n).map tests) =
      fun w => decide (w ≠ protocol.modalWord z) := by
    funext w
    have yes : unionList ((List.finRange n).map tests) w = false ↔ decide (w ≠ protocol.modalWord z) = false := by
      simp only [unionList_map_false,List.mem_finRange,true_implies,tests,decide_eq_false_iff_not]
      constructor
      · intro all different
        exact different (funext fun i => Decidable.byContradiction (all i))
      · intro notDifferent i unlike
        exact notDifferent (fun equal => unlike (congrFun equal i))
    cases left : unionList ((List.finRange n).map tests) w <;>
      cases right : decide (w ≠ protocol.modalWord z) <;> simp only [left,right] at yes ⊢
    · exact Bool.noConfusion (yes.mp True.intro)
    · exact Bool.noConfusion (yes.mpr True.intro)
  rw [← same]
  apply unionList_le_added_bounds _ tests
  intro i _
  let minor := minorMass (protocol.chance z i)
  let major := otherMass minor
  have bound : QProb.LE minor (protocol.flipOdds z i) := by
    change minor.num*(minor.den*major.num) ≤ (minor.num*major.den)*minor.den
    have ordered : major.num ≤ major.den := num_le_den (otherMass_bounded minor)
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left (minor.num*minor.den) ordered
  exact QProb.le_congr (QProb.equiv_symm (modalCoordinate_error protocol z i)) (QProb.equiv_refl _) bound

private theorem scale_from_modal_split (p m scale : QProb) (sameDen : p.den = m.den)
    (unit : QProb.LE scale QProb.one) (rSmall : QProb.LE p scale)
    (mLarge : QProb.LE (otherMass scale) m) : QProb.LE p (QProb.mul scale (QProb.add m p)) := by
  let D := p.den
  let a := scale.num
  let s := scale.den
  let R := p.num
  let M := m.num
  have reject : R*s ≤ a*D := rSmall
  have retain : (s-a)*D ≤ M*s := by
    change (s-a)*m.den ≤ M*s at mLarge
    rwa [← sameDen] at mLarge
  have simple : R*(s-a) ≤ a*M := by
    have scaleBoth := Nat.mul_le_mul reject retain
    have left : (R*s)*((s-a)*D) = (R*(s-a))*(s*D) := by ac_rfl
    have right : (a*D)*(M*s) = (a*M)*(s*D) := by ac_rfl
    rw [left,right] at scaleBoth
    exact Nat.le_of_mul_le_mul_right scaleBoth (Nat.mul_pos scale.den_pos p.den_pos)
  have raw : R*s ≤ a*(M+R) := by
    have addBack : R*(s-a)+R*a = R*s := by rw [← Nat.mul_add,Nat.sub_add_cancel (num_le_den unit)]
    have moved := Nat.add_le_add_right simple (R*a)
    rw [addBack,Nat.mul_comm R a,← Nat.mul_add] at moved
    exact moved
  change R*(s*(m.den*D)) ≤ (a*(M*D+R*m.den))*D
  rw [← sameDen]
  have step := Nat.mul_le_mul_right (D*D) raw
  simp only [Nat.add_mul,Nat.mul_add] at step ⊢
  simpa only [D,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using step

/-- The selected product component has rejection at most the odds
scale times the sum of its modal mass and own rejected mass. This
calculation is independent of the outside seed corrections. -/
theorem odds_component_rejection_le_scale (c : Word n) (inside : c ∈ code.grid.cells)
    (weights : Distance.Weights n) (scale : QProb) (unit : QProb.LT scale QProb.one)
    (normalized : QProb.Equiv (Distance.oddsTotal (fun i => QProb.mul scale (weights.prob i))) scale)
    (oddsSmall : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one) :
    let odds := fun i => QProb.mul scale (weights.prob i)
    let W := code.oddsProduct c odds inside
    let R := W.component c
    let m := R.probVal (singletonEvent c)
    let reject := R.probVal (complement code.accept)
    QProb.LE reject (QProb.mul scale (QProb.add m reject)) := by
  intro odds W
  let R := W.component c
  let m := R.probVal (singletonEvent c)
  let reject := R.probVal (complement code.accept)
  let miss := R.probVal (fun w => decide (w ≠ c))
  have centerMode : W.modalWord c = c := code.oddsProduct_mode c odds inside oddsSmall
  have oddsEq : QProb.Equiv (Distance.oddsTotal (W.flipOdds c)) scale :=
    QProb.equiv_trans (QProb.listSum_map_congr _ _ _ (code.oddsProduct_flipOdds c odds inside oddsSmall)) normalized
  have actual := modalError_le_oddsTotal W c
  rw [centerMode] at actual
  have missBound : QProb.LE miss scale := QProb.le_congr (QProb.equiv_refl _) oddsEq actual
  have acceptCenter := (code.accepts_iff c).mpr inside
  have rejectBound : QProb.LE reject miss := by
    apply R.probVal_mono
    intro w bad
    apply decide_eq_true
    intro same
    rw [same] at bad
    simp only [complement,acceptCenter,Bool.not_true] at bad
    cases bad
  have splitEvents : complement (singletonEvent c) = (fun w => decide (w ≠ c)) := by
    funext w
    by_cases same : w = c
    · have notApart : ¬ (w ≠ c) := fun apart => apart same
      simp only [complement,singletonEvent,decide_eq_true same,Bool.not_true,decide_eq_false notApart]
    · simp only [complement,singletonEvent,decide_eq_false same,Bool.not_false,decide_eq_true same]
  have partition := (eventMass_add_complement R.atoms (singletonEvent c)).trans R.total_mass
  change eventMass R.atoms (singletonEvent c)+eventMass R.atoms (complement (singletonEvent c)) = R.den at partition
  rw [splitEvents] at partition
  have count : m.num+miss.num = R.den := partition
  have complementMass : QProb.Equiv (otherMass miss) m := by
    change (R.den-miss.num)*R.den = m.num*R.den
    rw [show R.den-miss.num = m.num by omega]
  have scaleUnit : QProb.LE scale QProb.one := Nat.le_of_lt unit
  have mLarge := QProb.le_congr (QProb.equiv_refl _) complementMass
    (otherMass_antitone missBound (R.probVal_le_one (fun w => decide (w ≠ c))) scaleUnit)
  exact scale_from_modal_split reject m scale rfl scaleUnit (QProb.le_trans rejectBound missBound) mLarge

/-- The actual rejected mass and the accepted centre singleton give
a lower bound on the common odds scale. The full rejection event is
contained in the modal-mismatch event. Both masses in this ratio are
measured on the same proposal, prior to conditioning. -/
theorem oddsWitness_scale_lower (c : Word n) (inside : c ∈ code.grid.cells)
    (weights : Distance.Weights n) (scale : QProb) (unit : QProb.LT scale QProb.one)
    (normalized : QProb.Equiv (Distance.oddsTotal (fun i => QProb.mul scale (weights.prob i))) scale)
    (oddsSmall : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one) :
    let odds := fun i => QProb.mul scale (weights.prob i)
    let W := code.oddsProduct c odds inside
    let fit := code.oddsProduct_feasible c odds inside oddsSmall
    let hi := positiveRaisedBaseline code W fit
    QProb.LE (QProb.div (code.rejection W) hi.toQProb hi.num_pos) scale := by
  intro odds W fit hi
  let R := W.component c
  let m := R.probVal (singletonEvent c)
  let reject := R.probVal (complement code.accept)
  let p := W.seed.pmf c
  let d := code.rejection W
  let b := code.baseline W
  have raw := code.odds_component_rejection_le_scale c inside weights scale unit normalized oddsSmall
  have weighted := QProb.mul_le_mul (QProb.le_refl p) raw
  have mEq := code.oddsWitness_center_mass_eq c odds inside fit
  have rEq := code.oddsWitness_rejection_mass c odds inside
  have moved : QProb.Equiv (QProb.mul p (QProb.mul scale (QProb.add m reject)))
      (QProb.mul scale (QProb.add b d)) := by
    refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc p scale (QProb.add m reject))) ?_
    refine QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm p scale) (QProb.equiv_refl _)) ?_
    refine QProb.equiv_trans (QProb.mul_assoc scale p (QProb.add m reject)) ?_
    exact QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.mul_add_distrib _ _ _)
      (QProb.add_congr mEq (QProb.equiv_symm rEq)))
  have bound := QProb.le_congr (QProb.equiv_symm rEq) moved weighted
  change d.num*(scale.den*(b.add d).den) ≤ (scale.num*(b.add d).num)*d.den at bound
  change (d.num*(b.add d).den)*scale.den ≤ scale.num*(d.den*(b.add d).num)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using bound

/-- Re-express the witness's rational leading lower bound entirely
through actual accepted and rejected masses. A separate calibration
can select an achieved rejection arbitrarily close to the promise. -/
theorem oddsWitness_distance_entropy_rejection_lower (c : Word n) (inside : c ∈ code.grid.cells)
    (d : Nat) (positive : 0 < d) (separated : Distance.SeparatedAt code d)
    (weights : Distance.Weights n) (scale : QProb) (small : QProb.LT scale QProb.one)
    (normalized : QProb.Equiv (Distance.oddsTotal (fun i => QProb.mul scale (weights.prob i))) scale)
    (oddsSmall : ∀ i, QProb.LT (QProb.mul scale (weights.prob i)) QProb.one) (pivot : Fin n) :
    let odds := fun i => QProb.mul scale (weights.prob i)
    let W := code.oddsProduct c odds inside
    let fit := code.oddsProduct_feasible c odds inside oddsSmall
    let a := W.proposal.probVal code.accept
    let b := code.baseline W
    let r := code.rejection W
    let high := positiveRaisedBaseline code W fit
    let rateRatio := QProb.div r high.toQProb high.num_pos
    let oneFlip := code.oneFlipWitness c a fit.supported (W.proposal.probVal_le_one code.accept) inside pivot
    let value := Distance.objective (Distance.hyperedges code c d) weights
    LE (witnessReal (QProb.mul (QProb.mul b value) (Distance.oddsPower rateRatio (d+1))))
      (mul (ExactLog.sub oneFlip.cost W.cost).interpret lnTwo) := by
  intro odds W fit a b r high rateRatio oneFlip value
  have scaleOrder : QProb.LE rateRatio scale := code.oddsWitness_scale_lower c inside weights scale small normalized oddsSmall
  have powers (k : Nat) : QProb.LE (Distance.oddsPower rateRatio k) (Distance.oddsPower scale k) := by
    induction k with
    | zero => exact QProb.le_refl _
    | succ k ih => exact QProb.mul_le_mul scaleOrder ih
  have rearrange : QProb.Equiv (QProb.mul (QProb.mul b value) (Distance.oddsPower rateRatio (d+1)))
      (QProb.mul (QProb.mul b (QProb.mul (Distance.oddsPower rateRatio d) value)) rateRatio) := by
    simp only [Distance.oddsPower,QProb.Equiv,QProb.mul]
    ac_rfl
  have step := QProb.mul_le_mul
    (QProb.mul_le_mul (QProb.le_refl b) (QProb.mul_le_mul (powers d) (QProb.le_refl value)))
    (QProb.le_refl rateRatio)
  exact le_trans (witnessReal_le (QProb.le_congr (QProb.equiv_symm rearrange) (QProb.equiv_refl _) step))
    (code.oddsWitness_distance_entropy_lower c inside d positive separated weights scale small oddsSmall pivot)

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
