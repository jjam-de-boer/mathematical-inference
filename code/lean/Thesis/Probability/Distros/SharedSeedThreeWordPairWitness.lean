import Thesis.Probability.Distros.SharedSeedThreeWordTie
import Thesis.Probability.Distros.SharedSeedTargetCalibration
import Thesis.Probability.Distros.SharedSeedDistanceTwo
import Thesis.Probability.Distros.SharedSeedThreeWordPairGainBound
import Thesis.Probability.Distros.SharedSeedTargetWitnessGain

/-!
# An exact-rate rational witness for the two-flip move

The witness gives the same odds only to the first two coordinates
of 00000. Its only rejected outputs with nonzero weight are the two
single flips. The accepted 11000 output has the square of the odds
as its probability relative to the centre. The light cell is filled
entirely by the deterministic correction.

This two-coordinate direction permits an exact rational calibration.
There is no mesh error in its rejection rate, so the exact one-flip
reference may be evaluated at the promised rate.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie

open ConstructiveReal FiniteProbRecord FiniteProduct

local instance pairWitnessWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def leftFlip : Word 5 := flipAt 0 first
private def rightFlip : Word 5 := flipAt 1 first
private def active (w : Word 5) : Bool := decide (∀ i : Fin 5, 2 ≤ i.val → w i = false)

/-- The only nondeterministic coordinates of the favoured component. -/
def pairOdds (x : QProb) (i : Fin 5) : QProb :=
  if i.val < 2 then x else QProb.zero

private theorem oddsOn_zero (odds : Fin 5 → QProb) (coords : List (Fin 5)) (j : Fin 5)
    (contained : j ∈ coords) (zeroOdds : odds j = QProb.zero) :
    QProb.Equiv (Distance.oddsOn odds coords) QProb.zero := by
  induction coords with
  | nil => exact False.elim (List.not_mem_nil contained)
  | cons i rest ih =>
    rcases List.mem_cons.mp contained with rfl | later
    · change QProb.Equiv (QProb.mul (odds j) (Distance.oddsOn odds rest)) _
      rw [zeroOdds]
      simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.zero_mul]
    · refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (ih later)) ?_
      simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]

private theorem inactive_zero (x : QProb) (w : Word 5)
    (listed : w ∈ (ExchangeableCountEntropy.binaryGrid 5).cells) (inactive : active w = false) :
    QProb.Equiv (Code.oddsMonomial first (pairOdds x) w) QProb.zero := by
  have check : ∀ w ∈ (ExchangeableCountEntropy.binaryGrid 5).cells, active w = false →
      ∃ i : Fin 5, 2 ≤ i.val ∧ w i = true := by decide +kernel
  obtain ⟨i,still,different⟩ := check w listed inactive
  have inside : i ∈ Distance.differences first w := by
    simp [Distance.differences, first, different]
  exact QProb.equiv_trans (Distance.oddsMonomial_support first w (pairOdds x))
    (oddsOn_zero _ _ i inside (if_neg (Nat.not_lt_of_ge still)))

private theorem filtered_odds (x : QProb) (words : List (Word 5))
    (listed : ∀ w ∈ words, w ∈ (ExchangeableCountEntropy.binaryGrid 5).cells) :
    QProb.Equiv (QProb.listSum (words.map (Code.oddsMonomial first (pairOdds x))))
      (QProb.listSum ((words.filter active).map (Code.oddsMonomial first (pairOdds x)))) := by
  induction words with
  | nil => exact QProb.equiv_refl _
  | cons w rest ih =>
    have tail := ih (fun z here => listed z (List.mem_cons_of_mem _ here))
    cases status : active w
    · simp only [List.map_cons,List.filter_cons,status,Bool.false_eq_true,if_false,QProb.listSum]
      exact QProb.equiv_trans (QProb.add_congr (inactive_zero x w (listed w List.mem_cons_self) status) tail)
        (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))
    · simp only [List.map_cons,List.filter_cons,status,if_true,QProb.listSum]
      exact QProb.add_congr (QProb.equiv_refl _) tail

private theorem left_value (x : QProb) : QProb.Equiv (Code.oddsMonomial first (pairOdds x) leftFlip) x := by
  refine QProb.equiv_trans (Distance.oddsMonomial_support first leftFlip (pairOdds x)) ?_
  rw [show Distance.differences first leftFlip = [0] by decide +kernel]
  exact QProb.mul_one x

private theorem right_value (x : QProb) : QProb.Equiv (Code.oddsMonomial first (pairOdds x) rightFlip) x := by
  refine QProb.equiv_trans (Distance.oddsMonomial_support first rightFlip (pairOdds x)) ?_
  rw [show Distance.differences first rightFlip = [1] by decide +kernel]
  exact QProb.mul_one x

/-- Only the two singleton flips contribute to the rejected odds sum. -/
theorem pair_rejected_odds (x : QProb) :
    QProb.Equiv (Code.oddsEventSum first (pairOdds x) (complement code.accept)) (QProb.scale 2 x) := by
  let rejected := (ExchangeableCountEntropy.binaryGrid 5).cells.filter (complement code.accept)
  refine QProb.equiv_trans (filtered_odds x rejected (fun w h => (List.mem_filter.mp h).1)) ?_
  have enumeration : rejected.filter active = [leftFlip,rightFlip] ∨
      rejected.filter active = [rightFlip,leftFlip] := by decide +kernel
  have collected : QProb.Equiv (QProb.add x (QProb.add x QProb.zero)) (QProb.scale 2 x) := by
    refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl x) (QProb.add_zero _)) ?_
    refine QProb.equiv_trans (QProb.add_mk_same_den x.den x.den_pos x.num x.num) ?_
    change (x.num+x.num)*x.den = (2*x.num)*x.den
    rw [Nat.two_mul]
  rcases enumeration with order | order
  · rw [order]
    exact QProb.equiv_trans (QProb.add_congr (left_value x) (QProb.add_congr (right_value x) (QProb.equiv_refl _))) collected
  · rw [order]
    exact QProb.equiv_trans (QProb.add_congr (right_value x) (QProb.add_congr (left_value x) (QProb.equiv_refl _))) collected

/-- The generating monomial for the heavy partner is the square of its
two selected odds. -/
theorem pair_partner_odds (x : QProb) :
    QProb.Equiv (Code.oddsMonomial first (pairOdds x) second) (QProb.mul x x) := by
  refine QProb.equiv_trans (Distance.oddsMonomial_support first second (pairOdds x)) ?_
  rw [show Distance.differences first second = [0,1] by decide +kernel]
  exact QProb.mul_congr (QProb.equiv_refl x) (QProb.mul_one x)

/-- A positive admissible acceptance rate keeps the denominator of
the exact pair odds nonzero. -/
def pairParameter (budget : QProb) (strict : budget.num < budget.den) : QProb :=
  ⟨5*budget.num,4*(budget.den-budget.num),Nat.mul_pos (by decide) (Nat.sub_pos_of_lt strict)⟩

private theorem firstIn : first ∈ code.grid.cells := by decide +kernel

private theorem acceptance_complement {Z : Type u} [DecidableEq Z] {n : Nat}
    (c : Code n) (model : Protocol Z n) :
    QProb.Equiv (otherMass (c.rejection model)) (model.proposal.probVal c.accept) := by
  let R := model.proposal
  change (R.den-(c.rejection model).num)*R.den = (R.probVal c.accept).num*R.den
  have total := (eventMass_add_complement R.atoms c.accept).trans R.total_mass
  change (R.probVal c.accept).num+(c.rejection model).num = R.den at total
  exact congrArg (·*R.den) (by omega)

private theorem pair_small_fit (budget : QProb)
    (near : QProb.LE budget ⟨1,16,by decide⟩) (strict : budget.num < budget.den) :
    let odds := pairOdds (pairParameter budget strict)
    (∀ i, QProb.LT (odds i) QProb.one) ∧ code.TargetProductFits target first odds firstIn := by
  intro odds
  let x := pairParameter budget strict
  have numBound : budget.num*16 ≤ budget.den := by simpa only [QProb.LE,Nat.one_mul] using near
  have fracBound : QProb.LE x ⟨1,5,by decide⟩ := by
    change (5*budget.num)*5 ≤ 1*(4*(budget.den-budget.num))
    omega
  have cap (i : Fin 5) : QProb.LE (odds i) ⟨1,5,by decide⟩ := by
    unfold odds pairOdds
    exact if h : i.val < 2 then by rw [if_pos h]; exact fracBound else by rw [if_neg h]; exact QProb.zero_le _
  have small (i : Fin 5) : QProb.LT (odds i) QProb.one := by
    let p := odds i
    have order : p.num*5 ≤ p.den := by simpa only [QProb.LE,Nat.one_mul] using cap i
    have denLive := p.den_pos
    change p.num*1 < 1*p.den
    omega
  have fits := code.targetProduct_fits_of_small target first odds firstIn positive
    (Distance.code_separated_two code) small cap
  exact ⟨small,fits⟩

set_option maxHeartbeats 650000 in
/-- The pair witness realizes the chosen rejection exactly for every
rational budget in the stated positive-radius interval, including
zero rejection. -/
theorem exact_pair_witness (budget : QProb)
    (near : QProb.LE budget ⟨1,16,by decide⟩)
    (strict : budget.num < budget.den) :
    let odds := pairOdds (pairParameter budget strict)
    let W := code.targetProduct target first odds firstIn (positive first firstIn)
    code.TargetFeasible W target (otherMass budget) ∧ QProb.Equiv (code.rejection W) budget := by
  intro odds W
  let x := pairParameter budget strict
  obtain ⟨small,fits⟩ := pair_small_fit budget near strict
  have fit := code.targetProduct_feasible target first odds firstIn (positive first firstIn)
    targetSupport fits (code.targetProduct_center_positive first odds firstIn)
  have raw := code.targetProduct_rejection_odds target first odds firstIn (positive first firstIn) targetSupport fits small
  have value : QProb.Equiv (QProb.mul (QProb.scale code.grid.cells.length (target.pmf first))
      (Code.oddsEventSum first odds (complement code.accept))) (code.oddsTarget budget strict) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (pair_rejected_odds x)) ?_
    refine QProb.equiv_trans (QProb.mul_congr (QProb.scale_congr _ target_masses.1) (QProb.equiv_refl _)) ?_
    have count : code.grid.cells.length = 3 := rfl
    simp only [Code.oddsTarget,count]
    let d := budget.den-budget.num
    change ((3*2)*(2*(5*budget.num)))*d = (3*budget.num)*(5*(4*d))
    calc
      _ = (3*2*2*5)*(budget.num*d) := by ac_rfl
      _ = (3*5*4)*(budget.num*d) := rfl
      _ = _ := by ac_rfl
  have mapped : QProb.Equiv
      (code.oddsMixtureRejection (QProb.mul (QProb.scale code.grid.cells.length (target.pmf first))
        (Code.oddsEventSum first odds (complement code.accept))))
      (code.oddsMixtureRejection (code.oddsTarget budget strict)) :=
    Nat.le_antisymm (code.oddsMixtureRejection_mono (Nat.le_of_eq value))
      (code.oddsMixtureRejection_mono (Nat.le_of_eq value.symm))
  have reject := QProb.equiv_trans raw
    (QProb.equiv_trans mapped (code.oddsMixtureRejection_target budget strict))
  have bunit : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_of_lt strict
  have transferred := otherMass_antitone (Nat.le_of_eq reject)
    (W.proposal.probVal_le_one (complement code.accept)) bunit
  have actualAcceptance := acceptance_complement code W
  exact ⟨⟨fit.supported,QProb.le_congr (QProb.equiv_refl _) actualAcceptance transferred,fit.same⟩,reject⟩

private def qreal (p : QProb) : ConstructiveReal := ofSignedRatio p.toSignedRatio

private def nats (s : ExactLog) : ConstructiveReal := mul s.interpret lnTwo

private theorem eqReal {p q : QProb} (same : QProb.Equiv p q) : Equiv (qreal p) (qreal q) :=
  (ofSignedRatio_equiv_iff _ _).mpr (QProb.toSignedRatio_congr same)

private theorem addReal (p q : QProb) :
    Equiv (add (qreal p) (qreal q)) (qreal (QProb.add p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_add]
  exact ofSignedRatio_add _ _

private theorem mulReal (p q : QProb) :
    Equiv (mul (qreal p) (qreal q)) (qreal (QProb.mul p q)) := by
  unfold qreal
  rw [QProb.toSignedRatio_mul]
  exact ofSignedRatio_mul _ _

private theorem leReal {p q : QProb} (order : QProb.LE p q) : LE (qreal p) (qreal q) :=
  (ofSignedRatio_le_iff _ _).mpr ((SignedRatio.toSignedRatio_le_iff _ _).mpr order)

private theorem natsEquiv {p q : ExactLog} (same : ExactLog.Equiv p q) : Equiv (nats p) (nats q) :=
  mul_congr (ExactLog.interpret_congr same) (equiv_refl _)

private def keptHeavy (e : QProb) (strict : e.num < e.den) : PositiveRatio :=
  ⟨2*(e.den-e.num),5*e.den,Nat.mul_pos (by decide) (Nat.sub_pos_of_lt strict),Nat.mul_pos (by decide) e.den_pos⟩

private def raisedHeavy (e : QProb) : PositiveRatio :=
  ⟨2*e.den+3*e.num,5*e.den,Nat.add_pos_left (Nat.mul_pos (by decide) e.den_pos) _,
    Nat.mul_pos (by decide) e.den_pos⟩

private def repairedRelativeGap (e : QProb) : QProb := ⟨5*e.num,2*e.den+3*e.num,(raisedHeavy e).num_pos⟩

private theorem repair_count (D R : Nat) (bounded : R ≤ D) : 2*(D-R)+5*R = 2*D+3*R := by omega

private theorem keptHeavy_mass (e : QProb) (strict : e.num < e.den) :
    QProb.Equiv (QProb.mul (otherMass e) ⟨2,5,by decide⟩) (keptHeavy e strict).toQProb := by
  change ((e.den-e.num)*2)*(5*e.den) = (2*(e.den-e.num))*(e.den*5)
  ac_rfl

private theorem raisedHeavy_mass (e : QProb) (strict : e.num < e.den) :
    QProb.Equiv (QProb.add (keptHeavy e strict).toQProb e) (raisedHeavy e).toQProb := by
  let D := e.den
  let R := e.num
  have introduce : QProb.Equiv e ⟨5*R,5*D,Nat.mul_pos (by decide) e.den_pos⟩ := by
    change R*(5*D) = (5*R)*D
    ac_rfl
  refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) introduce) ?_
  refine QProb.equiv_trans (QProb.add_mk_same_den (5*D) (Nat.mul_pos (by decide) e.den_pos) _ _) ?_
  change (2*(D-R)+5*R)*(5*D) = (2*D+3*R)*(5*D)
  rw [repair_count D R (Nat.le_of_lt strict)]

private theorem relative_gap_lower (e : QProb) (strict : e.num < e.den) :
    Equiv (sub one (qreal ((keptHeavy e strict).mul (raisedHeavy e).inv).toQProb))
      (qreal (repairedRelativeGap e)) := by
  let D := e.den
  let R := e.num
  let den := 2*D+3*R
  let invRatio := ((keptHeavy e strict).mul (raisedHeavy e).inv).toQProb
  let cell : QProb := ⟨2*(D-R),den,(raisedHeavy e).num_pos⟩
  let gap := repairedRelativeGap e
  have flatten : QProb.Equiv invRatio cell := by
    change ((2*(D-R))*(5*D))*den = (2*(D-R))*((5*D)*den)
    ac_rfl
  have total : QProb.Equiv (QProb.add invRatio gap) QProb.one := by
    refine QProb.equiv_trans (QProb.add_congr flatten (QProb.equiv_refl _)) ?_
    refine QProb.equiv_trans (QProb.add_mk_same_den den (raisedHeavy e).num_pos _ _) ?_
    change (2*(D-R)+5*R)*1 = 1*den
    rw [repair_count D R (Nat.le_of_lt strict),Nat.mul_one,Nat.one_mul]
  have sumEq := equiv_trans (addReal invRatio gap) (eqReal total)
  exact equiv_trans (add_congr (equiv_symm sumEq) (equiv_refl _)) (add_sub_cancel _ _)

private theorem heavy_log_lower (e : QProb) (strict : e.num < e.den)
    (a : QProb) (aLive : 0 < a.num) (aUnit : QProb.LE a QProb.one)
    (exactRate : QProb.Equiv a (otherMass e)) (exactReject : QProb.Equiv (otherMass a) e) (pivot : Fin 5) :
    let ref := code.nonuniformOneFlip first a aLive aUnit target targetSupport
      (positive first firstIn) firstIn pivot
    LE (qreal (repairedRelativeGap e)) (nats (Distance.flipScore ref.seed first second)) := by
  intro ref
  let low := keptHeavy e strict
  let high := raisedHeavy e
  have firstAt := code.nonuniformOneFlip_seed_pmf first a aLive aUnit target targetSupport
    (positive first firstIn) firstIn pivot first
  have secondAt := code.nonuniformOneFlip_seed_pmf first a aLive aUnit target targetSupport
    (positive first firstIn) firstIn pivot second
  rw [if_pos rfl] at firstAt
  rw [if_neg (show second ≠ first by decide +kernel)] at secondAt
  have firstBase : QProb.Equiv (QProb.mul a (target.pmf first)) low.toQProb :=
    QProb.equiv_trans (QProb.mul_congr exactRate target_masses.1) (keptHeavy_mass e strict)
  have secondBase : QProb.Equiv (QProb.mul a (target.pmf second)) low.toQProb :=
    QProb.equiv_trans (QProb.mul_congr exactRate target_masses.2.1) (keptHeavy_mass e strict)
  have head := QProb.equiv_trans firstAt (QProb.equiv_trans (QProb.add_congr firstBase exactReject)
    (raisedHeavy_mass e strict))
  have partner := QProb.equiv_trans secondAt (QProb.equiv_trans (QProb.add_zero _) secondBase)
  have headLive := (QProb.equiv_num_pos_iff head).mpr high.num_pos
  have partnerLive := (QProb.equiv_num_pos_iff partner).mpr low.num_pos
  let H : PositiveRatio := ⟨(ref.seed.pmf first).num,(ref.seed.pmf first).den,headLive,(ref.seed.pmf first).den_pos⟩
  let L : PositiveRatio := ⟨(ref.seed.pmf second).num,(ref.seed.pmf second).den,partnerLive,(ref.seed.pmf second).den_pos⟩
  have ratio : PositiveRatio.Equiv (H.mul L.inv) (high.mul low.inv) :=
    PositiveRatio.mul_congr head (PositiveRatio.inv_congr partner)
  have score : ExactLog.Equiv (Distance.flipScore ref.seed first second) (ExactLog.log (high.mul low.inv)) :=
    ExactLog.equiv_trans (Distance.flipScore_log_ratio ref.seed first second headLive partnerLive)
      ((ExactLog.log_equiv_log_iff _ _).mpr ratio)
  have ordered : PositiveRatio.LE low high := by
    change QProb.LE (keptHeavy e strict).toQProb (raisedHeavy e).toQProb
    exact QProb.le_congr (QProb.equiv_refl _) (raisedHeavy_mass e strict) (QProb.le_add_left _ _)
  have t := Distance.natural_log_ratio_ge_relative_gap low high ordered
  exact (le_congr (relative_gap_lower e strict) (equiv_symm (natsEquiv score))).mp t

private def partnerContribution (e : QProb) (strict : e.num < e.den) : QProb :=
  ⟨5*e.num^2,8*e.den*(e.den-e.num),
    Nat.mul_pos (Nat.mul_pos (by decide) e.den_pos) (Nat.sub_pos_of_lt strict)⟩

private theorem partner_contribution_counts (e : QProb) (strict : e.num < e.den) :
    let x := pairParameter e strict
    QProb.Equiv (QProb.mul (keptHeavy e strict).toQProb (QProb.mul x x)) (partnerContribution e strict) := by
  let D := e.den
  let R := e.num
  let a := D-R
  change (2*a*((5*R)*(5*R)))*(8*D*a) = (5*R^2)*((5*D)*((4*a)*(4*a)))
  rw [Nat.pow_succ R 1,Nat.pow_one]
  calc
    _ = (2*5*5*8)*(R*R*D*a*a) := by ac_rfl
    _ = (5*5*4*4)*(R*R*D*a*a) := rfl
    _ = _ := by ac_rfl

private theorem partner_times_gap (e : QProb) (strict : e.num < e.den) :
    QProb.Equiv (QProb.mul (partnerContribution e strict) (repairedRelativeGap e)) (rationalPairGain e strict) := by
  let R := e.num
  let D := e.den
  change ((5*R^2)*(5*R))*(8*D*(D-R)*(2*D+3*R)) =
    (25*R^3)*(8*D*(D-R)*(2*D+3*R))
  rw [Nat.pow_succ R 2]
  calc
    _ = (5*5)*(R^2*R)*(8*D*(D-R)*(2*D+3*R)) := by ac_rfl
    _ = _ := rfl

private theorem rejection_complement {Z : Type u} [DecidableEq Z] {n : Nat}
    (c : Code n) (model : Protocol Z n) :
    QProb.Equiv (otherMass (model.proposal.probVal c.accept)) (c.rejection model) := by
  let R := model.proposal
  change (R.den-(R.probVal c.accept).num)*R.den = (c.rejection model).num*R.den
  have total := (eventMass_add_complement R.atoms c.accept).trans R.total_mass
  change (R.probVal c.accept).num+(c.rejection model).num = R.den at total
  exact congrArg (·*R.den) (by omega)

private theorem pair_actual_rate (budget : QProb) (near : QProb.LE budget ⟨1,16,by decide⟩)
    (strict : budget.num < budget.den) :
    let odds := pairOdds (pairParameter budget strict)
    let W := code.targetProduct target first odds firstIn (positive first firstIn)
    QProb.Equiv (W.proposal.probVal code.accept) (otherMass budget) := by
  intro odds W
  have reject := (exact_pair_witness budget near strict).2
  have physical := W.proposal.probVal_le_one (complement code.accept)
  have promise : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.one_mul,Nat.mul_one] using Nat.le_of_lt strict
  have shape : QProb.Equiv (otherMass (code.rejection W)) (otherMass budget) :=
    Nat.le_antisymm (otherMass_antitone (Nat.le_of_eq reject.symm) promise physical)
      (otherMass_antitone (Nat.le_of_eq reject) physical promise)
  exact QProb.equiv_trans (QProb.equiv_symm (acceptance_complement code W)) shape

private theorem accepted_num_pos (model : Protocol (Word 5) 5)
    (supported : model.proposal.EventPositive code.accept) :
    0 < (model.proposal.probVal code.accept).num := supported

private def referenceAt (model : Protocol (Word 5) 5) (supported : model.proposal.EventPositive code.accept)
    (pivot : Fin 5) : Protocol (Word 5) 5 :=
  code.nonuniformOneFlip first _ (accepted_num_pos model supported) (model.proposal.probVal_le_one code.accept)
    target targetSupport (positive first firstIn) firstIn pivot

set_option maxHeartbeats 900000 in
/-- The two-flip witness improves the entropy at its exact rational
rate by at least the rational log-tangent expression. The accepted
target is the prescribed three-cell law, and the light cell adds no
transfer term because the favoured product fixes its last three
bits. -/
theorem exact_pair_gain (budget : QProb) (near : QProb.LE budget ⟨1,16,by decide⟩)
    (strict : budget.num < budget.den) (pivot : Fin 5) :
    let odds := pairOdds (pairParameter budget strict)
    let W := code.targetProduct target first odds firstIn (positive first firstIn)
    let supported := Distance.target_witness_accepts code target targetSupport positive first odds firstIn
      (pair_small_fit budget near strict).2
    let ref := referenceAt W supported pivot
    LE (qreal (rationalPairGain budget strict)) (sub (nats ref.cost) (nats W.cost)) := by
  intro odds W supported ref
  let a := W.proposal.probVal code.accept
  let aLive := accepted_num_pos W supported
  let x := pairParameter budget strict
  obtain ⟨small,fits⟩ := pair_small_fit budget near strict
  have actualRate := pair_actual_rate budget near strict
  have actualReject := QProb.equiv_trans (rejection_complement code W) (exact_pair_witness budget near strict).2
  have logLower := heavy_log_lower budget strict a aLive (W.proposal.probVal_le_one code.accept)
    actualRate actualReject pivot
  let coefficient := fun w => QProb.mul (QProb.mul a (target.pmf first)) (Code.oddsMonomial first odds w)
  let score := fun w => nats (Distance.flipScore ref.seed first w)
  let row := fun w => if w = first then zero else mul (qreal (coefficient w)) (score w)
  have lower : LE (listSum (code.grid.cells.map row)) (sub (nats ref.cost) (nats W.cost)) :=
    Distance.target_witness_entropy_gain code target targetSupport positive first odds firstIn fits small pivot
  have head : row first = zero := if_pos rfl
  have partner : row second = mul (qreal (coefficient second)) (score second) :=
    if_neg (show second ≠ first by decide +kernel)
  have onlyPair := inactive_zero x light (ExchangeableCountEntropy.binaryGrid_complete 5 light) (by decide +kernel)
  have lightCoeff : QProb.Equiv (coefficient light) QProb.zero := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) onlyPair) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  have lightRow : Equiv (row light) zero := by
    rw [show row light = mul (qreal (coefficient light)) (score light) from
      if_neg (show light ≠ first by decide +kernel)]
    exact equiv_trans (mul_congr (eqReal lightCoeff) (equiv_refl _)) (zero_mul _)
  have lone : Equiv (listSum (code.grid.cells.map row)) (mul (qreal (coefficient second)) (score second)) := by
    change Equiv (add (row first) (add (row second) (add (row light) zero))) _
    rw [head,partner]
    exact equiv_trans (zero_add _) (equiv_trans
      (add_congr (equiv_refl _) (equiv_trans (add_zero _) lightRow)) (add_zero _))
  have retained : QProb.Equiv (QProb.mul a (target.pmf first)) (keptHeavy budget strict).toQProb :=
    QProb.equiv_trans (QProb.mul_congr actualRate target_masses.1) (keptHeavy_mass budget strict)
  have mass : QProb.Equiv (coefficient second) (partnerContribution budget strict) :=
    QProb.equiv_trans (QProb.mul_congr retained (pair_partner_odds x)) (partner_contribution_counts budget strict)
  have improve := mul_le_mul_nonnegative (leReal (QProb.zero_le (partnerContribution budget strict))) logLower
  have product := equiv_trans (mulReal (partnerContribution budget strict) (repairedRelativeGap budget))
    (eqReal (partner_times_gap budget strict))
  have compared := (le_congr product (mul_congr (equiv_symm (eqReal mass)) (equiv_refl _))).mp improve
  exact le_trans compared ((le_congr lone (equiv_refl _)).mp lower)

set_option maxHeartbeats 900000 in
/-- A rational protocol meets the promise at the exact rate and
realizes the sharp cubic lower direction up to three fourth powers
of the rejection budget. The comparison uses the unexpanded
one-flip cost at the promised rate. -/
theorem exact_pair_cubic_witness (budget : QProb) (near : QProb.LE budget ⟨1,16,by decide⟩)
    (strict : budget.num < budget.den) (pivot : Fin 5) :
    let a := otherMass budget
    let ref := code.nonuniformOneFlip first a (Nat.sub_pos_of_lt strict) (otherMass_bounded budget)
      target targetSupport (positive first firstIn) firstIn pivot
    ∃ W : Protocol (Word 5) 5, code.TargetFeasible W target a ∧ QProb.Equiv (code.rejection W) budget ∧
      LE (qreal (pairCubic budget)) (add (sub (nats ref.cost) (nats W.cost))
        (qreal (pairWitnessError budget))) := by
  intro a ref
  let odds := pairOdds (pairParameter budget strict)
  let W := code.targetProduct target first odds firstIn (positive first firstIn)
  let actual := W.proposal.probVal code.accept
  have fit : code.TargetFeasible W target a := (exact_pair_witness budget near strict).1
  have rejection := (exact_pair_witness budget near strict).2
  have same := Distance.one_flip_cost_congr_rate code target targetSupport positive first firstIn
    actual a (accepted_num_pos W fit.supported) (Nat.sub_pos_of_lt strict) (W.proposal.probVal_le_one code.accept) (otherMass_bounded budget)
    (pair_actual_rate budget near strict) pivot
  have gain : LE (qreal (rationalPairGain budget strict)) (sub (nats ref.cost) (nats W.cost)) :=
    (le_congr (equiv_refl _) (add_congr (natsEquiv same) (equiv_refl _))).mp (exact_pair_gain budget near strict pivot)
  have tail := leReal (pair_rational_remainder budget strict)
  exact ⟨W,fit,rejection,le_trans
    ((le_congr (equiv_refl _) (equiv_symm (addReal _ _))).mp tail)
    (add_le_add gain (le_refl (qreal (pairWitnessError budget))))⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
