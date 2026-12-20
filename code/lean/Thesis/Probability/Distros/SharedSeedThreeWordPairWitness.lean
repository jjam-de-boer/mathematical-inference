import Thesis.Probability.Distros.SharedSeedThreeWordTie
import Thesis.Probability.Distros.SharedSeedTargetCalibration
import Thesis.Probability.Distros.SharedSeedDistanceTwo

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

end Thesis.Probability.Distros.SharedSeedAcceptance.ThreeWordTie
