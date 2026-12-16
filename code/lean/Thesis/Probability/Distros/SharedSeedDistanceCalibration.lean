import Thesis.Probability.Distros.SharedSeedLocalTransfer
import Thesis.Probability.Distros.SharedSeedOddsCalibration
import Thesis.Probability.Distros.SharedSeedOddsPolynomial
import Thesis.Probability.Distros.SharedSeedGeneralBound

/-!
# Calibrating arbitrary normalized flip weights

The chosen product uses one common scale for all coordinate odds.
Its rejected odds polynomial includes every single-coordinate flip,
whose odds already sum to that scale. A finite rational mesh therefore
reaches any sufficiently small prescribed rejection budget. The mesh
accuracy can be chosen independently, in particular as a higher
power of the rejection budget.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Distance

open FiniteProbRecord FiniteProduct

local instance distanceCalibrationWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private theorem Weights.sum_prob (weights : Weights n) :
    QProb.Equiv (QProb.listSum ((List.finRange n).map weights.prob)) QProb.one := by
  let nums := (List.finRange n).map weights.num
  have split := QProb.listSum_mk_same_den weights.den weights.positive nums
  rw [List.map_map] at split
  have exactOne : QProb.Equiv (⟨nums.sum,weights.den,weights.positive⟩ : QProb) QProb.one := by
    change nums.sum*1 = 1*weights.den
    rw [weights.total,Nat.mul_one,Nat.one_mul]
  exact QProb.equiv_trans split exactOne

/-- Normalized weights distribute the total odds scale without loss. -/
theorem scaled_weights_sum (weights : Weights n) (parameter : QProb) :
    QProb.Equiv (QProb.listSum ((List.finRange n).map (Code.scaledOdds weights.prob parameter))) parameter := by
  have factored := QProb.mul_listSum parameter ((List.finRange n).map weights.prob)
  rw [List.map_map] at factored
  exact QProb.equiv_trans (QProb.equiv_symm factored) (QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl _) weights.sum_prob) (QProb.mul_one _))

/-- A common odds scale at most one half makes every coordinate odds strictly less than one. -/
theorem scaled_lt_one (weights : Weights n) (parameter : QProb)
    (small : QProb.LE parameter half) (i : Fin n) :
    QProb.LT (Code.scaledOdds weights.prob parameter i) QProb.one := by
  have coordinate : weights.num i ≤ weights.den := by
    simpa only [Weights.prob,QProb.LE,QProb.one,Nat.mul_one,Nat.one_mul] using weights.bounded i
  have p_lt : parameter.num < parameter.den := by
    change parameter.num*2 ≤ 1*parameter.den at small
    have pos := parameter.den_pos
    omega
  change parameter.num*weights.num i*1 < 1*(parameter.den*weights.den)
  simp only [Nat.mul_one,Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left parameter.num coordinate)
    (Nat.mul_lt_mul_of_pos_right p_lt weights.positive)

/-- Single-bit errors already contribute the full odds scale.
This uses the actual product component at its accepted centre and
cancels its strictly positive modal singleton mass. -/
theorem parameter_le_rejected_odds (code : Code n) (center : Word n) (listed : center ∈ code.grid.cells)
    (weights : Weights n) (parameter : QProb) (small : QProb.LE parameter half) :
    QProb.LE parameter (Code.oddsEventSum center (Code.scaledOdds weights.prob parameter) (complement code.accept)) := by
  let odds := Code.scaledOdds weights.prob parameter
  let prod := code.oddsProduct center odds listed
  let R := prod.component center
  let m := R.probVal (singletonEvent center)
  let B := Code.oddsEventSum center odds (complement code.accept)
  have flag := scaled_lt_one weights parameter small
  have centerMode := code.oddsProduct_mode center odds listed flag
  have inAccept : code.accept (prod.modalWord center) = true := by
    rw [centerMode]
    exact (code.accepts_iff center).mpr listed
  have inside := prod.singleFlip_sum_le_rejection center code.accept code.flip_rejected inAccept
  have normalized : QProb.Equiv (QProb.listSum ((List.finRange n).map (prod.flipOdds center))) parameter :=
    QProb.equiv_trans (QProb.listSum_map_congr _ _ _ (code.oddsProduct_flipOdds center odds listed flag))
      (scaled_weights_sum weights parameter)
  rw [centerMode] at inside
  have weighted := QProb.le_congr (QProb.mul_congr (QProb.equiv_refl m) normalized)
    (code.oddsProduct_event_likelihood center odds listed flag (complement code.accept)) inside
  have mPositive : 0 < m.num := by
    apply (prod.component_word_positive center center).mpr
    intro i
    rw [← congrFun centerMode i]
    let p := prod.chance center i
    have bound := minorMass_le_half p (prod.bounded center i)
    have enough : 0 < (otherMass (minorMass p)).num := by
      change min p.num (p.den-p.num)*2 ≤ 1*p.den at bound
      change 0 < p.den-min p.num (p.den-p.num)
      have pPos := p.den_pos
      omega
    exact (QProb.equiv_num_pos_iff (modalBit_mass p (prod.bounded center i))).mpr enough
  change (QProb.mul m parameter).num*(QProb.mul m B).den ≤ (QProb.mul m B).num*(QProb.mul m parameter).den at weighted
  have left : (QProb.mul m parameter).num*(QProb.mul m B).den =
      (m.num*m.den)*(parameter.num*B.den) := by simp only [QProb.mul]; ac_rfl
  have right : (QProb.mul m B).num*(QProb.mul m parameter).den =
      (m.num*m.den)*(B.num*parameter.den) := by simp only [QProb.mul]; ac_rfl
  rw [left,right] at weighted
  exact Nat.le_of_mul_le_mul_left weighted (Nat.mul_pos mPositive m.den_pos)

private theorem rejected_odds_at_zero (code : Code n) (center : Word n) (listed : center ∈ code.grid.cells)
    (weights : Weights n) (parameter : QProb) (empty : parameter.num = 0) :
    QProb.Equiv (Code.oddsEventSum center (Code.scaledOdds weights.prob parameter) (complement code.accept)) QProb.zero := by
  let odds := Code.scaledOdds weights.prob parameter
  let rows := (ExchangeableCountEntropy.binaryGrid n).cells.filter (complement code.accept)
  have xYes := (code.accepts_iff center).mpr listed
  have term (word : Word n) (listed : word ∈ rows) : QProb.Equiv (Code.oddsMonomial center odds word) QProb.zero := by
    have different : word ≠ center := by
      intro equal
      have no := (List.mem_filter.mp listed).2
      simp only [equal,complement,xYes,Bool.not_true] at no
      exact Bool.noConfusion no
    have mismatch : ∃ i, word i ≠ center i := by
      by_cases existsBad : ∃ i, word i ≠ center i
      · exact existsBad
      · exact False.elim (different (funext fun i => Decidable.byContradiction (fun h => existsBad ⟨i,h⟩)))
    obtain ⟨i,differentAt⟩ := mismatch
    have nought : (Code.oddsMonomial center odds word).num = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro positive
      have bad := (qProduct_num_pos_iff n _).mp positive i
      change 0 < (if word i = center i then QProb.one else odds i).num at bad
      rw [if_neg differentAt] at bad
      change 0 < parameter.num * (weights.prob i).num at bad
      rw [empty,Nat.zero_mul] at bad
      exact Nat.not_lt_zero _ bad
    simp only [QProb.Equiv,QProb.zero,nought,Nat.zero_mul]
  have sum := qprob_listSum_map_congr_on_mem rows (Code.oddsMonomial center odds) (fun _ => QProb.zero) term
  have zeros (xs : List (Word n)) : QProb.Equiv (QProb.listSum (xs.map (fun _ => QProb.zero))) QProb.zero := by
    induction xs with
    | nil => exact QProb.equiv_refl _
    | cons h t ih =>
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl QProb.zero) ih) (QProb.add_zero QProb.zero)
  exact QProb.equiv_trans sum (zeros rows)

/-- For any positive rational tolerance, there is a feasible rational
sampler below the rejection budget and within that tolerance of it.
The full-grid search uses the actual rejected odds polynomial of the
supplied weights and leaves the exact accepted law uniform. -/
theorem exists_calibrated_product (code : Code n) (center : Word n) (listed : center ∈ code.grid.cells)
    (weights : Weights n) (budget tolerance : QProb) (strict : budget.num < budget.den)
    (tolerancePositive : 0 < tolerance.num) (near : QProb.LE (code.oddsTarget budget strict) half) :
    ∃ parameter, QProb.LE parameter half ∧
      let model := code.oddsProduct center (Code.scaledOdds weights.prob parameter) listed
      code.Feasible model (otherMass budget) ∧ QProb.LE (code.rejection model) budget ∧
      QProb.LE budget (QProb.add (code.rejection model) tolerance) := by
  let slope := Code.oddsSlope n
  let M := (1+slope)*tolerance.den
  let den := 2*M
  have Mpos : 0 < M := Nat.mul_pos (by omega) tolerance.den_pos
  have denPos := Nat.mul_pos Nat.zero_lt_two Mpos
  let theta := fun i : Nat => (⟨i,den,denPos⟩ : QProb)
  let eta : QProb := ⟨1,den,denPos⟩
  let B := fun i => Code.oddsEventSum center (Code.scaledOdds weights.prob (theta i)) (complement code.accept)
  have thetaSmall (i : Nat) (inside : i ≤ M) : QProb.LE (theta i) half := by
    change i*2 ≤ 1*(2*M)
    simpa only [Nat.one_mul,Nat.mul_comm] using Nat.mul_le_mul_right 2 inside
  have thetaUnit (i : Nat) (inside : i ≤ M) : QProb.LE (theta i) QProb.one :=
    QProb.le_trans (thetaSmall i inside) (by decide)
  have first := QProb.le_congr (QProb.equiv_symm (rejected_odds_at_zero code center listed weights (theta 0) rfl))
    (QProb.equiv_refl _) (QProb.zero_le (code.oddsTarget budget strict))
  have last : QProb.LE (code.oddsTarget budget strict) (B M) := by
    have exactHalf : QProb.Equiv half (theta M) := by
      change 1*(2*M) = M*2
      rw [Nat.one_mul,Nat.mul_comm]
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) exactHalf near)
      (parameter_le_rejected_odds code center listed weights (theta M) (thetaSmall M (Nat.le_refl M)))
  have accuracy : QProb.LE (QProb.scale slope eta) tolerance := by
    change (slope*1)*tolerance.den ≤ tolerance.num*(2*M)
    have step : slope ≤ 2*(1+slope) := by omega
    have enough : slope*tolerance.den ≤ 2*M := by
      simpa only [M,Nat.mul_assoc] using Nat.mul_le_mul_right tolerance.den step
    exact Nat.le_trans (by simpa only [Nat.mul_one] using enough)
      (Nat.le_mul_of_pos_left _ tolerancePositive)
  have meshBound (i : Nat) (inRange : i < M) : QProb.LE (B (i+1)) (QProb.add (B i) tolerance) := by
    have neighbor : QProb.Equiv (theta (i+1)) (QProb.add (theta i) eta) :=
      QProb.equiv_symm (QProb.add_mk_same_den den denPos i 1)
    have difference : QProb.LE (theta (i+1)) (QProb.add (theta i) eta) :=
      QProb.le_congr (QProb.equiv_refl _) neighbor (QProb.le_refl _)
    have eventBound := Code.oddsEventSum_le_add center weights.prob weights.bounded
      (theta i) (theta (i+1)) eta (thetaUnit i (Nat.le_of_lt inRange)) (thetaUnit (i+1) inRange)
      difference (complement code.accept)
    exact QProb.le_trans eventBound (QProb.add_le_add (QProb.le_refl _) accuracy)
  obtain ⟨index,inRange,meets,close⟩ := code.oddsMesh_rejection_budget budget strict B tolerance M first last meshBound
  let parameter := theta index
  let odds := Code.scaledOdds weights.prob parameter
  let model := code.oddsProduct center odds listed
  have usable := scaled_lt_one weights parameter (thetaSmall index inRange)
  have raw := code.oddsProduct_rate_rejection center odds listed usable
  have exactReject : QProb.Equiv (code.rejection model) (code.oddsMixtureRejection (B index)) := raw.2
  have rejectMeets := QProb.le_congr (QProb.equiv_symm exactReject) (QProb.equiv_refl _) meets
  have rejectClose := QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_symm exactReject) (QProb.equiv_refl _)) close
  have aLaw := code.oddsProduct_feasible center odds listed usable
  have dlaw := model.proposal.probVal_le_one (complement code.accept)
  have bunit : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.mul_one,Nat.one_mul] using Nat.le_of_lt strict
  have arranged := otherMass_antitone rejectMeets dlaw bunit
  have actualAcceptance : QProb.Equiv (otherMass (code.rejection model)) (model.proposal.probVal code.accept) := by
    let R := model.proposal
    change (R.den-(code.rejection model).num)*R.den = (R.probVal code.accept).num*R.den
    have total := eventMass_add_complement R.atoms code.accept
    rw [R.total_mass] at total
    change (R.probVal code.accept).num+(code.rejection model).num = R.den at total
    exact congrArg (·*R.den) (by omega)
  exact ⟨parameter,thetaSmall index inRange,
    ⟨aLaw.supported,QProb.le_congr (QProb.equiv_refl _) actualAcceptance arranged,aLaw.uniform⟩,
    rejectMeets,rejectClose⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
