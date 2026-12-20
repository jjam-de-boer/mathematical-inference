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

/-- Find a rational odds scale on the feasible side of the rejection
budget, within a prescribed tolerance. The search stays below the given
ceiling and scales the rejected odds sum by a supplied rational factor.
For nonuniform targets the factor is the code size times the target mass
at the centre. The same search with unit factor gives the uniform case. -/
theorem exists_scaled_odds_mesh (code : Code n) (center : Word n) (listed : center ∈ code.grid.cells)
    (weights : Weights n) (ceiling : PositiveRatio) (ceilingSmall : QProb.LE ceiling.toQProb half)
    (factor : QProb) (factorCap : Nat) (bounded : QProb.LE factor (QProb.ofNat factorCap))
    (budget accuracy : QProb) (strict : budget.num < budget.den) (accuracyLive : 0 < accuracy.num)
    (endCovers : QProb.LE (code.oddsTarget budget strict) (QProb.mul factor ceiling.toQProb)) :
    ∃ parameter, QProb.LE parameter ceiling.toQProb ∧
      let rejected := Code.oddsEventSum center (Code.scaledOdds weights.prob parameter) (complement code.accept)
      let actual := code.oddsMixtureRejection (QProb.mul factor rejected)
      QProb.LE actual budget ∧ QProb.LE budget (QProb.add actual accuracy) := by
  let slope := Code.oddsSlope n
  let M := (1+factorCap*slope)*accuracy.den
  let Mpos : 0 < M := Nat.mul_pos (Nat.add_pos_left Nat.zero_lt_one _) accuracy.den_pos
  let den := M*ceiling.den
  let denPos := Nat.mul_pos Mpos ceiling.den_pos
  let theta := fun i : Nat => (⟨i*ceiling.num,den,denPos⟩ : QProb)
  let eta : QProb := ⟨ceiling.num,den,denPos⟩
  let B := fun i => Code.oddsEventSum center (Code.scaledOdds weights.prob (theta i)) (complement code.accept)
  let sample := fun i => QProb.mul factor (B i)
  have thetaCap (i : Nat) (inside : i ≤ M) : QProb.LE (theta i) ceiling.toQProb := by
    change (i*ceiling.num)*ceiling.den ≤ ceiling.num*(M*ceiling.den)
    calc
      _ = i*(ceiling.num*ceiling.den) := by ac_rfl
      _ ≤ M*(ceiling.num*ceiling.den) := Nat.mul_le_mul_right _ inside
      _ = _ := by ac_rfl
  have thetaUnit (i : Nat) (inside : i ≤ M) : QProb.LE (theta i) QProb.one :=
    QProb.le_trans (thetaCap i inside) (QProb.le_trans ceilingSmall (by decide))
  have rawZero := rejected_odds_at_zero code center listed weights (theta 0) (by change 0*ceiling.num = 0; simp)
  have startZero : QProb.Equiv (sample 0) QProb.zero := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) rawZero) ?_
    simp only [QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  have first := QProb.le_congr (QProb.equiv_symm startZero) (QProb.equiv_refl _) (QProb.zero_le (code.oddsTarget budget strict))
  have last : QProb.LE (code.oddsTarget budget strict) (sample M) := by
    have exactCeiling : QProb.Equiv ceiling.toQProb (theta M) := by
      change ceiling.num*(M*ceiling.den) = (M*ceiling.num)*ceiling.den
      ac_rfl
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _)
      (QProb.mul_congr (QProb.equiv_refl _) exactCeiling) endCovers)
      (QProb.mul_le_mul (QProb.le_refl _) (parameter_le_rejected_odds code center listed weights (theta M)
        (QProb.le_trans (thetaCap M (Nat.le_refl M)) ceilingSmall)))
  have tickBound : QProb.LE (QProb.mul factor (QProb.scale slope eta)) accuracy := by
    refine QProb.le_trans (QProb.mul_le_mul bounded (QProb.le_refl _)) ?_
    have ceilUnit := QProb.le_trans ceilingSmall (show QProb.LE half QProb.one by decide)
    have ceilNum : ceiling.num ≤ ceiling.den := num_le_den ceilUnit
    change (factorCap*(slope*ceiling.num))*accuracy.den ≤ accuracy.num*(1*(M*ceiling.den))
    have denBound : factorCap*slope*accuracy.den ≤ M := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have combined := Nat.mul_le_mul denBound ceilNum
    have widened := Nat.le_trans combined (Nat.le_mul_of_pos_left _ accuracyLive)
    simpa only [Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using widened
  have step (i : Nat) (inRange : i < M) : QProb.LE (sample (i+1)) (QProb.add (sample i) accuracy) := by
    have neighbor : QProb.Equiv (theta (i+1)) (QProb.add (theta i) eta) := by
      change QProb.Equiv (⟨(i+1)*ceiling.num,den,denPos⟩ : QProb)
        (QProb.add (⟨i*ceiling.num,den,denPos⟩ : QProb) eta)
      rw [Nat.add_mul,Nat.one_mul]
      exact QProb.equiv_symm (QProb.add_mk_same_den den denPos _ _)
    have difference : QProb.LE (theta (i+1)) (QProb.add (theta i) eta) :=
      QProb.le_congr (QProb.equiv_refl _) neighbor (QProb.le_refl _)
    have eventBound := Code.oddsEventSum_le_add center weights.prob weights.bounded
      (theta i) (theta (i+1)) eta (thetaUnit i (Nat.le_of_lt inRange)) (thetaUnit (i+1) inRange)
      difference (complement code.accept)
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _)
      (QProb.mul_le_mul (QProb.le_refl _) eventBound))
      (QProb.add_le_add (QProb.le_refl _) tickBound)
  obtain ⟨index,inRange,meets,close⟩ := code.oddsMesh_rejection_budget budget strict sample accuracy M first last step
  exact ⟨theta index,thetaCap index inRange,meets,close⟩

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
  let ceiling : PositiveRatio := ⟨1,2,by decide,by decide⟩
  have endpoint : QProb.LE (code.oddsTarget budget strict) (QProb.mul QProb.one ceiling.toQProb) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.one_mul _)) near
  obtain ⟨parameter,parameterSmall,meets,close⟩ := exists_scaled_odds_mesh code center listed weights
    ceiling (QProb.le_refl half) QProb.one 1 (QProb.le_refl _) budget tolerance strict tolerancePositive endpoint
  let odds := Code.scaledOdds weights.prob parameter
  let model := code.oddsProduct center odds listed
  let B := Code.oddsEventSum center odds (complement code.accept)
  have erase : QProb.Equiv (code.oddsMixtureRejection (QProb.mul QProb.one B)) (code.oddsMixtureRejection B) :=
    Nat.le_antisymm
      (code.oddsMixtureRejection_mono (QProb.le_congr (QProb.equiv_symm (QProb.one_mul _)) (QProb.equiv_refl _) (QProb.le_refl _)))
      (code.oddsMixtureRejection_mono (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.one_mul _)) (QProb.le_refl _)))
  have usable := scaled_lt_one weights parameter parameterSmall
  have raw := code.oddsProduct_rate_rejection center odds listed usable
  have exactReject : QProb.Equiv (code.rejection model) (code.oddsMixtureRejection (QProb.mul QProb.one B)) :=
    QProb.equiv_trans raw.2 (QProb.equiv_symm erase)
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
  exact ⟨parameter,parameterSmall,
    ⟨aLaw.supported,QProb.le_congr (QProb.equiv_refl _) actualAcceptance arranged,aLaw.uniform⟩,
    rejectMeets,rejectClose⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Distance
