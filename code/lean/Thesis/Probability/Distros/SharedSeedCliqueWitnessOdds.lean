import Thesis.Probability.Distros.SharedSeedCubicConverse
import Thesis.Probability.Distros.SharedSeedOddsCalibration
import Thesis.Probability.Distros.SharedSeedOddsPolynomial
import Thesis.Probability.FiniteProductSupportLaw

/-!
# Uniform flip odds on a maximal clique

Only the chosen coordinates can flip. Their total odds are the scalar
parameter. The accepted two-flip mass has the exact clique coefficient.
The rejection budget can be met from below by a finite rational mesh.
This avoids any assumption that the acceptance equation has a rational
root, and retains exact uniformity of the accepted law at every sample.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open MotzkinStraus FiniteProbRecord FiniteProduct

local instance cliqueWitnessDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 850000

variable {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)

/-- The nonzero odds coordinates are members of the selected largest
clique at the selected accepted word. -/
def witnessClique : List (Fin n) := (code.localClique code.bestCenter).vertices

private theorem witnessClique_clique : (code.flipGraph code.bestCenter).Clique code.witnessClique :=
  (code.localClique code.bestCenter).clique

private def vertexMass : QProb := ⟨1,code.maxFlipCliqueSize,code.maxFlipClique_positive many⟩

/-- The clique's uniform mass, extended by zeros to all coordinates. -/
def cliqueWeight (i : Fin n) : QProb :=
  if i ∈ code.witnessClique then code.vertexMass many else QProb.zero

theorem cliqueWeight_le_one (i : Fin n) : QProb.LE (code.cliqueWeight many i) QProb.one := by
  by_cases inside : i ∈ code.witnessClique
  · rw [cliqueWeight, if_pos inside]
    change 1*1 ≤ 1*code.maxFlipCliqueSize
    simpa only [Nat.one_mul] using code.maxFlipClique_positive many
  · rw [cliqueWeight, if_neg inside]
    exact QProb.zero_le _

private theorem sum_cliqueWeight_filter (rows : List (Fin n)) :
    QProb.Equiv (QProb.listSum (rows.map (code.cliqueWeight many)))
      (QProb.listSum ((rows.filter (fun i => decide (i ∈ code.witnessClique))).map (fun _ => code.vertexMass many))) := by
  induction rows with
  | nil => exact QProb.equiv_refl _
  | cons i rows ih =>
    by_cases inside : i ∈ code.witnessClique
    · simp only [List.map_cons, QProb.listSum, List.filter_cons, decide_eq_true inside, if_true]
      rw [cliqueWeight, if_pos inside]
      exact QProb.add_congr (QProb.equiv_refl _) ih
    · simp only [List.map_cons, QProb.listSum, List.filter_cons, decide_eq_false inside, Bool.false_eq_true, if_false]
      rw [cliqueWeight, if_neg inside]
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ih)
        (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))

theorem cliqueWeight_sum :
    QProb.Equiv (QProb.listSum ((List.finRange n).map (code.cliqueWeight many))) QProb.one := by
  let select := (List.finRange n).filter (fun i => decide (i ∈ code.witnessClique))
  have permutation : select.Perm code.witnessClique := by
    apply ConstructivePermutation.perm_of_nodup_mem_iff _ _ ((finRange_nodup n).filter _)
      ((code.flipGraph code.bestCenter).clique_nodup code.witnessClique_clique)
    intro i
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
  have uniform := ((code.flipGraph code.bestCenter).uniform_attains code.witnessClique
    (code.maxFlipClique_positive many) code.witnessClique_clique).1
  unfold MotzkinStraus.Graph.rationalTotal MotzkinStraus.Graph.uniform at uniform
  rw [List.map_map] at uniform
  exact QProb.equiv_trans (code.sum_cliqueWeight_filter many (List.finRange n))
    (QProb.equiv_trans (QProb.listSum_perm (permutation.map (fun _ => code.vertexMass many))) uniform)

/-- Scale the normalized vector by the total flip odds. -/
def cliqueOdds (parameter : QProb) : Fin n → QProb := scaledOdds (code.cliqueWeight many) parameter

theorem cliqueOdds_sum (parameter : QProb) :
    QProb.Equiv (QProb.listSum ((List.finRange n).map (code.cliqueOdds many parameter))) parameter := by
  have pulled := QProb.mul_listSum parameter ((List.finRange n).map (code.cliqueWeight many))
  rw [List.map_map] at pulled
  exact QProb.equiv_trans (QProb.equiv_symm pulled) (QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl _) (code.cliqueWeight_sum many)) (QProb.mul_one _))

theorem cliqueOdds_le_parameter (parameter : QProb) (i : Fin n) : QProb.LE (code.cliqueOdds many parameter i) parameter :=
  QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _) (QProb.mul_le_mul (QProb.le_refl _) (code.cliqueWeight_le_one many i))

theorem cliqueOdds_lt_one (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩) (i : Fin n) :
    QProb.LT (code.cliqueOdds many parameter i) QProb.one := by
  let r := code.cliqueOdds many parameter i
  have half := QProb.le_trans (code.cliqueOdds_le_parameter many parameter i) small
  change r.num*2 ≤ 1*r.den at half
  change r.num*1 < 1*r.den
  have pos := r.den_pos
  omega

/-- Rational witness from one biased product and deterministic
corrections to the other accepted cells. -/
def cliqueProduct (parameter : QProb) : Protocol (Word n) n :=
  code.oddsProduct code.bestCenter (code.cliqueOdds many parameter) code.bestCenter_in

/-- All exactly-one flips have weighted mass equal to the center
singleton probability times the sum of the declared odds. -/
theorem cliqueProduct_single_mass (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩) :
    let model := code.cliqueProduct many parameter
    let R := model.component code.bestCenter
    QProb.Equiv (R.probVal (membershipEvent (singleFlipWords code.bestCenter)))
      (QProb.mul (R.probVal (singletonEvent code.bestCenter)) parameter) := by
  let x := code.bestCenter
  let odds := code.cliqueOdds many parameter
  let model := code.cliqueProduct many parameter
  have equality := model.singleFlip_mass x
  change QProb.Equiv ((model.component x).probVal (membershipEvent (singleFlipWords (model.modalWord x))))
    (QProb.mul ((model.component x).probVal (singletonEvent (model.modalWord x)))
      (QProb.listSum ((List.finRange n).map (model.flipOdds x)))) at equality
  rw [show model.modalWord x = x from code.oddsProduct_mode x odds code.bestCenter_in (code.cliqueOdds_lt_one many parameter small)] at equality
  refine QProb.equiv_trans equality (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_trans ?_ (code.cliqueOdds_sum many parameter)))
  exact QProb.listSum_map_congr (List.finRange n) (model.flipOdds x) odds
    (code.oddsProduct_flipOdds x odds code.bestCenter_in (code.cliqueOdds_lt_one many parameter small))

private theorem objective_congr (graph : Graph (Fin n)) (rows : List (Fin n)) (a b : Fin n → QProb)
    (point : ∀ i ∈ rows, QProb.Equiv (a i) (b i)) :
    QProb.Equiv (graph.rationalObjective (rows.map fun i => (i,a i)))
      (graph.rationalObjective (rows.map fun i => (i,b i))) := by
  refine QProb.equiv_trans (graph.rationalObjective_edgePairs rows a) (QProb.equiv_trans ?_
    (QProb.equiv_symm (graph.rationalObjective_edgePairs rows b)))
  apply qprob_listSum_map_congr_on_mem
  intro pair listed
  rcases pair with ⟨i,j⟩
  have parts := graph.mem_edgePairs listed
  exact QProb.mul_congr (point i parts.1) (point j parts.2.1)

/-- Exact double-flip contribution from the chosen clique. All these
words are accepted and differ from the center. -/
theorem cliqueProduct_double_mass (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩) :
    let model := code.cliqueProduct many parameter
    let x := code.bestCenter
    let R := model.component x
    QProb.Equiv (R.probVal (membershipEvent (code.twoFlipWordsOn x code.witnessClique)))
      (QProb.mul (R.probVal (singletonEvent x)) (QProb.mul (QProb.mul parameter parameter) (code.maxCliqueFactor many))) := by
  let x := code.bestCenter
  let odds := code.cliqueOdds many parameter
  let model := code.cliqueProduct many parameter
  let graph := code.flipGraph x
  let rows := code.witnessClique
  have usable := code.cliqueOdds_lt_one many parameter small
  have distinct := graph.clique_nodup code.witnessClique_clique
  have first := code.twoFlip_mass_on model x rows distinct
  change QProb.Equiv ((model.component x).probVal (membershipEvent (code.twoFlipWordsOn (model.modalWord x) rows)))
    (QProb.mul ((model.component x).probVal (singletonEvent (model.modalWord x)))
      ((code.flipGraph (model.modalWord x)).rationalObjective (rows.map (fun i => (i,model.flipOdds x i))))) at first
  rw [show model.modalWord x = x from code.oddsProduct_mode x odds code.bestCenter_in usable] at first
  refine QProb.equiv_trans first (QProb.mul_congr (QProb.equiv_refl _) ?_)
  let constant := fun (_ : Fin n) => QProb.mul parameter (code.vertexMass many)
  have same := objective_congr graph rows (model.flipOdds x) constant (fun i inside => by
    have converted := code.oddsProduct_flipOdds x odds code.bestCenter_in usable i
    change QProb.Equiv (model.flipOdds x i) (QProb.mul parameter (code.cliqueWeight many i)) at converted
    rw [cliqueWeight, if_pos inside] at converted
    exact converted)
  have equality : rows.map (fun i => (i,constant i)) = MotzkinStraus.Graph.scaleWeights parameter
      (MotzkinStraus.Graph.uniform rows (code.maxFlipClique_positive many)) := by
    simp only [MotzkinStraus.Graph.scaleWeights,MotzkinStraus.Graph.uniform,List.map_map]
    rfl
  rw [equality] at same
  refine QProb.equiv_trans same (QProb.equiv_trans (graph.rationalObjective_scale _ _) ?_)
  exact QProb.mul_congr (QProb.equiv_refl _) (graph.uniform_attains rows (code.maxFlipClique_positive many) code.witnessClique_clique).2

/-- The excluded single flips imply `parameter ≤ rejected odds` at
all parameters used by the witness. The modal singleton is positive,
so cancelling it has no zero-support case. -/
theorem parameter_le_rejected_odds (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩) :
    QProb.LE parameter (oddsEventSum code.bestCenter (code.cliqueOdds many parameter) (complement code.accept)) := by
  let x := code.bestCenter
  let odds := code.cliqueOdds many parameter
  let model := code.cliqueProduct many parameter
  let R := model.component x
  let m := R.probVal (singletonEvent x)
  let B := oddsEventSum x odds (complement code.accept)
  have accepted := (code.accepts_iff x).mpr code.bestCenter_in
  have inside : QProb.LE (R.probVal (membershipEvent (singleFlipWords x))) (R.probVal (complement code.accept)) := by
    apply R.probVal_mono
    intro word inFlips
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (of_decide_eq_true inFlips)
    simp only [complement,code.flip_rejected i x accepted,Bool.not_false]
  have flag := code.cliqueOdds_lt_one many parameter small
  have mPositive : 0 < m.num := by
    apply (model.component_word_positive x x).mpr
    intro i
    rw [← congrFun (code.oddsProduct_mode x odds code.bestCenter_in flag) i]
    let p := model.chance x i
    have bound := minorMass_le_half p (model.bounded x i)
    have enough : 0 < (otherMass (minorMass p)).num := by
      change min p.num (p.den-p.num)*2 ≤ 1*p.den at bound
      change 0 < p.den-min p.num (p.den-p.num)
      have pPos := p.den_pos
      omega
    exact (QProb.equiv_num_pos_iff (modalBit_mass p (model.bounded x i))).mpr enough
  have weighted := QProb.le_congr (code.cliqueProduct_single_mass many parameter small)
    (code.oddsProduct_event_likelihood x odds code.bestCenter_in flag (complement code.accept)) inside
  have left : (QProb.mul m parameter).num*(QProb.mul m B).den =
      (m.num*m.den)*(parameter.num*B.den) := by simp only [QProb.mul]; ac_rfl
  have right : (QProb.mul m B).num*(QProb.mul m parameter).den =
      (m.num*m.den)*(B.num*parameter.den) := by simp only [QProb.mul]; ac_rfl
  change (QProb.mul m parameter).num*(QProb.mul m B).den ≤ (QProb.mul m B).num*(QProb.mul m parameter).den at weighted
  rw [left,right] at weighted
  exact Nat.le_of_mul_le_mul_left weighted (Nat.mul_pos mPositive m.den_pos)

private theorem rejection_odds_zero (parameter : QProb) (empty : parameter.num = 0) :
    QProb.Equiv (oddsEventSum code.bestCenter (code.cliqueOdds many parameter) (complement code.accept)) QProb.zero := by
  let x := code.bestCenter
  let odds := code.cliqueOdds many parameter
  let rows := (ExchangeableCountEntropy.binaryGrid n).cells.filter (complement code.accept)
  have xYes := (code.accepts_iff x).mpr code.bestCenter_in
  have term (word : Word n) (listed : word ∈ rows) : QProb.Equiv (oddsMonomial x odds word) QProb.zero := by
    have different : word ≠ x := by
      intro equal
      have no := (List.mem_filter.mp listed).2
      simp only [equal,complement,xYes,Bool.not_true] at no
      exact Bool.noConfusion no
    have mismatch : ∃ i, word i ≠ x i := by
      by_cases existsBad : ∃ i, word i ≠ x i
      · exact existsBad
      · exact False.elim (different (funext fun i => Decidable.byContradiction (fun h => existsBad ⟨i,h⟩)))
    obtain ⟨i,differentAt⟩ := mismatch
    have nought : (oddsMonomial x odds word).num = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro positive
      have bad := (qProduct_num_pos_iff n _).mp positive i
      change 0 < (if word i = x i then QProb.one else odds i).num at bad
      rw [if_neg differentAt] at bad
      change 0 < parameter.num * (code.cliqueWeight many i).num at bad
      rw [empty, Nat.zero_mul] at bad
      exact Nat.not_lt_zero _ bad
    simp only [QProb.Equiv,QProb.zero,nought,Nat.zero_mul]
  have sum := qprob_listSum_map_congr_on_mem rows (oddsMonomial x odds) (fun _ => QProb.zero) term
  have zeros (xs : List (Word n)) : QProb.Equiv (QProb.listSum (xs.map (fun _ => QProb.zero))) QProb.zero := by
    induction xs with
    | nil => exact QProb.equiv_refl _
    | cons h t ih =>
      exact QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl QProb.zero) ih) (QProb.add_zero QProb.zero)
  exact QProb.equiv_trans sum (zeros rows)

private theorem oddsTarget_le_half (budget : QProb) (small : QProb.LE budget code.quadraticRejectionRadius) :
    QProb.LE (code.oddsTarget budget (code.quadraticBudget_supported budget small)) ⟨1,2,by decide⟩ := by
  let N := code.grid.cells.length
  have pos : 1 ≤ N := code.positive
  have enough : 2*N+1 ≤ 60*N*N*(n+2) := calc
    2*N+1 ≤ 60*N := by omega
    _ = 60*N*1 := (Nat.mul_one _).symm
    _ ≤ 60*N*N := Nat.mul_le_mul_left _ pos
    _ = 60*N*N*1 := (Nat.mul_one _).symm
    _ ≤ 60*N*N*(n+2) := Nat.mul_le_mul_left _ (by omega)
  have ordered := Nat.le_trans (Nat.mul_le_mul_left budget.num enough) small
  have combined : (N*budget.num)*2+budget.num ≤ budget.den := by
    simpa only [QProb.LE,quadraticRejectionRadius,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_one,Nat.one_mul] using ordered
  change (N*budget.num)*2 ≤ 1*(budget.den-budget.num)
  omega

def cubeQ (q : QProb) : QProb := QProb.mul q (QProb.mul q q)

/-- Search a finite rational mesh on `[0,1/2]`. Every step changes
rejection by at most `epsilon³`, and the selected sample is feasible
for the at-least acceptance requirement. -/
theorem exists_cliqueProduct_rate (budget : QProb) (positive : 0 < budget.num)
    (small : QProb.LE budget code.quadraticRejectionRadius) :
    ∃ parameter, QProb.LE parameter ⟨1,2,by decide⟩ ∧
      code.Feasible (code.cliqueProduct many parameter) (otherMass budget) ∧
      QProb.LE (code.rejection (code.cliqueProduct many parameter)) budget ∧
      QProb.LE budget (QProb.add (code.rejection (code.cliqueProduct many parameter)) (cubeQ budget)) := by
  let a := oddsSlope n
  let k := budget.den*(budget.den*budget.den)
  let M := (1+a)*k
  let den := 2*M
  have Mpos : 0 < M := Nat.mul_pos (by omega) (Nat.mul_pos budget.den_pos (Nat.mul_pos budget.den_pos budget.den_pos))
  have denPos := Nat.mul_pos Nat.zero_lt_two Mpos
  let theta := fun i : Nat => (⟨i,den,denPos⟩ : QProb)
  let eta : QProb := ⟨1,den,denPos⟩
  let B := fun i => oddsEventSum code.bestCenter (code.cliqueOdds many (theta i)) (complement code.accept)
  have thetaSmall (i : Nat) (inside : i ≤ M) : QProb.LE (theta i) ⟨1,2,by decide⟩ := by
    change i*2 ≤ 1*(2*M)
    simpa only [Nat.one_mul,Nat.mul_comm] using Nat.mul_le_mul_right 2 inside
  have thetaUnit (i : Nat) (inside : i ≤ M) : QProb.LE (theta i) QProb.one :=
    QProb.le_trans (thetaSmall i inside) (by decide)
  have first := QProb.le_congr (QProb.equiv_symm (code.rejection_odds_zero many (theta 0) rfl)) (QProb.equiv_refl _)
    (QProb.zero_le (code.oddsTarget budget (code.quadraticBudget_supported budget small)))
  have last : QProb.LE (code.oddsTarget budget (code.quadraticBudget_supported budget small)) (B M) := by
    have exactHalf : QProb.Equiv (⟨1,2,by decide⟩ : QProb) (theta M) := by
      change 1*(2*M) = M*2
      rw [Nat.one_mul, Nat.mul_comm]
    exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) exactHalf (code.oddsTarget_le_half budget small))
      (code.parameter_le_rejected_odds many (theta M) (thetaSmall M (Nat.le_refl M)))
  have accuracy : QProb.LE (QProb.scale a eta) (cubeQ budget) := by
    change (a*1)*k ≤ (budget.num*(budget.num*budget.num))*(2*M)
    have step : a ≤ 2*(1+a) := by omega
    have enough : a*k ≤ 2*M := by
      simpa only [M,Nat.mul_assoc] using Nat.mul_le_mul_right k step
    have mult : 1 ≤ budget.num*(budget.num*budget.num) :=
      Nat.mul_pos positive (Nat.mul_pos positive positive)
    exact Nat.le_trans (by simpa only [Nat.mul_one] using enough)
      (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2*M) mult)
  have meshBound (i : Nat) (inRange : i < M) : QProb.LE (B (i+1)) (QProb.add (B i) (cubeQ budget)) := by
    have neighbor : QProb.Equiv (theta (i+1)) (QProb.add (theta i) eta) :=
      QProb.equiv_symm (QProb.add_mk_same_den den denPos i 1)
    have difference : QProb.LE (theta (i+1)) (QProb.add (theta i) eta) :=
      QProb.le_congr (QProb.equiv_refl _) neighbor (QProb.le_refl _)
    have eventBound := oddsEventSum_le_add code.bestCenter (code.cliqueWeight many) (code.cliqueWeight_le_one many)
      (theta i) (theta (i+1)) eta (thetaUnit i (Nat.le_of_lt inRange)) (thetaUnit (i+1) inRange)
      difference (complement code.accept)
    exact QProb.le_trans eventBound (QProb.add_le_add (QProb.le_refl _) accuracy)
  obtain ⟨index, inRange, meets, close⟩ := code.oddsMesh_rejection_budget budget
    (code.quadraticBudget_supported budget small) B (cubeQ budget) M first last meshBound
  let parameter := theta index
  let model := code.cliqueProduct many parameter
  have usable := code.cliqueOdds_lt_one many parameter (thetaSmall index inRange)
  have raw := code.oddsProduct_rate_rejection code.bestCenter (code.cliqueOdds many parameter) code.bestCenter_in usable
  have exactReject : QProb.Equiv (code.rejection model) (code.oddsMixtureRejection (B index)) := raw.2
  have rejectMeets := QProb.le_congr (QProb.equiv_symm exactReject) (QProb.equiv_refl _) meets
  have rejectClose := QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr (QProb.equiv_symm exactReject) (QProb.equiv_refl _)) close
  have aLaw := code.oddsProduct_feasible code.bestCenter (code.cliqueOdds many parameter) code.bestCenter_in usable
  have dlaw := model.proposal.probVal_le_one (complement code.accept)
  have bunit : QProb.LE budget QProb.one := by
    change budget.num*1 ≤ 1*budget.den
    simpa only [Nat.mul_one,Nat.one_mul] using Nat.le_of_lt (code.quadraticBudget_supported budget small)
  have arranged := otherMass_antitone rejectMeets dlaw bunit
  have actualAcceptance : QProb.Equiv (otherMass (code.rejection model)) (model.proposal.probVal code.accept) := by
    let R := model.proposal
    change (R.den-(code.rejection model).num)*R.den = (R.probVal code.accept).num*R.den
    have total := eventMass_add_complement R.atoms code.accept
    rw [R.total_mass] at total
    change (R.probVal code.accept).num+(code.rejection model).num = R.den at total
    exact congrArg (·*R.den) (by omega)
  exact ⟨parameter,thetaSmall index inRange,
    ⟨aLaw.supported, QProb.le_congr (QProb.equiv_refl _) actualAcceptance arranged, aLaw.uniform⟩,
    rejectMeets,rejectClose⟩

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
