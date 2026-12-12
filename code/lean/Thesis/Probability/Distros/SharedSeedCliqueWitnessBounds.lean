import Thesis.Probability.Distros.SharedSeedCliqueWitnessLedger

/-!
The witness has one non-deterministic product. Its single flips are
rejected, with weighted mass `h t`, where `h` is the weighted center
mass. The remaining rejected mass and all moved accepted mass require
at least two coordinate errors. Since `h = (1-delta)/N`, the component
has weight at least `1/(2N)` in the range of interest. That controls
its squared conditional rejection by a constant times `delta²`.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance cliqueWitnessBoundsDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

set_option maxHeartbeats 850000

variable {n : Nat} (code : Code n) (many : 2 ≤ code.grid.cells.length)
  (parameter : QProb) (small : QProb.LE parameter ⟨1,2,by decide⟩)

local notation "model" => code.cliqueProduct many parameter
local notation "center" => code.bestCenter
local notation "delta" => code.rejection model
local notation "h" => code.witnessCenterMass many parameter

private def ds (d : QProb) := QProb.mul d d

/-- The witness's two-error count bound after weighting the nontrivial
component by its seed mass. -/
def witnessTransferConstant : Nat := n*n*(2*code.grid.cells.length)

theorem witnessTransferConstant_le : code.witnessTransferConstant ≤ code.quadraticTransferConstant := by
  let N := code.grid.cells.length
  have small : n*n*(2*N) ≤ n*n*(4*N) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  exact Nat.le_trans small (Nat.le_add_left _ _)

private theorem hBalance {threshold : QProb} (fit : code.Feasible model threshold) :
    QProb.Equiv (QProb.add (QProb.scale code.grid.cells.length h) delta) QProb.one := by
  have scale : QProb.Equiv (QProb.scale code.grid.cells.length h)
      (QProb.mul (QProb.ofNat code.grid.cells.length) (code.baseline model)) := by
    refine QProb.equiv_trans ?_ (QProb.mul_congr (QProb.equiv_refl _) (code.witnessCenterMass_eq many parameter fit))
    simp only [QProb.Equiv,QProb.scale,QProb.mul,QProb.ofNat,Nat.one_mul]
  exact QProb.equiv_trans (QProb.add_congr scale (QProb.equiv_refl _)) (code.baseline_complement model)

private theorem hFloor {threshold : QProb} (fit : code.Feasible model threshold)
    (half : QProb.LE delta ⟨1,2,by decide⟩) :
    QProb.LE ⟨1,2*code.grid.cells.length,Nat.mul_pos Nat.zero_lt_two code.positive⟩ h := by
  have readout : QProb.LE ⟨1,2,by decide⟩ (QProb.scale code.grid.cells.length h) := by
    apply le_cancel_common (c := delta)
    have first : QProb.LE (QProb.add ⟨1,2,by decide⟩ delta) (QProb.add ⟨1,2,by decide⟩ ⟨1,2,by decide⟩) :=
      QProb.add_le_add (QProb.le_refl _) half
    exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (code.hBalance many parameter fit))
      (QProb.le_congr (QProb.equiv_refl _) (by decide) first)
  change 1*(h).den ≤ (h).num*(2*code.grid.cells.length)
  simpa only [QProb.LE,QProb.scale,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using readout

include small in
private theorem weighted_two_errors {threshold : QProb} (fit : code.Feasible model threshold)
    (half : QProb.LE delta ⟨1,2,by decide⟩) (event : Event (Word n))
    (errors : ∀ word, event word = true →
      ∃ i j : Fin n, i ≠ j ∧ word i ≠ center i ∧ word j ≠ center j) :
    QProb.LE (QProb.mul ((model).seed.pmf center) (((model).component center).probVal event))
      (QProb.scale code.witnessTransferConstant (ds delta)) := by
  let N := code.grid.cells.length
  let p := (model).seed.pmf center
  let R := (model).component center
  let r := R.probVal (complement code.accept)
  let floor : QProb := ⟨1,2*N,Nat.mul_pos Nat.zero_lt_two code.positive⟩
  let cap := QProb.scale (2*N) delta
  have centerMode : (model).modalWord center = center := code.oddsProduct_mode center (code.cliqueOdds many parameter) code.bestCenter_in
    (code.cliqueOdds_lt_one many parameter small)
  have massBelow : QProb.LE h p := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
    (QProb.mul_le_mul (QProb.le_refl _) (R.probVal_le_one (singletonEvent center)))
  have weight := QProb.le_trans (code.hFloor many parameter fit half) massBelow
  have conditional := code.component_rejection_le model center code.bestCenter_in floor Nat.zero_lt_one weight
  have sameCap : QProb.Equiv (QProb.div delta floor Nat.zero_lt_one) cap := by
    simp only [floor,cap,QProb.Equiv,QProb.div,QProb.scale,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have major : QProb.LE r cap := QProb.le_congr (QProb.equiv_refl _) sameCap conditional
  have inter := code.cliqueProduct_rejection_mass many parameter
  have weighted : QProb.LE (QProb.mul p r) delta := QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm inter) (QProb.le_refl _)
  have soft := (model).two_error_event_le_square center code.accept code.flip_rejected event (by
    intro word found
    rw [centerMode]
    exact errors word found)
  have comparison := QProb.mul_le_mul (QProb.le_refl p) soft
  have shape : QProb.Equiv (QProb.mul p (QProb.scale (n*n) (QProb.mul r r)))
      (QProb.scale (n*n) (QProb.mul r (QProb.mul p r))) := by
    simp only [QProb.Equiv,QProb.mul,QProb.scale,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have result := QProb.scale_le_scale (n*n) (QProb.mul_le_mul major weighted)
  refine QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) shape comparison)
    (QProb.le_congr (QProb.equiv_refl _) ?_ result)
  simp only [cap,witnessTransferConstant,N,ds,QProb.Equiv,QProb.mul,QProb.scale,Nat.mul_assoc]

include small in
/-- Total transfer and excess rejection over the single flips are
both at most `B delta²`. The nominal phase variable `h*t` is below
actual rejection, even at zero. -/
theorem cliqueProduct_second_order {threshold : QProb} (fit : code.Feasible model threshold)
    (half : QProb.LE delta ⟨1,2,by decide⟩) :
    let t := QProb.mul h parameter
    let error := QProb.scale code.witnessTransferConstant (ds delta)
    QProb.LE (code.transfer model) error ∧ QProb.LE t delta ∧ QProb.LE delta (QProb.add t error) := by
  let transfer := fun w => code.accept w && decide (w ≠ center)
  let single := membershipEvent (singleFlipWords center)
  let rest := fun w => !code.accept w && !single w
  let R := (model).component center
  let p := (model).seed.pmf center
  let B := QProb.scale code.witnessTransferConstant (ds delta)
  have acceptCenter := (code.accepts_iff center).mpr code.bestCenter_in
  have tBound : QProb.LE (code.transfer model) B := by
    refine QProb.le_congr (QProb.equiv_symm (code.cliqueProduct_transfer_mass many parameter small)) (QProb.equiv_refl _)
      (code.weighted_two_errors many parameter small fit half transfer ?_)
    intro word landed
    have parts := Bool.and_eq_true_iff.mp landed
    exact two_different code.accept code.flip_rejected center word acceptCenter parts.1 (of_decide_eq_true parts.2)
  have rejected (w : Word n) (found : single w = true) : code.accept w = false := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (of_decide_eq_true found)
    exact code.flip_rejected i center acceptCenter
  have included := R.probVal_mono single (complement code.accept) (fun w found => by
    simp only [complement,rejected w found,Bool.not_false])
  have singles : QProb.Equiv (QProb.mul p (R.probVal single)) (QProb.mul h parameter) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (code.cliqueProduct_single_mass many parameter small))
      (QProb.equiv_symm (QProb.mul_assoc _ _ _))
  have under : QProb.LE (QProb.mul h parameter) delta := QProb.le_congr singles
    (QProb.equiv_symm (code.cliqueProduct_rejection_mass many parameter))
      (QProb.mul_le_mul (QProb.le_refl _) included)
  have disjointParts : disjoint single rest := by
    intro word left right
    have second := (Bool.and_eq_true_iff.mp right).2
    rw [left] at second
    exact Bool.noConfusion second
  have allRejected : union single rest = complement code.accept := by
    funext w
    cases check : single w
    · simp [union,rest,check,complement]
    · simp [union,rest,check,complement,rejected w check]
  have massSplit := R.probVal_union_disjoint single rest disjointParts
  rw [allRejected] at massSplit
  have restSmall := code.weighted_two_errors many parameter small fit half rest (fun word found => by
    have both := Bool.and_eq_true_iff.mp found
    have away : word ≠ center := fun same => by
      subst word
      rw [acceptCenter] at both
      exact Bool.noConfusion both.1
    have absent (i : Fin n) : word ≠ flipAt i center := by
      intro equal
      have present : single word = true := decide_eq_true (by rw [equal]; exact List.mem_map_of_mem (List.mem_finRange i))
      rw [present] at both
      exact Bool.noConfusion both.2
    exact requires_two_errors center word away absent)
  have whole := QProb.equiv_trans (code.cliqueProduct_rejection_mass many parameter) (QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl _) massSplit) (QProb.equiv_trans (QProb.mul_add_distrib _ _ _)
      (QProb.add_congr singles (QProb.equiv_refl _))))
  exact ⟨tBound,under,QProb.le_congr (QProb.equiv_symm whole) (QProb.equiv_refl _)
    (QProb.add_le_add (QProb.le_refl _) restSmall)⟩


private theorem square_near {a d e : QProb} (below : QProb.LE a d) (close : QProb.LE d (QProb.add a e)) :
    QProb.LE (ds d) (QProb.add (ds a) (QProb.scale 2 (QProb.mul e d))) := by
  have step₁ := QProb.mul_le_mul close (QProb.le_refl d)
  have split₁ := QProb.le_congr (QProb.equiv_refl _) (QProb.add_mul_distrib _ _ _) step₁
  have step₂ := QProb.mul_le_mul (QProb.le_refl a) close
  have split₂ := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_add_distrib _ _ _) step₂
  have both := QProb.le_trans split₁ (QProb.add_le_add (QProb.le_trans split₂
    (QProb.add_le_add (QProb.le_refl _) (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_comm _ _)
      (QProb.mul_le_mul below (QProb.le_refl e))))) (QProb.le_refl _))
  have twice : QProb.Equiv (QProb.add (QProb.mul e d) (QProb.mul e d)) (QProb.scale 2 (QProb.mul e d)) := by
    refine QProb.equiv_trans (QProb.add_mk_same_den _ (QProb.mul e d).den_pos _ _) ?_
    simp only [QProb.Equiv,QProb.scale,QProb.mul,Nat.two_mul]
  exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_assoc _ _ _)
    (QProb.add_congr (QProb.equiv_refl _) twice)) both

/-- Cubic allowance in the lower bound on accepted transfer from
one occupied rejecting fibre. -/
def witnessTransferError : Nat := code.grid.cells.length*(2*code.witnessTransferConstant)

include small in
/-- The selected clique supplies the leading accepted transfer.
The error is cubic in actual rejection and independent of the
rational parameter's denominator. -/
theorem cliqueProduct_transfer_lower {threshold : QProb} (fit : code.Feasible model threshold)
    (half : QProb.LE delta ⟨1,2,by decide⟩) :
    QProb.LE (QProb.mul (code.maxCliqueFactor many) (QProb.scale code.grid.cells.length (ds delta)))
      (QProb.add (code.transfer model) (QProb.scale code.witnessTransferError (cubeQ delta))) := by
  let N := code.grid.cells.length
  let L := code.maxCliqueFactor many
  let a := QProb.mul h parameter
  let e := QProb.scale code.witnessTransferConstant (ds delta)
  let p := (model).seed.pmf center
  let R := (model).component center
  let moved := fun w => code.accept w && decide (w ≠ center)
  obtain ⟨_,below,close⟩ := code.cliqueProduct_second_order many parameter small fit half
  have included := R.probVal_mono (membershipEvent (code.twoFlipWordsOn center code.witnessClique)) moved (fun w listed => by
    obtain ⟨accepted,apart⟩ := code.twoFlipWordsOn_accepted code.witnessClique (of_decide_eq_true listed)
    simp only [moved,accepted,decide_eq_true apart,Bool.and_self])
  have first := QProb.mul_le_mul (QProb.le_refl p) included
  have shape : QProb.Equiv (QProb.mul p (R.probVal (membershipEvent (code.twoFlipWordsOn center code.witnessClique))))
      (QProb.mul L (QProb.mul h (ds parameter))) := by
    refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (code.cliqueProduct_double_mass many parameter small)) ?_
    simp only [witnessCenterMass,p,L,ds,QProb.Equiv,QProb.mul]
    ac_rfl
  have actual := QProb.le_congr shape (QProb.equiv_symm (code.cliqueProduct_transfer_mass many parameter small)) first
  have unit : QProb.LE (QProb.scale N h) QProb.one := QProb.le_trans (QProb.le_add_left _ _)
    (QProb.le_congr (QProb.equiv_refl _) (code.hBalance many parameter fit) (QProb.le_refl _))
  have scaled : QProb.LE (QProb.scale N (ds a)) (QProb.mul h (ds parameter)) := by
    have big := QProb.mul_le_mul unit (QProb.le_refl (QProb.mul h (ds parameter)))
    refine QProb.le_congr ?_ (QProb.one_mul _) big
    simp only [ds,a,QProb.Equiv,QProb.mul,QProb.scale]
    ac_rfl
  have Lunit : QProb.LE L QProb.one := by
    change (code.maxFlipCliqueSize-1)*1 ≤ 1*(2*code.maxFlipCliqueSize)
    omega
  have raised := QProb.mul_le_mul (QProb.le_refl L) (QProb.scale_le_scale N (square_near below close))
  have spread : QProb.Equiv (QProb.mul L (QProb.scale N (QProb.add (ds a) (QProb.scale 2 (QProb.mul e delta)))))
      (QProb.add (QProb.mul L (QProb.scale N (ds a))) (QProb.mul L (QProb.scale N (QProb.scale 2 (QProb.mul e delta))))) :=
    QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (QProb.scale_add _ _ _)) (QProb.mul_add_distrib _ _ _)
  have other := QProb.mul_le_mul Lunit (QProb.le_refl (QProb.scale N (QProb.scale 2 (QProb.mul e delta))))
  have reshaped : QProb.Equiv (QProb.scale N (QProb.scale 2 (QProb.mul e delta)))
      (QProb.scale code.witnessTransferError (cubeQ delta)) := by
    simp only [e,N,witnessTransferError,ds,cubeQ,QProb.Equiv,QProb.mul,QProb.scale,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
  exact QProb.le_trans (QProb.le_congr (QProb.equiv_refl _) spread raised)
    (QProb.add_le_add (QProb.le_trans (QProb.mul_le_mul (QProb.le_refl L) scaled) actual)
      (QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.one_mul _) reshaped) other))

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
