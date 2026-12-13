import Thesis.Probability.Distros.SharedSeedNonuniformWitness
import Thesis.Probability.Distros.EntropyMixture
import Thesis.Probability.Distros.CrossEntropy

/-!
# Entropy saving of the one-flip witness for a nonuniform law

Against a positive reference target, cross entropy is affine in the
witness's seed law. Splitting the exact saving into its linear term and
a KL residual gives a reusable identity without any log approximation.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance nonuniformSavingWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (code : Code n) (favoured : Word n)
    (rate : QProb) (positive : 0 < rate.num) (bounded : QProb.LE rate QProb.one)

variable (target : Distro (Word n)) (targetSupport : target.AlmostSurely (fun z => z ∈ code.grid.cells))
    (favouredLive : 0 < (target.pmf favoured).num)

private def rejectionPoint (favoured : Word n) : Distro (Word n) :=
  ⟨{
    atoms := [(favoured,1)]
    den := 1
    den_pos := Nat.zero_lt_one
    total_mass := rfl
  }⟩

private theorem rejectionPoint_support (listed : favoured ∈ code.grid.cells) :
    (rejectionPoint favoured).AlmostSurely (fun z => z ∈ code.grid.cells) := by
  intro entry there _
  rcases List.mem_cons.mp there with rfl | impossible
  · exact listed
  · cases impossible

private theorem rejectionPoint_pmf (z : Word n) :
    (rejectionPoint favoured).pmf z = if z = favoured then QProb.one else QProb.zero := by
  by_cases same : z = favoured
  · subst z
    simp only [rejectionPoint,Distro.pmf,probVal,eventMass,singletonEvent,decide_true,if_true,Nat.add_zero]
    rfl
  · simp only [rejectionPoint,Distro.pmf,probVal,eventMass,singletonEvent,decide_eq_false (Ne.symm same),
      Bool.false_eq_true,if_false,if_neg same]
    rfl

private theorem rejectionPoint_cross (listed : favoured ∈ code.grid.cells)
    (allPositive : target.GridPositive code.grid) :
    ExactLog.Equiv ((rejectionPoint favoured).crossEntropy target code.grid
      (rejectionPoint_support code favoured listed) targetSupport allPositive)
      (ExactLog.log (PositiveRatio.inv ⟨(target.pmf favoured).num,(target.pmf favoured).den,
        allPositive favoured listed,(target.pmf favoured).den_pos⟩)) := by
  let score := ExactLog.log (PositiveRatio.inv ⟨(target.pmf favoured).num,(target.pmf favoured).den,
    allPositive favoured listed,(target.pmf favoured).den_pos⟩)
  have terms := ExactLog.listSum_map_congr code.grid.cells.attach
    (fun z => crossEntropyTerm ((rejectionPoint favoured).pmf z.val) (target.pmf z.val) (allPositive z.val z.property))
    (fun z => if z.val = favoured then score else ExactLog.zero) (fun cell _ => by
      obtain ⟨z,member⟩ := cell
      change ExactLog.Equiv (crossEntropyTerm ((rejectionPoint favoured).pmf z) (target.pmf z)
        (allPositive z member)) (if z = favoured then score else ExactLog.zero)
      rw [rejectionPoint_pmf]
      by_cases same : z = favoured
      · subst z
        simp only [if_true,crossEntropyTerm,ExactLog.scaleRatio_one,score]
        exact ExactLog.equiv_refl _
      · simp only [if_neg same,crossEntropyTerm]
        exact ExactLog.scaleRatio_zero_weight _)
  rw [List.attach_map_val (f := fun z => if z = favoured then score else ExactLog.zero)] at terms
  refine ExactLog.equiv_trans terms ?_
  have singleton (cells : List (Word n)) (distinct : cells.Nodup) (inCells : favoured ∈ cells) :
      ExactLog.Equiv (ExactLog.listSum (cells.map (fun z => if z = favoured then score else ExactLog.zero))) score := by
    induction cells with
    | nil => cases inCells
    | cons word tail ih =>
      have nodup := List.nodup_cons.mp distinct
      by_cases same : word = favoured
      · subst word
        have empty := ExactLog.listSum_map_congr tail (fun z => if z = favoured then score else ExactLog.zero) (fun _ => ExactLog.zero) (fun z inTail => by
          have different : z ≠ favoured := fun same => nodup.1 (same ▸ inTail)
          change ExactLog.Equiv (if z = favoured then score else ExactLog.zero) ExactLog.zero
          rw [if_neg different]
          exact ExactLog.equiv_refl _)
        have vanish (xs : List (Word n)) : ExactLog.listSum (xs.map (fun _ => ExactLog.zero)) = ExactLog.zero := by
          induction xs with
          | nil => rfl
          | cons z rest induct => simp only [List.map_cons,ExactLog.listSum,induct,ExactLog.zero_add]
        rw [vanish] at empty
        simp only [List.map_cons,if_true,ExactLog.listSum]
        exact ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _) empty) (by
          rw [ExactLog.add_zero]; exact ExactLog.equiv_refl _)
      · have member := (List.mem_cons.mp inCells).resolve_left (Ne.symm same)
        simp only [List.map_cons,if_neg same,ExactLog.listSum,ExactLog.zero_add]
        exact ih nodup.2 member
  exact singleton code.grid.cells code.grid.distinct listed

/-- The linear term in the saving is the positive-cell log score
`H(q) + log₂(q_x)`. The equality isolates exactly the residual KL
divergence of the witness seed from the target. For a heaviest cell,
the slope is the coefficient `log₂(max q) - Σ q_y log₂(q_y)`.
The statement has no positive lower bound on the rejection budget. -/
theorem nonuniformOneFlip_saving_identity (listed : favoured ∈ code.grid.cells) (pivot : Fin n)
    (allPositive : target.GridPositive code.grid) :
    let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
    let H := target.entropy code.grid targetSupport
    let atCell := ExactLog.log ⟨(target.pmf favoured).num,(target.pmf favoured).den,favouredLive,(target.pmf favoured).den_pos⟩
    ExactLog.Equiv (ExactLog.sub H model.cost)
      (ExactLog.add (ExactLog.scaleRatio (otherMass rate) (ExactLog.add H atCell))
        (model.seed.relativeEntropy target code.grid model.support targetSupport allPositive)) := by
  let model := nonuniformOneFlip code favoured rate positive bounded target targetSupport favouredLive listed pivot
  let H := target.entropy code.grid targetSupport
  let atCell := ExactLog.log ⟨(target.pmf favoured).num,(target.pmf favoured).den,favouredLive,(target.pmf favoured).den_pos⟩
  let point := rejectionPoint favoured
  let left := rate.num
  let right := rate.den-rate.num
  have total : left+right = rate.den :=
    Nat.add_comm _ _ |>.trans (Nat.sub_add_cancel (num_le_den bounded))
  have pos : 0 < left+right := total.symm ▸ rate.den_pos
  let mixture := target.mixture point left right pos
  let mixtureSupport := target.mixture_support point left right pos _ targetSupport
    (rejectionPoint_support code favoured listed)
  have r : QProb.Equiv (⟨left,left+right,pos⟩ : QProb) rate := by
    change left*rate.den = left*(left+right)
    rw [total]
  have s : QProb.Equiv (⟨right,left+right,pos⟩ : QProb) (otherMass rate) := by
    change right*rate.den = right*(left+right)
    rw [total]
  have pmf (z : Word n) : QProb.Equiv (model.seed.pmf z) (mixture.pmf z) := by
    refine QProb.equiv_trans (nonuniformOneFlip_seed_pmf code favoured rate positive bounded target targetSupport
      favouredLive listed pivot z) (QProb.equiv_symm (QProb.equiv_trans (target.mixture_pmf point left right pos z) ?_))
    apply QProb.add_congr (QProb.mul_congr r (QProb.equiv_refl _))
    change QProb.Equiv _ _
    rw [show point.pmf z = _ from rejectionPoint_pmf favoured z]
    by_cases same : z = favoured
    · simp only [if_pos same]
      exact QProb.equiv_trans (QProb.mul_one _) s
    · simp only [if_neg same,QProb.Equiv,QProb.mul,QProb.zero,Nat.mul_zero,Nat.zero_mul]
  let cross := model.seed.crossEntropy target code.grid model.support targetSupport allPositive
  have transport : ExactLog.Equiv cross
      (mixture.crossEntropy target code.grid mixtureSupport targetSupport allPositive) :=
    ExactLog.listSum_map_congr _ _ _ (fun cell _ => crossEntropyTerm_congr (pmf cell.val)
      (QProb.equiv_refl _) _ _)
  have raw := target.crossEntropy_mixture point target code.grid targetSupport
    (rejectionPoint_support code favoured listed) targetSupport allPositive left right pos
  have self := target.crossEntropy_self code.grid targetSupport allPositive
  have changePoint := rejectionPoint_cross code favoured target targetSupport listed allPositive
  have pointScore : ExactLog.Equiv (point.crossEntropy target code.grid (rejectionPoint_support code favoured listed)
      targetSupport allPositive) (ExactLog.neg atCell) := by
    dsimp only [atCell]
    rw [← ExactLog.log_inv]
    exact changePoint
  let a := ExactLog.scaleRatio rate H
  let b := ExactLog.scaleRatio (otherMass rate) H
  let c := ExactLog.scaleRatio (otherMass rate) atCell
  have crossValue : ExactLog.Equiv cross (ExactLog.add a (ExactLog.neg c)) := by
    rw [← ExactLog.scaleRatio_neg]
    exact ExactLog.equiv_trans transport (ExactLog.equiv_trans raw
      (ExactLog.add_congr (ExactLog.scaleRatio_congr r self) (ExactLog.scaleRatio_congr s pointScore)))
  have split : ExactLog.Equiv H (ExactLog.add a b) := by
    exact ExactLog.equiv_symm (ExactLog.equiv_trans
      (ExactLog.add_congr (ExactLog.scaleRatio_weight_congr (QProb.equiv_symm r) H)
        (ExactLog.scaleRatio_weight_congr (QProb.equiv_symm s) H))
      (ExactLog.convexPair_constant left right pos H))
  have linear := ExactLog.scaleRatio_add_value (otherMass rate) H atCell
  have div := model.seed.relativeEntropy_cross_sub target code.grid model.support targetSupport allPositive
  have algebra : ExactLog.Equiv (ExactLog.add a b)
      (ExactLog.add (ExactLog.add a (ExactLog.neg c)) (ExactLog.add b c)) := by
    rw [ExactLog.add_assoc]
    refine ExactLog.add_congr (ExactLog.equiv_refl _) ?_
    have moved := ExactLog.add_left_comm (ExactLog.neg c) b c
    exact ExactLog.equiv_symm (ExactLog.equiv_trans moved
      (ExactLog.equiv_trans (ExactLog.add_congr (ExactLog.equiv_refl _)
        (ExactLog.equiv_trans (ExactLog.add_comm _ _) (ExactLog.add_neg c))) (by
        rw [ExactLog.add_zero]; exact ExactLog.equiv_refl _)))
  have exactCross : ExactLog.Equiv (ExactLog.sub H cross) (ExactLog.add b c) :=
    ExactLog.sub_eq_of_add (ExactLog.equiv_trans split
      (ExactLog.equiv_trans algebra (ExactLog.add_congr (ExactLog.equiv_symm crossValue) (ExactLog.equiv_refl _))))
  have joined : ExactLog.Equiv (ExactLog.sub H model.cost)
      (ExactLog.add (ExactLog.sub H cross) (ExactLog.sub cross model.cost)) := by
    rw [ExactLog.sub,ExactLog.sub,ExactLog.sub,ExactLog.add_assoc]
    refine ExactLog.add_congr (ExactLog.equiv_refl _) ?_
    rw [← ExactLog.add_assoc]
    exact ExactLog.equiv_symm (ExactLog.equiv_trans
      (ExactLog.add_congr (ExactLog.equiv_trans (ExactLog.add_comm _ _) (ExactLog.add_neg cross)) (ExactLog.equiv_refl _))
      (by rw [ExactLog.zero_add]; exact ExactLog.equiv_refl _))
  exact ExactLog.equiv_trans joined (ExactLog.add_congr (ExactLog.equiv_trans exactCross (ExactLog.equiv_symm linear))
    (ExactLog.equiv_symm div))


end Thesis.Probability.Distros.SharedSeedAcceptance.Code
