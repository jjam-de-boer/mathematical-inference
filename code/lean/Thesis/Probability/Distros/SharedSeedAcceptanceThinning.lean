import Thesis.Probability.Distros.SharedSeedCode
import Thesis.Probability.Distros.SharedSeedBinaryEntropy

/-!
# Thinning through a zero coordinate

When every accepted word has its terminal bit zero, lowering the chance
of zero on that coordinate by a common factor multiplies all accepted
singleton masses by that factor. The seed law, its entropy, and every
other local Bernoulli row are kept literally. Thus a lower acceptance
threshold can be analyzed at equality without restricting the oracle's
feasible protocols.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance wordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat}

namespace Protocol

/-- Thin the false outcome of the last coordinate. The constructor still
uses conditionally independent coordinates, including when a seed row is
deterministic or has zero seed mass. -/
def thinLast (model : Protocol Z (n+1)) (factor : QProb) : Protocol Z (n+1) where
  seed := model.seed
  grid := model.grid
  support := model.support
  chance z i :=
    if earlier : i.val < n then model.chance z (Fin.castSucc ⟨i.val,earlier⟩)
    else otherMass (QProb.mul factor (otherMass (model.chance z (Fin.last n))))
  bounded z i := by
    split
    · exact model.bounded z _
    · exact otherMass_bounded _

private theorem thinLast_chance_castSucc (model : Protocol Z (n+1)) (factor : QProb)
    (z : Z) (i : Fin n) : (model.thinLast factor).chance z i.castSucc = model.chance z i.castSucc := by
  simp only [thinLast,Fin.val_castSucc,dif_pos i.isLt]

private theorem thinLast_chance_last (model : Protocol Z (n+1)) (factor : QProb) (z : Z) :
    (model.thinLast factor).chance z (Fin.last n) =
      otherMass (QProb.mul factor (otherMass (model.chance z (Fin.last n)))) := by
  simp only [thinLast,Fin.val_last,Nat.lt_irrefl,dif_neg,not_false_eq_true]

@[simp] theorem thinLast_cost (model : Protocol Z (n+1)) (factor : QProb) :
    (model.thinLast factor).cost = model.cost := rfl

private theorem falseCell (p : QProb) (bounded : QProb.LE p QProb.one) :
    (QProb.bernoulliRecord p bounded).probVal (singletonEvent false) = otherMass p := by
  simp only [QProb.bernoulliRecord,bernoulliDistro,probVal,eventMass,singletonEvent,
    show decide (true = false) = false from decide_eq_false Bool.noConfusion,decide_true,
    Bool.false_eq_true,if_false,if_true,Nat.add_zero,otherMass,
    Nat.sub_add_cancel (num_le_den bounded)]

/-- Every singleton using the false terminal bit is scaled by the same
factor, including singletons that were already null. -/
theorem thinLast_component (model : Protocol Z (n+1)) (factor : QProb)
    (within : QProb.LE factor QProb.one) (z : Z) (w : Word (n+1))
    (gateZero : w (Fin.last n) = false) :
    QProb.Equiv (((model.thinLast factor).component z).probVal (singletonEvent w))
      (QProb.mul factor ((model.component z).probVal (singletonEvent w))) := by
  let row := fun (model : Protocol Z (n+1)) i =>
    (QProb.bernoulliRecord (model.chance z i) (model.bounded z i)).probVal (singletonEvent (w i))
  refine QProb.equiv_trans ((model.thinLast factor).component_word z w) ?_
  refine QProb.equiv_trans ?_ (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm (model.component_word z w)))
  change QProb.Equiv (qProduct (n+1) (row (model.thinLast factor)))
    (QProb.mul factor (qProduct (n+1) (row model)))
  rw [qProduct,qProduct]
  have front : ∀ i : Fin n, row (model.thinLast factor) i.castSucc = row model i.castSucc := by
    intro i
    simp only [row,thinLast_chance_castSucc]
  rw [show (fun i : Fin n => row (model.thinLast factor) i.castSucc) = _ from funext front]
  have last : row (model.thinLast factor) (Fin.last n) = QProb.mul factor (row model (Fin.last n)) := by
    simp only [row,gateZero,falseCell,thinLast_chance_last]
    exact otherMass_involutive _
      (QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one QProb.one)
        (QProb.mul_le_mul within (otherMass_bounded _)))
  rw [last]
  exact QProb.mul_assoc _ _ _

/-- The factor is outside the seed mixture. It is the same at every
label, even though its effect on the gate row can vary by label. -/
theorem thinLast_singleton (model : Protocol Z (n+1)) (factor : QProb)
    (within : QProb.LE factor QProb.one) (w : Word (n+1)) (gateZero : w (Fin.last n) = false) :
    QProb.Equiv ((model.thinLast factor).proposal.probVal (singletonEvent w))
      (QProb.mul factor (model.proposal.probVal (singletonEvent w))) := by
  refine QProb.equiv_trans ((model.thinLast factor).proposal_event _) ?_
  let old := fun z => QProb.mul (model.seed.pmf z) ((model.component z).probVal (singletonEvent w))
  refine QProb.equiv_trans
    (qprob_listSum_map_congr_on_mem model.grid.cells _ (fun z => QProb.mul factor (old z))
      (fun z _ => ?_)) ?_
  · refine QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (model.thinLast_component factor within z w gateZero)) ?_
    unfold old
    exact QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _))
      (QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm _ _) (QProb.equiv_refl _)) (QProb.mul_assoc _ _ _))
  · have pull := QProb.mul_listSum factor (model.grid.cells.map old)
    rw [List.map_map] at pull
    exact QProb.equiv_trans (QProb.equiv_symm pull)
      (QProb.mul_congr (QProb.equiv_refl _) (QProb.equiv_symm (model.proposal_event _)))

end Protocol

namespace Code

variable (code : Code (n+1))

/-- The total acceptance mass scales because the code is a disjoint list
of gate-zero singleton events. No assumption is made about proposals
outside the code. -/
theorem thinLast_acceptance (model : Protocol Z (n+1)) (factor : QProb)
    (within : QProb.LE factor QProb.one)
    (gateZero : ∀ w ∈ code.grid.cells, w (Fin.last n) = false) :
    QProb.Equiv ((model.thinLast factor).proposal.probVal code.accept)
      (QProb.mul factor (model.proposal.probVal code.accept)) := by
  let old := fun w => model.proposal.probVal (singletonEvent w)
  refine QProb.equiv_trans ((model.thinLast factor).proposal.probVal_membership_equiv_listSum _ code.grid.distinct) ?_
  refine QProb.equiv_trans (qprob_listSum_map_congr_on_mem code.grid.cells _ (fun w => QProb.mul factor (old w))
    (fun w seen => model.thinLast_singleton factor within w (gateZero w seen))) ?_
  have pull := QProb.mul_listSum factor (code.grid.cells.map old)
  rw [List.map_map] at pull
  exact QProb.equiv_trans (QProb.equiv_symm pull)
    (QProb.mul_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (model.proposal.probVal_membership_equiv_listSum _ code.grid.distinct)))

/-- Scale by the threshold divided by actual acceptance. Positivity
comes from the original feasibility proof, and the factor bound comes
from the at-least promise. -/
def thinningFactor (model : Protocol Z (n+1)) (threshold : QProb) (fit : code.Feasible model threshold) : QProb :=
  let a := model.proposal.probVal code.accept
  ⟨threshold.num*a.den,threshold.den*a.num,Nat.mul_pos threshold.den_pos fit.supported⟩

/-- Normalize a feasible protocol at a positive acceptance threshold.
Every code singleton keeps the same conditional mass, even if the
original model accepted with probability one. -/
theorem exists_thinned (model : Protocol Z (n+1)) (threshold : QProb)
    (positive : 0 < threshold.num) (fit : code.Feasible model threshold)
    (gateZero : ∀ w ∈ code.grid.cells, w (Fin.last n) = false) :
    ∃ thinned : Protocol Z (n+1),
      thinned.seed = model.seed ∧ thinned.cost = model.cost ∧ code.Feasible thinned threshold ∧
        QProb.Equiv (thinned.proposal.probVal code.accept) threshold := by
  let a := model.proposal.probVal code.accept
  let factor := code.thinningFactor model threshold fit
  let thinned := model.thinLast factor
  have within : QProb.LE factor QProb.one := by
    simpa only [QProb.LE,QProb.one,thinningFactor,factor,Nat.mul_one,Nat.one_mul,Nat.mul_comm] using fit.rate
  have actual := code.thinLast_acceptance model factor within gateZero
  have scaled : QProb.Equiv (QProb.mul factor a) threshold := by
    simp only [QProb.Equiv,QProb.mul,thinningFactor,factor,a]
    ac_rfl
  have rate := QProb.equiv_trans actual scaled
  have live : thinned.proposal.EventPositive code.accept :=
    (QProb.equiv_num_pos_iff rate).mpr positive
  refine ⟨thinned,rfl,rfl,⟨live,Nat.le_of_eq rate.symm,?_⟩,rate⟩
  apply (code.conditionOn_uniform thinned live).mp
  have old := (code.conditionOn_uniform model fit.supported).mpr fit.uniform
  intro w seen
  refine QProb.equiv_trans
    (QProb.mul_congr (QProb.equiv_refl _) (model.thinLast_singleton factor within w (gateZero w seen))) ?_
  refine QProb.equiv_trans (QProb.equiv_symm (QProb.mul_assoc _ _ _)) ?_
  refine QProb.equiv_trans (QProb.mul_congr (QProb.mul_comm _ _) (QProb.equiv_refl _)) ?_
  refine QProb.equiv_trans (QProb.mul_assoc _ _ _) ?_
  exact QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (old w seen)) (QProb.equiv_symm actual)

end Code

end Thesis.Probability.Distros.SharedSeedAcceptance
