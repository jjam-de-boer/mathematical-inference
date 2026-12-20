import Thesis.Probability.Distros.SharedSeedCode

/-!
# Shared seeds can correlate rejection across blocks

Each block accepts the even-parity two-bit words. In this example a
common seed chooses among all four accepted pairs and one outcome
that fails both tests. Conditional on the seed, every coordinate
draw is deterministic, hence independent. The resulting proposal
has acceptance 1/2 in each block and acceptance 1/2 on their
intersection. The conditional accepted law of the pair is exactly
uniform.

This gives a finite obstruction to treating acceptance probabilities
as multiplicative under composition with an arbitrary shared seed.
It places no restriction on reductions that also control the seed
coupling.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRateComposition

open FiniteProduct FiniteProbRecord

local instance compositionWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

private def word (x y : Bool) : Word 4 := fun i => if i.val < 2 then x else y
private def failed : Word 4 := fun i => i.val % 2 == 1
private def kept : List (Word 4) := [word false false,word false true,word true false,word true true]

/-- The first block accepts exactly the even-parity patterns. -/
def left : Event (Word 4) := fun w => w 0 == w 1

/-- The second block accepts exactly the even-parity patterns. -/
def right : Event (Word 4) := fun w => w 2 == w 3

def code : Code 4 where
  grid := ⟨kept,by decide +kernel⟩
  positive := by decide
  separated i w inside outside := by
    have rejected : ∀ w ∈ kept, ∀ i : Fin 4, flipAt i w ∉ kept := by decide +kernel
    exact rejected w inside i outside

private theorem intersection : code.accept = inter left right := by
  funext w
  have check : ∀ w ∈ (ExchangeableCountEntropy.binaryGrid 4).cells, code.accept w = inter left right w := by
    decide +kernel
  exact check w (ExchangeableCountEntropy.binaryGrid_complete 4 w)

def seed : Distro (Word 4) :=
  ⟨⟨[(word false false,1),(word false true,1),(word true false,1),(word true true,1),(failed,4)],8,
    by decide,by decide⟩⟩

private def allWords := ExchangeableCountEntropy.binaryGrid 4
private theorem seedSupport : seed.AlmostSurely (fun w => w ∈ allWords.cells) :=
  fun atom _ _ => ExchangeableCountEntropy.binaryGrid_complete 4 atom.1

def witness : Protocol (Word 4) 4 := Protocol.deterministic seed allWords seedSupport id

private theorem output (event : Event (Word 4)) :
    QProb.Equiv (witness.proposal.probVal event) (seed.record.probVal event) :=
  QProb.equiv_trans (Protocol.deterministic_sameLaw seed allWords seedSupport id event)
    (seed.record.map_probVal id event)

/-- Conditional coordinate independence permits correlated
unconditional acceptances. Both marginals and the joint have mass
one half, while the product of the marginal masses is a quarter. -/
theorem acceptance_does_not_multiply :
    QProb.Equiv (witness.proposal.probVal left) half ∧
      QProb.Equiv (witness.proposal.probVal right) half ∧
      QProb.Equiv (witness.proposal.probVal (inter left right)) half ∧
      QProb.LT (QProb.mul (witness.proposal.probVal left) (witness.proposal.probVal right))
        (witness.proposal.probVal (inter left right)) := by
  have l := QProb.equiv_trans (output left)
    (show QProb.Equiv (seed.record.probVal left) half by decide +kernel)
  have r := QProb.equiv_trans (output right)
    (show QProb.Equiv (seed.record.probVal right) half by decide +kernel)
  have both := QProb.equiv_trans (output (inter left right))
    (show QProb.Equiv (seed.record.probVal (inter left right)) half by decide +kernel)
  refine ⟨l,r,both,?_⟩
  have pivot : QProb.LT (QProb.mul half half) half := by decide +kernel
  exact QProb.lt_congr (QProb.equiv_symm (QProb.mul_congr l r)) (QProb.equiv_symm both) pivot

/-- The same protocol samples the uniform four-word product code
at the common positive acceptance rate. -/
theorem uniform_after_acceptance : code.Feasible witness half := by
  have rate : QProb.Equiv (witness.proposal.probVal code.accept) half := by
    rw [intersection]
    exact acceptance_does_not_multiply.2.2.1
  have supported : witness.proposal.EventPositive code.accept :=
    (QProb.equiv_num_pos_iff rate).mpr (by decide)
  refine ⟨supported,Nat.le_of_eq rate.symm,?_⟩
  apply (code.conditionOn_uniform witness supported).mp
  intro w inside
  have recorded : ∀ w ∈ code.grid.cells, QProb.Equiv (seed.record.probVal (singletonEvent w))
      ⟨1,8,by decide⟩ := by decide +kernel
  let p := witness.proposal.probVal (singletonEvent w)
  let a := witness.proposal.probVal code.accept
  have pmf := QProb.equiv_trans (output (singletonEvent w)) (recorded w inside)
  have scale := QProb.equiv_trans (QProb.scale_congr 4 pmf)
    (QProb.equiv_trans (show QProb.Equiv (QProb.scale 4 ⟨1,8,by decide⟩) half by decide +kernel)
      (QProb.equiv_symm rate))
  change (4*p.num)*a.den = a.num*(1*p.den)
  simpa only [QProb.Equiv,QProb.scale,Nat.one_mul] using scale

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRateComposition
