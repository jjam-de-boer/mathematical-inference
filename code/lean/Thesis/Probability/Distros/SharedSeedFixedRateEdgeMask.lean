import Thesis.Probability.Distros.SharedSeedCode

/-!
# Postselection on a graph can hide nonedges

One-hot blocks are a natural way to encode the two endpoints of
a graph edge. A product whose two categorical blocks are
independent has rectangular support before a graph-edge test.
The accepted support can be nonrectangular, because the test is
allowed to discard nonedges. A three-edge bipartite graph
makes this obstruction exact at a fixed positive acceptance
rate. Thus a direct identification of feasible single products
with bicliques would require an additional leakage constraint.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRateEdgeMask

open FiniteProbRecord FiniteProduct

local instance edgeMaskWordDecEq : DecidableEq (Word 4) :=
  assignmentDecidableEq 4 (fun _ => Bool) (fun _ => inferInstance)

/-- Two coordinates per endpoint. In each block the endpoint
value determines which coordinate is one. -/
def edgeWord (left right : Bool) : Word 4 :=
  fun i => if i = 0 then !left else if i = 1 then left else if i = 2 then !right else right

private def edges : List (Word 4) := [edgeWord false false,edgeWord false true,edgeWord true false]

/-- The three edges of a two-by-two bipartite graph, with one
edge missing. Flipping one coordinate spoils a one-hot block. -/
def code : Code 4 where
  grid := ⟨edges,by decide +kernel⟩
  positive := by decide
  separated i w inCode outside := by
    have checks : ∀ w ∈ edges, ∀ i : Fin 4, flipAt i w ∉ edges := by decide +kernel
    exact checks w inCode i outside

private def unitGrid : EntropyGrid Unit := ⟨[()],by decide⟩
private def seed : Distro Unit := ⟨⟨[((),1)],1,by decide,by decide⟩⟩

/-- All four physical bits are independent and fair. The single
seed label has zero entropy. -/
def witness : Protocol Unit 4 where
  seed := seed
  grid := unitGrid
  support := fun atom _ _ => by cases atom.1; exact List.mem_cons_self ..
  chance := fun _ _ => half
  bounded := fun _ _ => by decide

/-- This accepted graph does not have rectangular support in
the two endpoint coordinates. -/
theorem graph_not_biclique :
    ¬ ∃ left right : Bool → Bool, ∀ x y, code.accept (edgeWord x y) = (left x && right y) := by
  intro chosen
  obtain ⟨left,right,agrees⟩ := chosen
  have atLeft : code.accept (edgeWord true false) = true := by decide +kernel
  have atRight : code.accept (edgeWord false true) = true := by decide +kernel
  have missing : code.accept (edgeWord true true) = false := by decide +kernel
  have leftTrue := (Bool.and_eq_true_iff.mp ((agrees true false).symm.trans atLeft)).1
  have rightTrue := (Bool.and_eq_true_iff.mp ((agrees false true).symm.trans atRight)).2
  have impossible := agrees true true
  rw [missing,leftTrue,rightTrue] at impossible
  cases impossible

/-- A nonbiclique accepted support is uniform with zero seed
cost at acceptance exactly 3/16. The excluded fourth edge
still has positive physical proposal mass. -/
theorem uniform_graph_after_mask :
    code.Feasible witness ⟨3,16,by decide⟩ ∧ ExactLog.Equiv witness.cost ExactLog.zero ∧
      QProb.Equiv (witness.proposal.probVal (singletonEvent (edgeWord true true))) ⟨1,16,by decide⟩ := by
  have acceptMass : QProb.Equiv (witness.proposal.probVal code.accept) ⟨3,16,by decide⟩ := by decide +kernel
  have supported : witness.proposal.EventPositive code.accept :=
    (QProb.equiv_num_pos_iff acceptMass).mpr (by decide)
  refine ⟨⟨supported,Nat.le_of_eq acceptMass.symm,?_⟩,by decide +kernel,by decide +kernel⟩
  apply (code.conditionOn_uniform witness supported).mp
  have counts : ∀ w ∈ edges, QProb.Equiv (QProb.scale 3 (witness.proposal.probVal (singletonEvent w)))
      (witness.proposal.probVal code.accept) := by decide +kernel
  intro w inside
  have mass := counts w inside
  simpa only [QProb.Equiv,QProb.scale,Nat.one_mul] using mass

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRateEdgeMask
