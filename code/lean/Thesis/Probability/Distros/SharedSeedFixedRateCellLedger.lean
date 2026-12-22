import Thesis.Probability.Distros.SharedSeedFixedRateReadout
import Thesis.Probability.Distros.SharedSeedFixedRateTransfer

/-!
# One ticket denominator for the residual ledger

The tagged proposal record carries the actual seed and the proposed word.
Uniformity gives every accepted word the same integer ticket count on
that record. Taking the count at the declared default word gives a
positive reference using the very same denominator as the modal and
accepted counts of the other seeds.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
open FiniteProbRecord FiniteProduct ConstructiveReal MotzkinStraus

local instance readoutTicketWordEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (graph : Graph (Fin n)) {Z : Type u} [DecidableEq Z]
variable (model : Protocol Z (dimension graph)) (z : Z)

/-- Uniform accepted cell numerator on the tagged proposal denominator. -/
def cellTickets : Nat :=
  eventMass model.tagged.atoms (fun p => singletonEvent (code graph).defaultWord p.2)

theorem cellTickets_exact (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate) :
    QProb.Equiv ⟨cellTickets graph model,model.tagged.den,model.tagged.den_pos⟩ (cellMass graph) :=
  QProb.equiv_trans (model.tagged_output (singletonEvent (code graph).defaultWord))
    (cellMass_exact graph model fit exactRate _ (code graph).defaultWord_in)

theorem cellTickets_positive (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate) :
    0 < cellTickets graph model := by
  let c := cellMass graph
  have same := cellTickets_exact graph model fit exactRate
  change cellTickets graph model*c.den = 2*model.tagged.den at same
  apply Nat.pos_of_ne_zero
  intro null
  have positive := Nat.mul_pos (by decide : 0 < 2) model.tagged.den_pos
  rw [null,Nat.zero_mul] at same
  exact Nat.ne_of_gt positive same.symm

/-- Write the selected label's contribution as the integer residual left
by the other labels. The actual probability equivalence is derived from
the tagged component split, so it remains valid at a zero residual. -/
theorem removedCell_tickets (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (w : Word (dimension graph)) (seen : w ∈ words graph) :
    let b := tailAcceptedCount graph model z w
    let B := cellTickets graph model
    b ≤ B ∧ QProb.Equiv (weightedCell graph model z w)
      ⟨B-b,model.tagged.den,model.tagged.den_pos⟩ := by
  intro b B
  let den := model.tagged.den
  let positive := model.tagged.den_pos
  let u := weightedCell graph model z w
  let r : QProb := ⟨b,den,positive⟩
  let ref : QProb := ⟨B,den,positive⟩
  have same : QProb.Equiv (QProb.add u r) ref := QProb.equiv_trans
    (tailAccepted_residual graph model z fit exactRate listed w seen)
    (QProb.equiv_symm (cellTickets_exact graph model fit exactRate))
  have before : QProb.LE r ref := QProb.le_congr
    (QProb.equiv_refl _) same (QProb.le_add_right r u)
  have room : b ≤ B := by
    change b*den ≤ B*den at before
    exact Nat.le_of_mul_le_mul_right before positive
  refine ⟨room, QProb.add_cancel_right (common := r) ?_⟩
  refine QProb.equiv_trans same (QProb.equiv_symm (QProb.equiv_trans
    (QProb.add_mk_same_den den positive _ _) ?_))
  rw [Nat.sub_add_cancel room]
  exact QProb.equiv_refl _

/-- Every modal count lives below the six-cell cap on the shared ticket
denominator. This is the upper endpoint used in the overloaded secant. -/
theorem modalCount_le_six (fit : (code graph).Feasible model rate)
    (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (listed : z ∈ model.grid.cells)
    (large : (codeSize graph-4)*(2*model.seed.record.den) <
      (3*codeSize graph)*(model.seed.pmf z).num)
    (w : Word (dimension graph)) (seen : w ∈ words graph) :
    tailModalCount graph model z w ≤ 6*cellTickets graph model := by
  let B : QProb := ⟨cellTickets graph model,model.tagged.den,model.tagged.den_pos⟩
  have cap := tailModal_six graph model z fit exactRate listed large w seen
  have same : QProb.Equiv (QProb.scale 6 (cellMass graph)) (QProb.scale 6 B) :=
    QProb.scale_congr 6 (QProb.equiv_symm (cellTickets_exact graph model fit exactRate))
  have count := QProb.le_congr (QProb.equiv_refl _) same cap
  change tailModalCount graph model z w*model.tagged.den ≤
    (6*cellTickets graph model)*model.tagged.den at count
  exact Nat.le_of_mul_le_mul_right count model.tagged.den_pos

end Thesis.Probability.Distros.SharedSeedAcceptance.FixedRate
