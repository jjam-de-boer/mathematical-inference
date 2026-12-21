import Thesis.Probability.Distros.SharedSeedAcceptanceThinning
import Thesis.Probability.Distros.SharedSeedFixedRateCode
import Thesis.Probability.Distros.SharedSeedFixedRateParity
import Thesis.Probability.Distros.SharedSeedTransferLedger

/-!
# Acceptance normalization and per-label concentration

Exact uniformity fixes the unconditional masses after thinning. For
each original seed label, its accepted mass can exceed the cell cap only
by moving to other readouts, and such transfers cost rejection. The
original label's rejected share is charged a second time when going
from accepted mass to the seed mass. Both contributions refer to the
same actual rejection event.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance fixedLedgerWordEquality (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

namespace Code

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

/-- Unconditional acceptance or rejection at one seed uses its PMF,
which consolidates repeated tickets before charging the label. -/
def labelRejection (z : Z) : QProb :=
  QProb.mul (model.seed.pmf z) ((model.component z).probVal (complement code.accept))

private theorem sum_ge_label (items : List Z) (f : Z → QProb) (z : Z) (listed : z ∈ items) :
    QProb.LE (f z) (QProb.listSum (items.map f)) := by
  induction items with
  | nil => cases listed
  | cons first tail ih =>
    rcases List.mem_cons.mp listed with same | tailIn
    · subst first
      have step := QProb.add_le_add (QProb.le_refl (f z)) (QProb.zero_le (QProb.listSum (tail.map f)))
      exact QProb.le_congr (QProb.add_zero _) (QProb.equiv_refl _) step
    · have step := QProb.add_le_add (QProb.zero_le (f first)) (ih tailIn)
      exact QProb.le_congr (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _)) (QProb.equiv_refl _) step

/-- Each listed seed label's mass is at most the uniform unconditional
cell mass plus twice that label's rejection. This uses only the even
code condition and exact conditioned uniformity. -/
theorem seed_pmf_le_baseline_add_twice_rejection
    (even : ∀ w ∈ code.grid.cells, Parity.odd w = false)
    {threshold : QProb} (fit : code.Feasible model threshold) (z : Z) (listed : z ∈ model.grid.cells) :
    QProb.LE (model.seed.pmf z) (QProb.add (code.baseline model) (QProb.scale 2 (code.labelRejection model z))) := by
  let r := model.component z
  let reject := complement code.accept
  let w := model.seed.pmf z
  let m := singletonEvent (code.modal model z)
  let off := fun word => code.accept word && !m word
  have mismatch : eventMass r.atoms off ≤ eventMass r.atoms reject :=
    Parity.selected_off_readout_count code even model z
  have unionMass := eventMass_union_add_inter r.atoms m off
  have included : eventMass r.atoms code.accept ≤ eventMass r.atoms (union m off) := by
    apply eventMass_mono
    intro x h
    cases modal : m x <;> simp only [union,off,h,modal,Bool.not_false,Bool.not_true,
      Bool.true_and,Bool.or_true,Bool.true_or]
  have partition := (eventMass_add_complement r.atoms code.accept).trans r.total_mass
  have count : r.den ≤ eventMass r.atoms m + 2*eventMass r.atoms reject := by
    change eventMass r.atoms code.accept + eventMass r.atoms reject = r.den at partition
    omega
  have conditional : QProb.LE QProb.one
      (QProb.add (r.probVal m) (QProb.scale 2 (r.probVal reject))) := by
    apply QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (QProb.add_mk_same_den r.den r.den_pos _ _))
    simpa only [QProb.LE,QProb.one,Nat.one_mul,Nat.mul_one,probVal,QProb.scale] using count
  have component : QProb.LE (QProb.mul w (r.probVal m)) (model.proposal.probVal m) := by
    refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm (model.proposal_event m)) ?_
    exact sum_ge_label model.grid.cells
      (fun z => QProb.mul (model.seed.pmf z) ((model.component z).probVal m)) z listed
  have modeCap := QProb.le_congr (QProb.equiv_refl _)
    (code.proposal_accepted_mass model fit _ (code.modal_in model z)) component
  have weighted := QProb.mul_le_mul (QProb.le_refl w) conditional
  have collect : QProb.Equiv (QProb.mul w (QProb.add (r.probVal m) (QProb.scale 2 (r.probVal reject))))
      (QProb.add (QProb.mul w (r.probVal m)) (QProb.scale 2 (code.labelRejection model z))) := by
    simp only [QProb.Equiv,QProb.mul,QProb.scale,QProb.add,labelRejection,w,reject,r,Nat.mul_add,Nat.add_mul]
    congr 1 <;> ac_rfl
  exact QProb.le_trans (QProb.le_congr (QProb.mul_one w) collect weighted)
    (QProb.add_le_add modeCap (QProb.le_refl _))

/-- The accounting is over the actual rejection event, before any
conditioning. It includes even rejected words and every seed label. -/
theorem labelRejection_sum :
    QProb.Equiv (QProb.listSum (model.grid.cells.map (code.labelRejection model)))
      (code.rejection model) :=
  QProb.equiv_symm (model.proposal_event _)

end Code

namespace FixedRate

open MotzkinStraus

variable {Z : Type u} [DecidableEq Z] {n : Nat} (graph : Graph (Fin n))

/-- At the threshold the accepted singleton equations have the same
right-hand side `λ` for every word, including fillers. -/
theorem cellMass_exact (model : Protocol Z (dimension graph))
    (fit : (code graph).Feasible model rate) (exactRate : QProb.Equiv (model.proposal.probVal (code graph).accept) rate)
    (w : Word (dimension graph)) (seen : w ∈ (code graph).grid.cells) :
    QProb.Equiv (model.proposal.probVal (singletonEvent w)) (cellMass graph) := by
  refine QProb.equiv_trans ((code graph).proposal_accepted_mass model fit w seen) ?_
  let a := model.proposal.probVal (code graph).accept
  have ratio : a.num*3 = 2*a.den := exactRate
  change a.num*(3*codeSize graph) = 2*(a.den*(code graph).grid.cells.length)
  rw [code_size,← Nat.mul_assoc,ratio,Nat.mul_assoc]

/-- At-least acceptance imposes no extra restriction for the converse:
the same unconditional seed cost is achieved at exact acceptance. -/
theorem normalize (model : Protocol Z (dimension graph)) (fit : (code graph).Feasible model rate) :
    ∃ thinned : Protocol Z (dimension graph),
      thinned.seed = model.seed ∧ thinned.cost = model.cost ∧ (code graph).Feasible thinned rate ∧
        QProb.Equiv (thinned.proposal.probVal (code graph).accept) rate :=
  (code graph).exists_thinned model rate (by decide) fit
    (fun w seen => words_gate_zero graph w seen)

end FixedRate

end Thesis.Probability.Distros.SharedSeedAcceptance
