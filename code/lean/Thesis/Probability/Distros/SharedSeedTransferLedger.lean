import Thesis.Probability.Distros.SharedSeedCode
import Thesis.Probability.FiniteRecordSlicing
import Thesis.Probability.FiniteLinearResponse

/-!
# Rejected mass and transfers between modal words

An accepted proposal can disagree with the modal word of its seed. We
account for those transfers on the actual joint seed-output record.
The rejection ledger partitions rejected mass by modal word even at zero
rejection. For every cell, the modal mass is within the total transfer
mass of the accepted-uniform baseline plus its rejected mass. These
identities compare unconditional records, so there is no division by a
rejected or modal fibre that might be empty.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance.Code

open FiniteProbRecord FiniteProduct

local instance ledgerWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {Z : Type u} [DecidableEq Z] {n : Nat} (code : Code n) (model : Protocol Z n)

def rejection : QProb := model.proposal.probVal (complement code.accept)

def rejectionAt (cell : Word n) : QProb :=
  model.tagged.probVal (fibreEvent (fun pair => code.modal model pair.1)
    (fun pair => !code.accept pair.2) cell)

def transfer : QProb := model.tagged.probVal
  (fun pair => code.accept pair.2 && decide (pair.2 ≠ code.modal model pair.1))

def baseline : QProb :=
  let rate := model.proposal.probVal code.accept
  ⟨rate.num, rate.den * code.grid.cells.length, Nat.mul_pos rate.den_pos code.positive⟩

/-- The rejection ledger sums to actual rejection, with empty and null
parts retained. The projection is into the listed modal words. -/
theorem rejectionAt_sum : QProb.Equiv (QProb.listSum (code.grid.cells.map (code.rejectionAt model)))
    (code.rejection model) :=
  QProb.equiv_trans (QProb.equiv_symm (model.tagged.probVal_equiv_listSum_covered_fibres
    (fun pair => code.modal model pair.1) (fun pair => !code.accept pair.2) code.grid.cells code.grid.distinct
    (fun pair => code.modal_in model pair.1))) (model.tagged_output (complement code.accept))

/-- The unconditional mass of each accepted word is acceptance divided
by the code size. Feasibility already certifies positive acceptance. -/
theorem proposal_accepted_mass {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (included : word ∈ code.grid.cells) :
    QProb.Equiv (model.proposal.probVal (singletonEvent word)) (code.baseline model) := by
  have equations := (code.conditionOn_uniform model fit.supported).mpr fit.uniform word included
  let cell := model.proposal.probVal (singletonEvent word)
  let rate := model.proposal.probVal code.accept
  let k := code.grid.cells.length
  change (k * cell.num) * rate.den = rate.num * (1 * cell.den) at equations
  simp only [Nat.one_mul] at equations
  change cell.num * (rate.den * k) = rate.num * cell.den
  rw [← equations]
  ac_rfl

/-- The modal law, before any conditioning, lies within the global
accepted-transfer mass of the baseline plus the appropriate rejected
fibre. The error concerns accepted words only; rejection itself is
already charged to the ledger. -/
theorem modal_cell_bounds {threshold : QProb} (fit : code.Feasible model threshold)
    (word : Word n) (included : word ∈ code.grid.cells) :
    let actual := (model.seed.map (code.modal model)).pmf word
    let accounted := QProb.add (code.baseline model) (code.rejectionAt model word)
    QProb.LE actual (QProb.add accounted (code.transfer model)) ∧
      QProb.LE accounted (QProb.add actual (code.transfer model)) := by
  let R := model.tagged
  let modal := code.modal model
  let read : Event (Z × Word n) := fun pair => singletonEvent word (modal pair.1)
  let seen : Event (Z × Word n) := fun pair => singletonEvent word pair.2
  let accepts : Event (Z × Word n) := fun pair => code.accept pair.2
  let kept := inter read accepts
  let lost := inter read (complement accepts)
  let observed := inter seen accepts
  let mismatched : Event (Z × Word n) := fun pair => accepts pair && decide (pair.2 ≠ modal pair.1)
  have disjointParts : disjoint kept lost := by
    intro pair h₁ h₂
    have yes := (Bool.and_eq_true_iff.mp h₁).2
    have no := (Bool.and_eq_true_iff.mp h₂).2
    change (!(accepts pair)) = true at no
    rw [yes] at no
    cases no
  have partition : union kept lost = read := by
    funext pair
    cases left : read pair <;> cases right : accepts pair <;>
      simp [kept, lost, inter, complement, union, left, right]
  have actual := QProb.equiv_trans ((model.seed.record.map_probVal modal (singletonEvent word)))
    (QProb.equiv_symm (model.tagged_seed_marginal (singletonEvent word ∘ modal)))
  have summed := R.probVal_union_disjoint kept lost disjointParts
  rw [partition] at summed
  have modalMass := QProb.equiv_trans actual summed
  have accepted : observed = seen := by
    funext pair
    by_cases same : pair.2 = word
    · have keeps := (code.accepts_iff word).mpr included
      simp only [observed, seen, inter, accepts, same, keeps, Bool.and_true]
    · simp only [observed, inter, seen, singletonEvent, decide_eq_false same, Bool.false_and]
  have base : QProb.Equiv (R.probVal observed) (code.baseline model) := by
    rw [accepted]
    exact QProb.equiv_trans (model.tagged_output (singletonEvent word))
      (code.proposal_accepted_mass model fit word included)
  have agreement (pair : Z × Word n) (good : mismatched pair = false) : kept pair = observed pair := by
    cases h : accepts pair
    · simp only [kept, observed, inter, h, Bool.and_false]
    · have same : pair.2 = modal pair.1 := by
        change (accepts pair && decide (pair.2 ≠ modal pair.1)) = false at good
        rw [h, Bool.true_and, decide_eq_false_iff_not] at good
        exact Decidable.byContradiction good
      simp only [kept, observed, inter, read, seen, same]
  have compare := R.probVal_agree_except_bounds kept observed mismatched agreement
  let residual := code.rejectionAt model word
  have forward := QProb.add_le_add (QProb.le_congr (QProb.equiv_refl _) (QProb.add_congr base (QProb.equiv_refl _))
    compare.1) (QProb.le_refl residual)
  have backward := QProb.add_le_add (QProb.le_congr base (QProb.equiv_refl _) compare.2) (QProb.le_refl residual)
  have regroup (a b c : QProb) : QProb.Equiv (QProb.add (QProb.add a b) c) (QProb.add (QProb.add a c) b) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _) (QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) (QProb.add_comm _ _))
      (QProb.equiv_symm (QProb.add_assoc _ _ _)))
  exact ⟨QProb.le_congr (QProb.equiv_symm modalMass) (regroup _ _ _) forward,
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans (regroup _ _ _)
      (QProb.add_congr (QProb.equiv_symm modalMass) (QProb.equiv_refl _))) backward⟩

/-- Lift an unconditional-in-component transfer bound to the entire
proposal. Exceptional seed labels are charged by their total seed
mass, and every controlled label is charged by its own rejected mass
times a common factor. Duplicate tickets are already aggregated. -/
theorem transfer_le_of_component_bound (controlled : Z → Bool) (factor : QProb)
    (sound : ∀ z ∈ model.grid.cells, controlled z = true →
      QProb.LE ((model.component z).probVal
        (fun w => code.accept w && decide (w ≠ code.modal model z)))
        (QProb.mul factor ((model.component z).probVal (complement code.accept)))) :
    QProb.LE (code.transfer model)
      (QProb.add (model.seed.record.probVal (fun z => !controlled z))
        (QProb.mul factor (code.rejection model))) := by
  let shift : Event (Z × Word n) := fun pair =>
    code.accept pair.2 && decide (pair.2 ≠ code.modal model pair.1)
  let bad : Event Z := fun z => !controlled z
  let Reject := fun z => (model.component z).probVal (complement code.accept)
  let weight := model.seed.pmf
  let dropped := fun z => if bad z then weight z else QProb.zero
  let retained := fun z => QProb.mul factor (QProb.mul (weight z) (Reject z))
  have leading (z : Z) (listed : z ∈ model.grid.cells) :
      QProb.LE (QProb.mul (weight z) ((model.component z).probVal (fun w => shift (z,w))))
        (QProb.add (dropped z) (retained z)) := by
    cases decision : controlled z
    · have h : dropped z = weight z := by simp only [dropped, bad, decision, Bool.not_false, if_true]
      rw [h]
      have mass := QProb.le_congr (QProb.equiv_refl _) (QProb.mul_one _)
        (QProb.mul_le_mul (QProb.le_refl (weight z)) ((model.component z).probVal_le_one (fun w => shift (z,w))))
      exact QProb.le_trans mass (QProb.le_add_left _ _)
    · have h : dropped z = QProb.zero := by simp only [dropped,bad,decision,Bool.not_true,Bool.false_eq_true,if_false]
      rw [h]
      have moved : QProb.Equiv (QProb.mul (weight z) (QProb.mul factor (Reject z))) (retained z) := by
        simp only [QProb.Equiv,QProb.mul,retained]
        ac_rfl
      exact QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_trans moved
        (QProb.equiv_symm (QProb.equiv_trans (QProb.add_comm _ _) (QProb.add_zero _))))
        (QProb.mul_le_mul (QProb.le_refl _) (sound z listed decision))
  have discardTotal : QProb.Equiv (QProb.listSum (model.grid.cells.map dropped)) (model.seed.record.probVal bad) := by
    refine QProb.equiv_trans (QProb.listSum_map_congr model.grid.cells dropped
      (fun z => QProb.mul (weight z) ((model.component z).probVal (fun _ => bad z))) (fun z => ?_)) ?_
    · cases includes : bad z
      · have null := QProb.mul_congr (QProb.equiv_refl (weight z)) (model.component z).probVal_false
        simpa only [dropped, includes, Bool.false_eq_true, if_false] using
          QProb.equiv_symm (QProb.equiv_trans null (by simp [QProb.Equiv, QProb.mul, QProb.zero]))
      · have full := QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl (weight z)) (model.component z).normalization)
          (QProb.mul_one _)
        simpa only [dropped, includes, if_true] using QProb.equiv_symm full
    · exact QProb.equiv_trans (QProb.equiv_symm (model.tagged_event (fun pair => bad pair.1)))
        (model.tagged_seed_marginal bad)
  have transferTotal : QProb.Equiv (QProb.listSum (model.grid.cells.map retained))
      (QProb.mul factor (code.rejection model)) := by
    have sum := QProb.mul_listSum factor (model.grid.cells.map (fun z => QProb.mul (weight z) (Reject z)))
    rw [List.map_map] at sum
    exact QProb.equiv_trans (QProb.equiv_symm sum) (QProb.mul_congr (QProb.equiv_refl _)
      (QProb.equiv_symm (model.proposal_event (complement code.accept))))
  exact QProb.le_congr (QProb.equiv_symm (model.tagged_event shift))
    (QProb.equiv_trans (QProb.listSum_map_add _ _ _) (QProb.add_congr discardTotal transferTotal))
    (QProb.listSum_map_mono model.grid.cells _ _ leading)

/-- The probability of an accepted transfer is bounded by the mass of
uncontrolled seed labels, plus `n² cap` times total rejection. On each
controlled label the modal word is accepted and conditional rejection
is at most `cap`. Both terms are on the unconditional proposal scale. -/
theorem transfer_le_of_controlled (controlled : Z → Bool) (cap : QProb)
    (sound : ∀ z ∈ model.grid.cells, controlled z = true →
      code.accept (model.modalWord z) = true ∧
      QProb.LE ((model.component z).probVal (complement code.accept)) cap) :
    QProb.LE (code.transfer model)
      (QProb.add (model.seed.record.probVal (fun z => !controlled z))
        (QProb.mul (QProb.scale (n*n) cap) (code.rejection model))) := by
  apply code.transfer_le_of_component_bound model controlled (QProb.scale (n*n) cap)
  intro z listed controlledAt
  obtain ⟨accepted,bounded⟩ := sound z listed controlledAt
  let r := (model.component z).probVal (complement code.accept)
  have modal : code.modal model z = model.modalWord z := by
    simp only [modal,Protocol.acceptedMode,accepted,if_true]
  rw [modal]
  refine QProb.le_trans (model.modal_transfer_bound z code.accept code.flip_rejected accepted) ?_
  have rearrange : QProb.Equiv (QProb.scale (n*n) (QProb.mul r cap))
      (QProb.mul (QProb.scale (n*n) cap) r) := by
    simp only [QProb.Equiv,QProb.scale,QProb.mul]
    ac_rfl
  exact QProb.le_congr (QProb.equiv_refl _) rearrange
    (QProb.scale_le_scale (n*n) (QProb.mul_le_mul (QProb.le_refl r) bounded))

/-- The rejected mass of a particular seed cannot exceed all rejected
mass. A positive lower bound on that label's weight therefore yields an
upper bound on its conditional rejection. -/
theorem component_rejection_le (z : Z) (listed : z ∈ model.grid.cells)
    (floor : QProb) (positive : 0 < floor.num) (enough : QProb.LE floor (model.seed.pmf z)) :
    QProb.LE ((model.component z).probVal (complement code.accept)) (QProb.div (code.rejection model) floor positive) := by
  let r := (model.component z).probVal (complement code.accept)
  let weighted := fun z => QProb.mul (model.seed.pmf z) ((model.component z).probVal (complement code.accept))
  have sum := model.proposal_event (complement code.accept)
  have member : weighted z ∈ model.grid.cells.map weighted := List.mem_map_of_mem listed
  have atSeed : QProb.LE (weighted z) (code.rejection model) :=
    QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm sum) (QProb.le_listSum_of_mem _ member)
  have budget := QProb.le_trans (QProb.mul_le_mul enough (QProb.le_refl r)) atSeed
  change (floor.num * r.num) * (code.rejection model).den ≤
    (code.rejection model).num * (floor.den * r.den) at budget
  change r.num * ((code.rejection model).den * floor.num) ≤
    ((code.rejection model).num * floor.den) * r.den
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using budget

end Thesis.Probability.Distros.SharedSeedAcceptance.Code
