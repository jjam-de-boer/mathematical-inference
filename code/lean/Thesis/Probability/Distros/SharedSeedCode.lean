import Thesis.Probability.Distros.SharedSeedModal
import Thesis.Probability.Distros.EntropyDataProcessing

/-!
# Codes as acceptance events

A code lists its accepted words once. Requiring every single flip to leave
this list is the Hamming distance condition used in the analysis. The
conditioned law is defined only at supported acceptance. The finite target
rate is a lower bound, so a witness may accept more often than requested.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance codeWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

structure Code (n : Nat) where
  grid : EntropyGrid (Word n)
  positive : 0 < grid.cells.length
  separated : ∀ i word, word ∈ grid.cells → flipAt i word ∉ grid.cells

namespace Code

variable {n : Nat} (code : Code n)

def accept : Event (Word n) := membershipEvent code.grid.cells

theorem accepts_iff (word : Word n) : code.accept word = true ↔ word ∈ code.grid.cells :=
  by simp only [accept, membershipEvent, decide_eq_true_eq]

theorem flip_rejected (i : Fin n) (word : Word n) (accepted : code.accept word = true) :
    code.accept (flipAt i word) = false :=
  Bool.eq_false_iff.mpr (fun flipped => code.separated i word
    ((code.accepts_iff word).mp accepted) ((code.accepts_iff _).mp flipped))

def defaultWord : Word n := code.grid.cells.get ⟨0, code.positive⟩

theorem defaultWord_in : code.defaultWord ∈ code.grid.cells := List.get_mem ..

def logSize : ExactLog := ExactLog.log (PositiveRatio.ofNat code.grid.cells.length code.positive)

/-- The old fixed-weight slices give codes at every size, including at the
boundary weights with a single accepted word. -/
def slice (n : Nat) (k : Fin (n + 1)) : Code n where
  grid := sliceGrid n k
  positive := sliceGrid_positive n k
  separated i word listed flipped := by
    have inside := (mem_sliceGrid word k).mp listed
    have outside := flipAt_excluded i word k inside
    have impossible := (mem_sliceGrid _ k).mp flipped
    rw [outside] at impossible
    cases impossible

variable {Z : Type u} [DecidableEq Z]

def modal (model : Protocol Z n) : Z → Word n :=
  model.acceptedMode code.accept (fun _ => code.defaultWord)

theorem modal_in (model : Protocol Z n) (z : Z) : code.modal model z ∈ code.grid.cells :=
  (code.accepts_iff _).mp (model.acceptedMode_accepted code.accept _
    (fun _ => (code.accepts_iff _).mpr code.defaultWord_in) z)

def modalSupport (model : Protocol Z n) :
    (model.seed.map (code.modal model)).AlmostSurely (fun w => w ∈ code.grid.cells) :=
  fun atom listed _ => by
    obtain ⟨parent, _, rfl⟩ := List.mem_map.mp listed
    exact code.modal_in model parent.1

/-- Admissibility uses the actual conditioned event law and its positivity
proof. Rejection may be zero. Every bound will compare the seed's entropy
before the rejection step. -/
structure Feasible (model : Protocol Z n) (threshold : QProb) : Prop where
  supported : model.proposal.EventPositive code.accept
  rate : QProb.LE threshold (model.proposal.probVal code.accept)
  uniform : (⟨model.proposal.conditionOn code.accept supported⟩ : Distro (Word n)).SameLaw
    (code.grid.uniform code.positive)

/-- At certain acceptance the supported modal readout has the prescribed
uniform law. This is a deterministic function of the seed, which gives the
sharp lower bound independently of how seed tickets are split. -/
theorem certain_lower (model : Protocol Z n) (fit : code.Feasible model QProb.one) :
    ExactLog.LE code.logSize model.cost := by
  let accept := code.accept
  let reject := model.proposal.probVal (complement accept)
  let ν := model.seed.map (code.modal model)
  have disjoint := eventMass_add_complement model.proposal.atoms accept
  have full : model.proposal.den ≤ eventMass model.proposal.atoms accept := by
    simpa only [QProb.LE, QProb.one, Nat.one_mul, Nat.mul_one, probVal] using fit.rate
  rw [model.proposal.total_mass] at disjoint
  have rejectZero : QProb.Equiv reject QProb.zero := by
    have noMass : eventMass model.proposal.atoms (fun x => !accept x) = 0 := by omega
    change eventMass model.proposal.atoms (fun x => !accept x) * 1 = 0 * model.proposal.den
    rw [noMass, Nat.zero_mul, Nat.zero_mul]
  have equal (event : Event (Word n)) :
      QProb.Equiv ((model.proposal.conditionOn accept fit.supported).probVal event)
        (ν.record.probVal event) := by
    have bounds := model.conditioned_acceptedMode_event_bounds accept (fun _ => code.defaultWord)
      code.flip_rejected fit.supported event
    let q := (model.proposal.conditionOn accept fit.supported).probVal event
    let p := ν.record.probVal event
    have cancel (t : QProb) : QProb.Equiv (QProb.add t (QProb.scale (n + 2) reject)) t := by
      refine QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) ?_) (QProb.add_zero _)
      refine QProb.equiv_trans (QProb.scale_congr _ rejectZero) ?_
      simp only [QProb.scale, QProb.Equiv, QProb.zero, Nat.mul_zero, Nat.zero_mul]
    have qp : QProb.LE q p := QProb.le_congr (QProb.equiv_refl _) (cancel p) bounds.1
    have pq : QProb.LE p q := QProb.le_congr (QProb.equiv_refl _) (cancel q) bounds.2
    exact Nat.le_antisymm qp pq
  have law : ν.SameLaw (code.grid.uniform code.positive) :=
    fun event => QProb.equiv_trans (QProb.equiv_symm (equal event)) (fit.uniform event)
  have entropy := Distro.entropy_sameLaw law code.grid (code.modalSupport model) (code.grid.uniform_support _)
  have lower := model.seed.entropy_map_le_supported (code.modal model) model.grid code.grid
    model.support (code.modalSupport model) (fun z _ => code.modal_in model z)
  exact (ExactLog.le_congr (ExactLog.equiv_trans entropy
    (code.grid.uniform_entropy code.positive)) (ExactLog.equiv_refl _)).mp lower

-- Accepted singleton masses use exactly the same normalizing acceptance
-- count, with no rational division needed in the representable rows.
def UniformOnAcceptance (model : Protocol Z n) : Prop :=
  ∀ word ∈ code.grid.cells, QProb.Equiv (QProb.mul (QProb.ofNat code.grid.cells.length)
    (model.proposal.probVal (singletonEvent word))) (model.proposal.probVal code.accept)

/-- The probability record is uniform after conditioning if and only if
its accepted singleton masses satisfy the division-free equations. -/
theorem conditionOn_uniform (model : Protocol Z n)
    (supported : model.proposal.EventPositive code.accept) :
    code.UniformOnAcceptance model ↔
      (⟨model.proposal.conditionOn code.accept supported⟩ : Distro (Word n)).SameLaw
        (code.grid.uniform code.positive) :=
  model.conditionOn_uniform_grid code.grid code.positive code.accept code.accepts_iff supported

/-- Use a uniform seed on the declared code and copy its bits. This
attains the certainty lower bound exactly and therefore also serves every
lower threshold admitted by the same uniformity requirement. -/
def certainWitness (code : Code n) : Protocol (Word n) n :=
  Protocol.deterministic (code.grid.uniform code.positive) code.grid (code.grid.uniform_support code.positive) id

private theorem certainWitness_law (code : Code n) :
    (⟨code.certainWitness.proposal⟩ : Distro (Word n)).SameLaw (code.grid.uniform code.positive) := by
  have mapped := Protocol.deterministic_sameLaw (code.grid.uniform code.positive) code.grid
    (code.grid.uniform_support code.positive) id
  simpa only [Distro.map, map_id] using mapped

theorem certainWitness_acceptance (code : Code n) :
    QProb.Equiv (code.certainWitness.proposal.probVal code.accept) QProb.one := by
  apply QProb.equiv_trans (code.certainWitness_law code.accept)
  refine QProb.equiv_trans ((code.grid.uniform code.positive).probVal_congr_positive code.accept topEvent ?_)
    ((code.grid.uniform code.positive).record.normalization)
  intro atom listed live
  exact (code.accepts_iff _).mpr (code.grid.uniform_support code.positive atom listed live)

theorem certainWitness_fit (code : Code n) (threshold : QProb) (bounded : QProb.LE threshold QProb.one) :
    code.Feasible code.certainWitness threshold := by
  let proposal := code.certainWitness.proposal
  have full := code.certainWitness_acceptance
  have supported : proposal.EventPositive code.accept := (QProb.equiv_num_pos_iff full).mpr Nat.zero_lt_one
  refine ⟨supported, QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm full) bounded, ?_⟩
  have disjoint := (eventMass_add_complement proposal.atoms code.accept).trans proposal.total_mass
  have entire : eventMass proposal.atoms code.accept = proposal.den := by
    simpa only [QProb.Equiv, QProb.one, probVal, Nat.mul_one, Nat.one_mul] using full
  have rejectZero : QProb.Equiv (proposal.probVal (complement code.accept)) QProb.zero := by
    have noMass : eventMass proposal.atoms (fun w => !code.accept w) = 0 := by omega
    change eventMass proposal.atoms (fun w => !code.accept w) * 1 = 0 * proposal.den
    rw [noMass, Nat.zero_mul, Nat.zero_mul]
  intro event
  let p := proposal.probVal event
  let q := (proposal.conditionOn code.accept supported).probVal event
  have cancel (t : QProb) : QProb.Equiv (QProb.add t (proposal.probVal (complement code.accept))) t :=
    QProb.equiv_trans (QProb.add_congr (QProb.equiv_refl _) rejectZero) (QProb.add_zero _)
  have bounds := proposal.probVal_conditionOn_event_bounds code.accept event supported
  have pq : QProb.LE p q := QProb.le_congr (QProb.equiv_refl _) (cancel q) bounds.1
  have qp : QProb.LE q p := QProb.le_congr (QProb.equiv_refl _) (cancel p) bounds.2
  exact QProb.equiv_trans (Nat.le_antisymm qp pq) (code.certainWitness_law event)

theorem certainWitness_cost (code : Code n) : ExactLog.Equiv code.certainWitness.cost code.logSize :=
  code.grid.uniform_entropy code.positive

/-- A singleton acceptance set requires zero shared entropy at every
threshold at most one. Nonnegativity of entropy gives the converse,
regardless of the number or denominator of the proposed seed labels. -/
theorem singleton_frontier {Z : Type u} [DecidableEq Z] (code : Code n) (single : code.grid.cells.length = 1)
    (threshold : QProb) (bounded : QProb.LE threshold QProb.one) :
    code.Feasible code.certainWitness threshold ∧ ExactLog.Equiv code.certainWitness.cost ExactLog.zero ∧
      ∀ (model : Protocol Z n), ExactLog.LE ExactLog.zero model.cost := by
  have zero : ExactLog.Equiv code.logSize ExactLog.zero := by
    apply (ExactLog.log_equiv_log_iff _ _).mpr
    change code.grid.cells.length * 1 = 1 * 1
    rw [single]
  exact ⟨code.certainWitness_fit threshold bounded, ExactLog.equiv_trans code.certainWitness_cost zero,
    fun model => model.seed.entropy_nonnegative model.grid model.support⟩

end Code

end Thesis.Probability.Distros.SharedSeedAcceptance
