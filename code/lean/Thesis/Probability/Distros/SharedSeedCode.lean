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

end Code

end Thesis.Probability.Distros.SharedSeedAcceptance
