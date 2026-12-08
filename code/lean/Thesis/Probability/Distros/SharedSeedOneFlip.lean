import Thesis.Probability.Distros.SharedSeedCodeOneFlip

/-!
The fixed-weight slice retains its original entry points. The accepted
word list and the single-flip exclusion determine the construction, so
the rational witness and all its probability calculations are shared by
the general code and slice versions.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance sliceFlipWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

variable {n : Nat} (k : Fin (n + 1)) (favoured : Word n)
    (rate : QProb) (positive : 0 < rate.num) (bounded : QProb.LE rate QProb.one)

private theorem slice_accept_eq (k : Fin (n + 1)) : (Code.slice n k).accept = sliceEvent n k := by
  funext w
  apply Bool.eq_iff_iff.mpr
  exact ((Code.slice n k).accepts_iff w).trans (mem_sliceGrid w k)

abbrev oneFlipSeedMass := (Code.slice n k).oneFlipSeedMass favoured rate

abbrev oneFlipCellMass := (Code.slice n k).oneFlipCellMass rate

/-- Retain the fixed-weight slice API for the concentration witness. -/
abbrev oneFlipWitness (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) : Protocol (Word n) n :=
  (Code.slice n k).oneFlipWitness favoured rate positive bounded listed pivot

theorem oneFlip_slice_pmf (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n)
    (word : Word n) (wordIn : word ∈ (sliceGrid n k).cells) :
    QProb.Equiv ((oneFlipWitness k favoured rate positive bounded listed pivot).proposal.probVal (singletonEvent word))
      (oneFlipCellMass k rate) :=
  (Code.slice n k).oneFlip_accepted_pmf favoured rate positive bounded listed pivot word wordIn

theorem oneFlipWitness_rate (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) :
    QProb.Equiv ((oneFlipWitness k favoured rate positive bounded listed pivot).acceptance k) rate := by
  have mass := (Code.slice n k).oneFlipWitness_rate favoured rate positive bounded listed pivot
  simpa only [slice_accept_eq, Protocol.acceptance] using mass

theorem oneFlipWitness_feasible (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) :
    (oneFlipWitness k favoured rate positive bounded listed pivot).Feasible k rate := by
  let model := oneFlipWitness k favoured rate positive bounded listed pivot
  let code := Code.slice n k
  have fit := code.oneFlipWitness_feasible favoured rate positive bounded listed pivot
  have rate := fit.rate
  change QProb.LE _ (model.proposal.probVal (Code.slice n k).accept) at rate
  rw [slice_accept_eq] at rate
  refine ⟨positive, rate, ?_⟩
  have rows := (code.conditionOn_uniform model fit.supported).mpr fit.uniform
  intro word member
  exact QProb.equiv_trans (rows word member) (by rw [Protocol.acceptance, ← slice_accept_eq]; exact QProb.equiv_refl _)

theorem oneFlipWitness_cost (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n) :
    ExactLog.Equiv (oneFlipWitness k favoured rate positive bounded listed pivot).cost
      (ExactLog.listSum ((sliceGrid n k).cells.map (fun z => entropyTerm (oneFlipSeedMass k favoured rate z)))) :=
  (Code.slice n k).oneFlipWitness_cost favoured rate positive bounded listed pivot

theorem oneFlipWitness_strict_saving (listed : favoured ∈ (sliceGrid n k).cells) (pivot : Fin n)
    (nonsingleton : 1 < (sliceGrid n k).cells.length) (rejects : rate.num < rate.den) :
    ¬ ExactLog.LE (sliceLog n k) (oneFlipWitness k favoured rate positive bounded listed pivot).cost :=
  (Code.slice n k).oneFlipWitness_strict_saving favoured rate positive bounded listed pivot nonsingleton rejects

end Thesis.Probability.Distros.SharedSeedAcceptance
