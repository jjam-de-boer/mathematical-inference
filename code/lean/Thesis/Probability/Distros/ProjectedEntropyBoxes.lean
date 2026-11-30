import Thesis.Probability.Distros.EntropyOptimize
import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Rational boxes on the pushforward of a moment-feasible law

Each outcome coordinate is the probability of a singleton readout.
Its preimage is a Boolean event on the original carrier, so imposing a
box coordinate adds only a linear indicator row to the original problem.
The complete rational feasibility solver returns a law on that original
carrier. Retaining this law is essential for applications where evidence
and the quantity of interest belong to different experiments.

The number of box coordinates is the number of readout cells. The solver
may still enumerate many boxes, but witnesses need no denominator cap and
feasibility is always checked against the original linear rows.
-/

namespace Thesis.Probability.Distros.PartialMomentProblem

open FiniteProbRecord

variable {A : Type u} {B : Type v} [DecidableEq A] [DecidableEq B]

private def readoutInterval (readout : A → B) (cell : B) {size : Nat}
    (index : Fin (size + 1)) (positive : 0 < size) : MomentInterval A :=
  ⟨eventResponse (fun value => singletonEvent cell (readout value)),
    (ProbabilityBoxes.lower index positive).toSignedRatio, (ProbabilityBoxes.upper index positive).toSignedRatio⟩

omit [DecidableEq A] in
private theorem readoutInterval_holds (law : Distro A) (readout : A → B) (cell : B) {size : Nat}
    (index : Fin (size + 1)) (positive : 0 < size) :
    (readoutInterval readout cell index positive).LawHolds law ↔
      QProb.LE (ProbabilityBoxes.lower index positive) ((law.map readout).pmf cell) ∧
        QProb.LE ((law.map readout).pmf cell) (ProbabilityBoxes.upper index positive) := by
  have mean : SignedRatio.Equiv ((readoutInterval readout cell index positive).mean law)
      ((law.map readout).pmf cell).toSignedRatio :=
    SignedRatio.equiv_trans (eventResponse_expectation law _)
      (QProb.toSignedRatio_congr (QProb.equiv_symm (law.map_pmf readout cell)))
  exact and_congr
    ((SignedRatio.le_congr (SignedRatio.equiv_refl _) mean).trans (SignedRatio.toSignedRatio_le_iff _ _))
    ((SignedRatio.le_congr mean (SignedRatio.equiv_refl _)).trans (SignedRatio.toSignedRatio_le_iff _ _))

/-- Add a box on the output probabilities, leaving the source grid and
all original evidence unchanged. -/
def withReadoutBox (problem : PartialMomentProblem A) (readout : A → B) (grid : EntropyGrid B)
    (size : Nat) (positive : 0 < size) (indices : Fin grid.cells.length → Fin (size + 1)) :
    PartialMomentProblem A :=
  let rows := (List.finRange grid.cells.length).map fun i =>
    readoutInterval readout (grid.cells.get i) (indices i) positive
  { problem with intervals := problem.intervals ++ rows }

omit [DecidableEq A] in
theorem admissible_withReadoutBox_iff (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (size : Nat) (positive : 0 < size)
    (indices : Fin grid.cells.length → Fin (size + 1)) (law : Distro A) :
    (problem.withReadoutBox readout grid size positive indices).Admissible law ↔
      problem.Admissible law ∧ ∀ i,
        QProb.LE (ProbabilityBoxes.lower (indices i) positive) ((law.map readout).pmf (grid.cells.get i)) ∧
        QProb.LE ((law.map readout).pmf (grid.cells.get i)) (ProbabilityBoxes.upper (indices i) positive) := by
  constructor
  · intro valid
    refine ⟨⟨valid.1, fun row member => valid.2 row (List.mem_append_left _ member)⟩, ?_⟩
    intro i
    exact (readoutInterval_holds law readout (grid.cells.get i) (indices i) positive).mp
      (valid.2 _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
  · rintro ⟨valid, box⟩
    refine ⟨valid.1, ?_⟩
    intro row member
    rcases List.mem_append.mp member with old | new
    · exact valid.2 row old
    · rcases List.mem_map.mp new with ⟨i, _, rfl⟩
      exact (readoutInterval_holds law readout (grid.cells.get i) (indices i) positive).mpr (box i)

private def forgetReadoutBox (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (size : Nat) (positive : 0 < size)
    (indices : Fin grid.cells.length → Fin (size + 1))
    (law : (problem.withReadoutBox readout grid size positive indices).CompatibleLaw) :
    problem.CompatibleLaw :=
  ⟨law.distro, law.support, (fun row member => law.moments row (List.mem_append_left _ member)), law.retains⟩

/-- Select one exactly feasible source law from each feasible readout box. -/
def readoutBoxCandidates (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (size : Nat) (positive : 0 < size) : List problem.CompatibleLaw :=
  (ProbabilityBoxes.enumerate grid.cells.length size).filterMap fun indices =>
    match (problem.withReadoutBox readout grid size positive indices).solve with
    | .feasible law => some (problem.forgetReadoutBox readout grid size positive indices law)
    | .infeasible _ => none

/-- Every admissible law has an exactly feasible source witness with all
output singleton masses within one box width of its own. No source
probability is rounded when selecting its witness. -/
theorem readoutBoxCandidates_cover (problem : PartialMomentProblem A) (readout : A → B)
    (grid : EntropyGrid B) (size : Nat) (positive : 0 < size)
    (law : Distro A) (valid : problem.Admissible law) :
    ∃ witness ∈ problem.readoutBoxCandidates readout grid size positive, ∀ cell ∈ grid.cells,
      QProb.LE ((law.map readout).pmf cell)
        (QProb.add ((witness.distro.map readout).pmf cell) (ProbabilityBoxes.width size positive)) ∧
      QProb.LE ((witness.distro.map readout).pmf cell)
        (QProb.add ((law.map readout).pmf cell) (ProbabilityBoxes.width size positive)) := by
  let mass := fun i : Fin grid.cells.length => (law.map readout).pmf (grid.cells.get i)
  have bounded (i : Fin grid.cells.length) : (mass i).num ≤ (mass i).den := by
    simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using
      (law.map readout).record.probVal_le_one (singletonEvent (grid.cells.get i))
  let indices := fun i => ProbabilityBoxes.locate (mass i) (bounded i) size
  have inside := fun i => ProbabilityBoxes.locate_bounds (mass i) (bounded i) size positive
  have admitted : (problem.withReadoutBox readout grid size positive indices).Admissible law :=
    (problem.admissible_withReadoutBox_iff readout grid size positive indices law).mpr ⟨valid, inside⟩
  cases result : (problem.withReadoutBox readout grid size positive indices).solve with
  | feasible solved =>
      refine ⟨problem.forgetReadoutBox readout grid size positive indices solved, ?_, ?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨indices, ProbabilityBoxes.enumerate_complete _ _ indices, ?_⟩
        rw [result]
      · intro cell member
        obtain ⟨i, within, same⟩ := List.getElem_of_mem member
        have certified := (problem.admissible_withReadoutBox_iff readout grid size positive indices solved.distro).mp
          ⟨solved.support, solved.moments⟩
        have close := ProbabilityBoxes.same_box_close (indices ⟨i, within⟩) positive _ _
          (inside ⟨i, within⟩) (certified.2 ⟨i, within⟩)
        simpa only [mass, List.get_eq_getElem, same] using close
  | infeasible certificate =>
      exact False.elim ((problem.withReadoutBox readout grid size positive indices).refutation_not_realizable
        certificate ⟨law, admitted.1, admitted.2⟩)

end Thesis.Probability.Distros.PartialMomentProblem
