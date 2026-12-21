import Thesis.Probability.Distros.KernelMomentConstraints
import Thesis.Probability.Distros.JointInformationSearch
import Thesis.Probability.Distros.LearnabilityInformationKL

/-!
Arbitrary finite rational catalogue rows admit one common ticket
scale. The joint information optimizer can therefore optimize the
prior for a fixed declared experiment with rational linear constraints
on the prior. It returns an admissible joint law and thus an actual
prior, including when the ideal optimum lacks a rational presentation.
-/

namespace Thesis.Probability.Distros.TicketLikelihood

private def catalogueSlots (count : Nat) : List (Fin count × Nat) :=
  (List.finRange count).map fun h => (h, 0)

private def catalogueDenominator {Y : Type v} {count : Nat} (rows : Fin count → Distro Y) : Nat :=
  observableDenominator (catalogueSlots count) (fun h => (rows h).record.probVal topEvent)

private theorem catalogue_positive {Y : Type v} {count : Nat} (rows : Fin count → Distro Y) :
    0 < catalogueDenominator rows := observableDenominator_pos _ _

private theorem catalogue_factor_mul {Y : Type v} {count : Nat} (rows : Fin count → Distro Y) (h : Fin count) :
    catalogueDenominator rows / (rows h).record.den * (rows h).record.den = catalogueDenominator rows :=
  Nat.div_mul_cancel (observableDenominator_dvd (catalogueSlots count) _ (h, 0)
    (List.mem_map_of_mem (List.mem_finRange h)))

private theorem catalogue_factor_positive {Y : Type v} {count : Nat} (rows : Fin count → Distro Y) (h : Fin count) :
    0 < catalogueDenominator rows / (rows h).record.den :=
  Nat.pos_of_mul_pos_right ((catalogue_factor_mul rows h).symm ▸ catalogue_positive rows)

/-- Clear all row denominators by ordinary positive ticket scaling. -/
def ofCatalogue {Y : Type v} {count : Nat} (rows : Fin count → Distro Y) :
    TicketLikelihood (Fin count) Y where
  row h := (rows h).rescaleWeights (catalogueDenominator rows / (rows h).record.den)
    (catalogue_factor_positive rows h)
  denominator := catalogueDenominator rows
  positive := catalogue_positive rows
  common := catalogue_factor_mul rows

theorem ofCatalogue_row {Y : Type v} {count : Nat} (rows : Fin count → Distro Y) (h : Fin count) :
    ((ofCatalogue rows).row h).SameLaw (rows h) :=
  (rows h).rescaleWeights_sameLaw _ (catalogue_factor_positive rows h)

open StochasticStudy

variable {H : Type u} {Y : Type v} [DecidableEq H] [DecidableEq Y] (kernel : TicketLikelihood H Y)

private def priorMoment (constraint : MomentInterval H) : MomentInterval (H × Y) :=
  ⟨constraint.response ∘ Prod.fst, constraint.lower, constraint.upper⟩

omit [DecidableEq H] [DecidableEq Y] in
private theorem priorMoment_iff (constraint : MomentInterval H) (joint : Distro (H × Y)) :
    (priorMoment (Y := Y) constraint).LawHolds joint ↔ constraint.LawHolds (joint.map Prod.fst) := by
  have eq := joint.record.rationalMean_map Prod.fst
    (fun h => (⟨constraint.response h, 1, Nat.zero_lt_one⟩ : SignedRatio))
  change (priorMoment (Y := Y) constraint).LawHolds joint ↔ _
  unfold MomentInterval.LawHolds MomentInterval.mean Distro.rationalExpectation
  rw [show (Distro.map joint Prod.fst).record = joint.record.map Prod.fst from rfl, eq]
  rfl

/-- Linear joint constraints for a declared fixed kernel and prior
family. The outcome grids enumerate the three finite alphabets. -/
def referenceProblem (grid : TargetGrid H Y) (fallback : H × Y) (priorRows : List (MomentInterval H)) :
    PartialMomentProblem (H × Y) where
  cells := grid.pairs.cells
  nonempty := List.length_pos_iff.mpr (fun empty => by
    have present := grid.pairsComplete fallback
    rw [empty] at present
    cases present)
  distinct := grid.pairs.distinct
  default := fallback
  intervals := kernel.jointMoments grid.target grid.outcomes ++ priorRows.map priorMoment

theorem referenceProblem_iff (grid : TargetGrid H Y) (fallback : H × Y) (priorRows : List (MomentInterval H))
    (law : Distro (H × Y)) :
    (kernel.referenceProblem grid fallback priorRows).Admissible law ↔
      law.SameLaw (kernel.joint (law.map Prod.fst)) ∧ ∀ row ∈ priorRows, row.LawHolds (law.map Prod.fst) := by
  constructor
  · intro admitted
    refine ⟨(kernel.jointMoments_iff grid.target grid.outcomes grid.targetComplete grid.outcomesComplete law).mp
      (fun row included => admitted.2 row (List.mem_append_left _ included)), fun row included => ?_⟩
    exact (priorMoment_iff row law).mp
      (admitted.2 _ (List.mem_append_right _ (List.mem_map_of_mem included)))
  · intro fitted
    refine ⟨(fun atom _ _ => grid.pairsComplete atom.1), fun row included => ?_⟩
    rcases List.mem_append.mp included with kernelRows | sourceRows
    · exact (kernel.jointMoments_iff grid.target grid.outcomes grid.targetComplete grid.outcomesComplete law).mpr
        fitted.1 row kernelRows
    · obtain ⟨constraint, listed, rfl⟩ := List.mem_map.mp sourceRows
      exact (priorMoment_iff constraint law).mpr (fitted.2 constraint listed)

omit [DecidableEq H] in
private theorem row_held_by_sameLaw (row : MomentInterval H) {p q : Distro H}
    (same : p.SameLaw q) (holds : row.LawHolds p) : row.LawHolds q := by
  have observed : SignedRatio.Equiv (row.mean p) (row.mean q) := same.rationalExpectation _
  exact ⟨(SignedRatio.le_congr (SignedRatio.equiv_refl _) observed).mp holds.1,
    (SignedRatio.le_congr observed (SignedRatio.equiv_refl _)).mp holds.2⟩

theorem joint_fits_referenceProblem (grid : TargetGrid H Y) (fallback : H × Y) (priorRows : List (MomentInterval H))
    (prior : Distro H) :
    (kernel.referenceProblem grid fallback priorRows).Admissible (kernel.joint prior) ↔
      ∀ row ∈ priorRows, row.LawHolds prior := by
  have marginal := kernel.joint_marginal prior
  constructor
  · intro admitted row included
    exact row_held_by_sameLaw row marginal
      (((kernel.referenceProblem_iff grid fallback priorRows (kernel.joint prior)).mp admitted).2 row included)
  · intro priorFits
    refine ⟨(fun atom _ _ => grid.pairsComplete atom.1), fun row included => ?_⟩
    rcases List.mem_append.mp included with experimental | priorRowsOnly
    · exact kernel.joint_satisfies_moments grid.target grid.outcomes grid.targetComplete grid.outcomesComplete prior _ experimental
    · obtain ⟨constraint, listed, rfl⟩ := List.mem_map.mp priorRowsOnly
      exact (priorMoment_iff constraint _).mpr (row_held_by_sameLaw constraint marginal.symm (priorFits constraint listed))

open ExactLog in
/-- The selected rational prior from a jointly feasible approximation
has an actual sampling law realizing the certified information value. -/
theorem referenceWitness (grid : TargetGrid H Y) (fallback : H × Y) (priorRows : List (MomentInterval H))
    {tolerance : QProb} (answer : grid.InformationApproximation (kernel.referenceProblem grid fallback priorRows) tolerance) :
    let prior := answer.witness.val.map Prod.fst
    (∀ row ∈ priorRows, row.LawHolds prior) ∧
    Equiv (grid.information answer.witness.val) (grid.information (kernel.joint prior)) := by
  have feasible := (kernel.referenceProblem_iff grid fallback priorRows answer.witness.val).mp answer.witness.property
  exact ⟨feasible.2, grid.information_sameLaw feasible.1⟩

open ExactLog in
/-- The joint-law certificate bounds information gain for every
admissible prior in the original fixed-kernel model. -/
theorem reference_upper (grid : TargetGrid H Y) (fallback : H × Y) (priorRows : List (MomentInterval H))
    {tolerance : QProb} (answer : grid.InformationApproximation (kernel.referenceProblem grid fallback priorRows) tolerance)
    (prior : Distro H) (admitted : ∀ row ∈ priorRows, row.LawHolds prior) :
    let witness := answer.witness.val.map Prod.fst
    let e := ofQProb tolerance
    LE (grid.information (kernel.joint prior)) (add (grid.information (kernel.joint witness)) (add (add e e) e)) := by
  have fitted := (kernel.joint_fits_referenceProblem grid fallback priorRows prior).mpr admitted
  exact (le_congr (equiv_refl _)
    (add_congr (kernel.referenceWitness grid fallback priorRows answer).2 (equiv_refl _))).mp
      (answer.upper (kernel.joint prior) fitted)

/-- Select an information reference for this fixed experimental kernel.
Its linear evidence constraints apply to the hypothesis marginal. -/
def solveReference (grid : TargetGrid H Y) (fallback : H × Y) (priorRows : List (MomentInterval H))
    (tolerance : QProb) (positive : 0 < tolerance.num) :
    grid.InformationResult (kernel.referenceProblem grid fallback priorRows) tolerance :=
  grid.solveInformation (kernel.referenceProblem grid fallback priorRows) tolerance positive

end Thesis.Probability.Distros.TicketLikelihood
