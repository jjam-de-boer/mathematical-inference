import Thesis.Causality.OrbitMomentEntropy

/-!
# A pair of interchangeable states and one fixed state

The observation law consists of two occurrences of the left state and
a recorded null fixed state. Averaging assigns one half to either state
of the pair. It leaves the fixed state's mass zero. A second invariant
reference puts half of its mass on the fixed state. Its extra support
must count in KL, so its divergence from the original observation law
is two bits, rather than the one bit obtained with the averaged law.
-/

namespace Thesis.Examples.SymmetryEntropy

open Probability Probability.Distros Causality.FiniteSymmetry

private def flip : Option Bool → Option Bool
  | none => none
  | some value => some (!value)

private theorem flip_twice (value : Option Bool) : flip (flip value) = value := by
  cases value with
  | none => rfl
  | some bit => cases bit <;> rfl

private def action : Action bitGroup (Option Bool) := involutionAction flip flip_twice
private def grid : EntropyGrid (Option Bool) := ⟨[none, some false, some true], by decide⟩
private def original : Distro (Option Bool) :=
  ⟨⟨[(some false, 1), (some false, 1), (none, 0)], 2, by decide, by decide⟩⟩
private def reference : Distro (Option Bool) :=
  ⟨⟨[(some false, 1), (some true, 1), (none, 2)], 4, by decide, by decide⟩⟩

private theorem grid_complete (value : Option Bool) : value ∈ grid.cells := by
  cases value with
  | none => decide
  | some bit => cases bit <;> decide

private theorem stable (g : bitGroup.Carrier) (value : Option Bool) (_ : value ∈ grid.cells) :
    action.act g value ∈ grid.cells :=
  grid_complete _

private theorem originalSupport : original.AlmostSurely (fun value => value ∈ grid.cells) :=
  fun atom _ _ => grid_complete atom.1

private theorem referenceSupport : reference.AlmostSurely (fun value => value ∈ grid.cells) :=
  fun atom _ _ => grid_complete atom.1

private theorem averagedSupport : (action.average original).AlmostSurely (fun value => value ∈ grid.cells) :=
  action.average_support original grid originalSupport stable

private theorem dominated : original.GridAbsolutelyContinuous reference grid := by
  change ∀ cell ∈ grid.cells, 0 < (original.pmf cell).num → 0 < (reference.pmf cell).num
  decide +kernel

private def bits (amount : Nat) : ExactLog :=
  ExactLog.log (PositiveRatio.ofNat (2 ^ amount) (Nat.pow_pos (by decide)))

/-- The averaged law retains the empty orbit without assigning it mass. -/
example : ((action.average original).pmf none).num = 0 := by decide +kernel

/-- The nontrivial orbit gains one full bit when averaged. -/
example : ExactLog.Equiv
    (ExactLog.sub ((action.average original).entropy grid averagedSupport) (original.entropy grid originalSupport))
    (bits 1) := by
  refine ExactLog.equiv_trans (action.entropy_gain original grid originalSupport stable) ?_
  decide +kernel

/-- The original reference's other orbit matters even though it is never
observed. In this direction the comparison has a finite two-bit value. -/
example : ExactLog.Equiv
    (original.relativeEntropyOnSupport reference grid originalSupport referenceSupport dominated) (bits 2) := by
  decide +kernel

/-- Reversing the comparison supplies positive mass where the new
reference assigns zero, which is an explicit infinite-KL case. -/
example : reference.checkRelativeEntropy original grid referenceSupport originalSupport = .supportMismatch := by
  apply (reference.checkRelativeEntropy_supportMismatch_iff original grid referenceSupport originalSupport).mpr
  intro allowed
  have impossible := allowed none (grid_complete _) (by decide +kernel)
  exact (by decide +kernel : ¬ 0 < (original.pmf none).num) impossible

private def orbitQuotient : OrbitQuotient bitGroup (Option Bool) Bool where
  action := action
  source := grid
  sourceComplete := grid_complete
  target := ⟨[false, true], by decide⟩
  targetComplete := by intro orbit; cases orbit <;> decide
  label := Option.isSome
  representative := fun orbit => if orbit then some false else none
  covers := by intro orbit; cases orbit <;> rfl
  sameOrbit := by
    intro base value
    cases base with
    | none =>
        cases value with
        | none => decide +kernel
        | some bit => cases bit <;> decide +kernel
    | some bit =>
        cases bit <;> cases value with
        | none => decide +kernel
        | some other => cases other <;> decide +kernel

private def zeroFixed : MomentInterval (Option Bool) :=
  MomentInterval.exact (fun value => if value.isSome then 0 else 1) SignedRatio.zero

private def constrained : PartialMomentProblem (Option Bool) :=
  ⟨grid.cells, none, by decide, grid.distinct, [zeroFixed]⟩

private theorem invariantRows : orbitQuotient.InvariantMoments constrained := by
  intro row listed g value
  change row ∈ [zeroFixed] at listed
  obtain rfl := List.mem_singleton.mp listed
  cases g <;> cases value <;> rfl

private theorem originalFeasible : constrained.Admissible original := by
  refine ⟨originalSupport, ?_⟩
  intro row listed
  change row ∈ [zeroFixed] at listed
  obtain rfl := List.mem_singleton.mp listed
  unfold MomentInterval.LawHolds
  decide +kernel

/-- In the reduced problem the occupied orbit is a point law, but its
physical multiplicity supplies one bit to the original objective. -/
example : ExactLog.Equiv (orbitQuotient.entropyObjective (orbitQuotient.compress original)) (bits 1) := by
  decide +kernel

/-- The forced-zero fixed state survives both exact feasible transfers. -/
example : constrained.Admissible (orbitQuotient.lift (orbitQuotient.compress original)) :=
  orbitQuotient.lift_admissible constrained grid_complete invariantRows _
    (orbitQuotient.compress_admissible constrained invariantRows original originalFeasible)

end Thesis.Examples.SymmetryEntropy
