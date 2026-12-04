import Thesis.CausalTransport.CliqueDistrictConditionalBounds
import Thesis.CausalTransport.CliqueDistrictFeasibility

namespace Thesis.Causality.Examples.CliqueDistrictFeasibility

open Probability

/-!
# Exact compatibility at a graph with two singleton districts

With no directed or bidirected edges, the two recorded bits are
independent. A law with a deterministic first bit and a biased second
bit fits, even though two cells are null. The perfectly correlated
fair-bit law fails: its next-bit probability at the two positive
prefixes would force incompatible constraints on the second factor.
Both regressions evaluate the actual certified feasibility solver.
-/

private def signature : ObservedSignature where
  count := 2
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := fun _ value => by cases value <;> decide
  value_nodup := fun _ => by decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by
    intro _ _ present
    exact Bool.noConfusion present

private def graph : ObservedGraph signature where
  bidirected := fun _ _ => false
  bidirected_symmetric := id
  bidirected_irreflexive := fun _ => rfl

private def districts : CliqueDistrictPartition graph where
  count := 2
  owner := id
  bidirected_iff := by
    intro first second
    constructor
    · exact Bool.noConfusion
    · rintro ⟨different, equal⟩
      exact False.elim (different equal)

private def assignment (first second : Bool) : signature.Assignment :=
  fun node => if node.val = 0 then first else second

private def biased : FiniteProbRecord signature.Assignment :=
  ⟨[(assignment false false, 1), (assignment false true, 2)], 3, by decide, rfl⟩

private def correlated : FiniteProbRecord signature.Assignment :=
  ⟨[(assignment false false, 1), (assignment true true, 1)], 2, by decide, rfl⟩

theorem biased_feasible : (districts.solveFit biased).isFeasible = true := by
  decide +kernel

theorem correlated_infeasible : (districts.solveFit correlated).isFeasible = false := by
  decide +kernel

/-- The failure concerns the whole original hidden-DAG class at this
projection, even if the hidden DAG has unused or private latent nodes. -/
theorem correlated_no_model :
    ¬ ∃ model : ProjectedHiddenDAGModel graph, CliqueDistrictPartition.NativeFits correlated model := by
  intro fitted
  have accepted := (districts.solveFit_feasible_iff correlated).mpr fitted
  rw [correlated_infeasible] at accepted
  exact Bool.noConfusion accepted

private def emptyReadoutGrid : Distros.EntropyGrid Unit := ⟨[()], by decide⟩

private theorem emptyReadoutComplete (value : Unit) : value ∈ emptyReadoutGrid.cells := by cases value; decide

-- The native upper solver classifies inconsistent observations before
-- any chart search or evidence normalization.
#guard match districts.solveConditionalEntropyUpper correlated (HardIntervention.empty signature)
    (fun _ => true) (fun _ => ()) emptyReadoutGrid emptyReadoutComplete QProb.one (by decide) with
  | .incompatible .. => true
  | _ => false


private def bitSignature : ObservedSignature where
  count := 1
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := fun _ bit => by cases bit <;> simp
  value_nodup := fun _ => by decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by intro _ _ impossible; cases impossible

private def bitGraph : ObservedGraph bitSignature where
  bidirected := fun _ _ => false
  bidirected_symmetric := id
  bidirected_irreflexive := fun _ => rfl

private def bitDistricts : CliqueDistrictPartition bitGraph :=
  ⟨1, id, fun _ _ => ⟨Bool.noConfusion, fun pair => False.elim (pair.1 pair.2)⟩⟩

private def fair : FiniteProbRecord bitSignature.Assignment :=
  ⟨[(fun _ => false, 1), (fun _ => true, 1)], 2, by decide, rfl⟩

private def firstBit (state : bitSignature.Assignment) : Bool := state ⟨0, by decide⟩

private def bitGrid : Distros.EntropyGrid Bool := ⟨[false, true], by decide⟩

private theorem bitComplete (value : Bool) : value ∈ bitGrid.cells := by cases value <;> decide

-- The two positive observed cells force a single catalogue point.
-- The readout still varies on the evidence, so this executes the
-- chart and tolerance-witness pipeline rather than the point-mass case.
#guard match bitDistricts.solveConditionalEntropyUpper fair (HardIntervention.empty bitSignature)
    (fun _ => true) firstBit bitGrid bitComplete QProb.one (by decide) with
  | .bounded sharp (.allSupported _) =>
    decide (QProb.Equiv (sharp.witness.conditionalValue firstBit) ⟨1, 2, by decide⟩) &&
    decide (SignedRatio.LE (SignedRatio.sub sharp.upper sharp.lower) QProb.one.toSignedRatio)
  | _ => false

end Thesis.Causality.Examples.CliqueDistrictFeasibility
