import Thesis.CausalTransport.ArticulationParityReduction

namespace Thesis.Causality.Examples.ArticulationParityReduction

open Probability

/-!
The diamond on vertices 0 through 3 meets the four-cycle
0–4–5–6–0 at vertex 0. The diamond uses two independent clique bits
and their conjunction at the shared vertex. In the coupled law the
first cycle bit is tied to one diamond bit. Both recovered regional
marginals survive, but the original projection forbids that dependence.
-/

private abbrev signature : ObservedSignature where
  count := 7
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  value_nodup := by intro _; decide
  defaultValue := fun _ => false
  valueDecidableEq := fun _ => inferInstance
  directed := fun _ _ => false
  directed_earlier := by intro _ _ impossible; cases impossible

local instance : DecidableEq signature.Assignment := signature.assignmentDecidableEq

private def incident (root : Fin 6) (vertex : Fin 7) : Bool :=
  if root = 0 then decide (vertex.val = 0 ∨ vertex.val = 1 ∨ vertex.val = 2)
  else if root = 1 then decide (vertex.val = 0 ∨ vertex.val = 1 ∨ vertex.val = 3)
  else if root = 2 then decide (vertex.val = 0 ∨ vertex.val = 4)
  else if root = 3 then decide (vertex.val = 4 ∨ vertex.val = 5)
  else if root = 4 then decide (vertex.val = 5 ∨ vertex.val = 6)
  else decide (vertex.val = 6 ∨ vertex.val = 0)

private def latent : LatentExtension signature where
  count := 6
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  valueDecidableEq := fun _ => inferInstance
  incident := incident

private def graph : ObservedGraph signature := latent.observedGraph

private def cut : ArticulationSplit graph where
  pivot := 0
  side := fun vertex => decide (vertex.val < 4)
  separates := by decide +kernel

private def binary : ArticulationSplit.BinaryEncoding signature where
  read := fun _ => id
  write := fun _ => id
  read_write := fun _ _ => rfl
  write_read := fun _ _ => rfl

private def readout (a b cycle : Bool) (vertex : Fin 7) : Bool :=
  if vertex = 0 then Bool.xor (a && b) cycle
  else if vertex = 1 then a || b
  else if vertex = 2 then a
  else if vertex = 3 then b
  else if vertex = 4 then cycle
  else false

private def observed (coupled : Bool) : FiniteProbRecord signature.Assignment where
  atoms := (List.finRange 8).map (fun unit =>
    let a := unit.val.testBit 0
    let b := unit.val.testBit 1
    let cycle := if coupled then a else unit.val.testBit 2
    (readout a b cycle, 1))
  den := 8
  den_pos := by decide
  total_mass := by cases coupled <;> decide +kernel

private def baseline : signature.Assignment := fun _ => false

/-- Independent regional draws replay exactly, even with the diamond's
nonadditive response at its internal overlap. -/
theorem independent_replays : cut.replayCheck binary (observed false) baseline = true := by
  decide +kernel

private def regionalCellCheck (side : Bool) : Bool :=
  signature.assignmentEnumeration.all (fun value => decide
    (QProb.Equiv ((cut.regionalLaw binary (observed true) baseline side).probVal (FiniteProbRecord.singletonEvent value))
      ((cut.regionalLaw binary (observed false) baseline side).probVal (FiniteProbRecord.singletonEvent value))))

theorem coupled_same_regional_laws (side : Bool) (event : Event signature.Assignment) :
    QProb.Equiv ((cut.regionalLaw binary (observed true) baseline side).probVal event)
      ((cut.regionalLaw binary (observed false) baseline side).probVal event) := by
  have checked : regionalCellCheck side = true := by cases side <;> decide +kernel
  apply FiniteProbRecord.probVal_extensional_of_singletons _ _ signature.assignmentEnumeration
    signature.assignmentEnumeration_nodup signature.assignmentEnumeration_complete _ event
  intro value
  exact of_decide_eq_true (List.all_eq_true.mp checked value (signature.assignmentEnumeration_complete value))

theorem coupled_fails_replay : cut.replayCheck binary (observed true) baseline = false := by
  decide +kernel

/-- The failed replay excludes every finite hidden-DAG fit of the
coupled complete law on the declared projection. -/
theorem coupled_refuted (model : ProjectedHiddenDAGModel graph) :
    ¬ graph.ParityFits (observed true) model := by
  intro fits
  obtain ⟨parts⟩ := cut.regionalFits_of_fit binary (fun _ _ => rfl) (observed true)
    false (by decide +kernel) baseline (by decide +kernel) model fits
  have checked : cut.replayCheck binary (observed true) baseline = true := parts.replayed
  rw [coupled_fails_replay] at checked
  cases checked

end Thesis.Causality.Examples.ArticulationParityReduction
