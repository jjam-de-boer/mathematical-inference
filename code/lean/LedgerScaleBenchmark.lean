import Thesis.Examples.LedgerScaleSelection

/-! Run with `lake env lean --run LedgerScaleBenchmark.lean` from the Lean project. -/

open Thesis Probability Causality Causality.ExactExperimentLedger Causality.CausalScaleSelection
open Thesis.Examples.LedgerScaleSelection

private def endpoint (value : SignedRatio) : String :=
  let reduced := ModelDescriptionCost.reducedMass ⟨value.num.natAbs, value.den, value.den_pos⟩
  if reduced.2 = 1 then toString reduced.1 else s!"{reduced.1}/{reduced.2}"

private def printPlan (label : String) (plan : Plan commonLedger) : IO Unit :=
  IO.println s!"{label} costs {plan.cost} and uses experiments {plan.origins.map (·.original.id)}"

def main : IO Unit := do
  printPlan "Retain both parent bits" separate
  printPlan "Retain only AND" merge
  let some joint := winningCost jointWorkload | throw (IO.userError "Conjunction workload has no winner")
  let some parent := winningCost parentWorkload | throw (IO.userError "Parent workload has no winner")
  IO.println s!"Cheapest exact conjunction answer costs {joint}"
  IO.println s!"Cheapest exact second-parent answer costs {parent}"
  match merge.candidate.check parentWorkload with
  | .fail (.query _ _ (.tooWide lower upper) _) =>
    IO.println s!"The AND merge leaves the second-parent probability in [{endpoint lower}, {endpoint upper}]"
  | _ => throw (IO.userError "Expected the AND merge to leave a nonzero width")
  if coalescenceRejected && unjustifiedSettingRejected then
    IO.println "The checker rejects discordant coalesced measurements and an unjustified unrecorded setting"
  else throw (IO.userError "Expected both invalid projections to fail")
