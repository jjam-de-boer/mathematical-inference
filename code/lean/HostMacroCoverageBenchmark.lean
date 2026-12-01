import Thesis.Examples.HostMacroCoverage

/-! Run from the Lean project with `lake env lean --run HostMacroCoverageBenchmark.lean`. -/

open Thesis Probability Causality.CoupledSerialHost
open Thesis.Examples.HostMacroCoverage
open Thesis.Examples.CoupledReplacement (agreement)

def main : IO Unit := do
  let start ← IO.monoMsNow
  unless cost == some 2 do throw (IO.userError "Expected the covered cost-2 installation")
  let selectedAt ← IO.monoMsNow
  unless negativeJointFeasible do throw (IO.userError "Expected the restricted installation to have a joint law")
  let some prior := excludedPriorAgreement | throw (IO.userError "Expected a native counterexample to coverage")
  if QProb.Equiv prior .one then throw (IO.userError "The returned law would pass the restriction")
  let failureAt ← IO.monoMsNow
  match (installed false).checkCoverage, baseline.ledger.checkReplacement .zero [] with
  | .covered _ lift, .safe original fits .. =>
    let lifted := lift original fits
    let projected := (installed false).project lifted.val
    unless QProb.Equiv (projected.risk (.before, agreement)) (original.risk (.before, agreement)) do
      throw (IO.userError "Lifting changed the original prior-agreement readout")
    let liftedAt ← IO.monoMsNow
    IO.println s!"Select a covered two-to-one collapse in {selectedAt - start} ms"
    IO.println s!"Replay an excluded original law in {failureAt - selectedAt} ms"
    IO.println s!"Check coverage and lift a compatible original population in {liftedAt - failureAt} ms"
  | _, _ => throw (IO.userError "Expected an executable lift")
