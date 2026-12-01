import Thesis.Examples.ReplacementToleranceBoundary

/-! Run from the Lean project with `lake env lean --run ToleranceBoundaryBenchmark.lean`. -/

open Thesis.Examples.ReplacementToleranceBoundary

def main : IO Unit := do
  let start ← IO.monoMsNow
  unless agreementBoundaryFastPath do
    throw (IO.userError "Expected the prior-agreement readout to pass the boundary criterion")
  let fastDone ← IO.monoMsNow
  unless boundaryOnly do throw (IO.userError "Expected a safe region confined to the boundary")
  unless boundaryFallbackDecides do throw (IO.userError "Expected the complete fallback to decide")
  let fallbackDone ← IO.monoMsNow
  IO.println s!"Single agreement readout passes the boundary criterion in {fastDone - start} ms"
  IO.println s!"Boundary-only classification and complete fallback take {fallbackDone - fastDone} ms"
