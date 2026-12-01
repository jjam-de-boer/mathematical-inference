import Thesis.Examples.ReplacementBoundaryFace

/-! Run from the Lean project with `lake env lean --run ToleranceBoundaryBenchmark.lean`.
Pass `face` to measure the confined-face case separately. -/

open Thesis.Examples.ReplacementToleranceBoundary
open Thesis.Examples.ReplacementBoundaryFace

def main (args : List String) : IO Unit := do
  let start ← IO.monoMsNow
  if args == ["face"] then
    unless boundaryOnly do throw (IO.userError "Expected a safe region confined to the boundary")
    unless boundaryFallbackDecides do throw (IO.userError "Expected the complete fallback to decide")
    let finished ← IO.monoMsNow
    IO.println s!"Boundary-only classification and complete fallback take {finished - start} ms"
  else
    unless agreementBoundaryFastPath do
      throw (IO.userError "Expected the prior-agreement readout to pass the boundary criterion")
    let finished ← IO.monoMsNow
    IO.println s!"Single agreement readout passes the boundary criterion in {finished - start} ms"
