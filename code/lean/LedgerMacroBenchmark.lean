import Thesis.Examples.LedgerMacroRealization

/-! Run with `lake env lean --run LedgerMacroBenchmark.lean` from the Lean project. -/

open Thesis.Examples.LedgerMacroRealization

def main : IO Unit := do
  let some evidenceCost := evidenceWinnerCost | throw (IO.userError "Expected an evidence-only winner")
  let some macroCost := macroWinnerCost | throw (IO.userError "Expected an executable coarse SCM")
  if evidenceCost != 1 || macroCost != 2 || !cheaperRefuted || !macroExecutes then
    throw (IO.userError "Unexpected macro realization outcome")
  IO.println s!"Evidence-only winner costs {evidenceCost} and keeps both bits on an edgeless graph"
  IO.println "The edgeless graph cannot realize the two retained laws"
  IO.println s!"Executable winner costs {macroCost} and reproduces both joint laws"
