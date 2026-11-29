import Thesis.Examples.HostSafeMacroSelection

/-! Run with `lake env lean --run HostSafeMacroBenchmark.lean` from the Lean project. -/

open Thesis Probability Examples.HostSafeMacroSelection

def main : IO Unit := do
  let some winner := cost | throw (IO.userError "Expected a host-safe macro")
  let some loss := cheaperViolation | throw (IO.userError "Expected a native test distinguishing the flip")
  if winner != 2 || ¬ SignedRatio.Equiv loss (.neg .one) || !coverageRejected || !restrictedSafe then
    throw (IO.userError "Unexpected result from the installation selector")
  IO.println "Cost 0 preserves the test on a restricted class but loses an admissible baseline coupling"
  IO.println "Cost 1 reproduces the retained law but can lower native agreement risk by 1"
  IO.println "Cost 2 reproduces the retained law and preserves the test over every admitted coupling"
