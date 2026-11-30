import Thesis.Examples.ReplacementExperimentDesign

/-! Run with `lake env lean --run ReplacementExperimentBenchmark.lean` from the Lean project. -/

open Thesis Probability Examples.ReplacementExperimentDesign
open Causality.CoupledSerialHost (Within)

def main : IO Unit := do
  let some price := cost | throw (IO.userError "Expected a deciding design")
  let some (safe, fails) := separateWitness | throw (IO.userError "Expected native ambiguity witnesses")
  if price != 3 || trialsUsed != [52] || ¬ Within tolerance safe || Within tolerance fails then
    throw (IO.userError "Unexpected minimum or disagreement witness")
  IO.println "Separate fair marginals agree across a safe and an unsafe compatible population"
  IO.println s!"The cheapest deciding design costs {price} and reads both outputs on one unit"
  if !boundaryAccepted || !largerLossRejected then throw (IO.userError "Incorrect revealed decision")
  IO.println "The exact paired result giving change -1/2 is safe at tolerance 1/2"
  IO.println "The exact paired result giving change -1 is unsafe"
  if !emptyUnable || !alreadySettled || !unableWithMarginals || !inconsistentReported then
    throw (IO.userError "Incorrect boundary classification")
  IO.println "The empty menu reports ambiguity unless the baseline already settles the decision"
