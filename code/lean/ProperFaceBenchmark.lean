import Thesis.Examples.ReplacementProperFace

/-! Run with `lake env lean --run ProperFaceBenchmark.lean CASE METHOD`.
Use the same CASE for both methods. `decides` uses agreement, and
`departure` uses the marginal. Methods are `face` and `two`. -/

open Thesis.Examples.ReplacementProperFace

def main (args : List String) : IO Unit := do
  let [scenario, method] := args
    | throw (IO.userError "Expected [decides|departure] [face|two]")
  unless scenario == "decides" || scenario == "departure" do
    throw (IO.userError "Unknown proper-face case")
  let deciding := scenario == "decides"
  let start ← IO.monoMsNow
  unless (if method == "face" then properFaceAccepts deciding
          else if method == "two" then twoPopulationsAccepts deciding else false) do
    throw (IO.userError "The checker did not produce the expected native verdict")
  let finish ← IO.monoMsNow
  IO.println s!"{scenario} {method} {finish - start} ms"
