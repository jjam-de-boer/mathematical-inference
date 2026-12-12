import Thesis.Examples.WholeHostPrecision

/-!
# Exact native host precision benchmark

Run from the Lean project with
`lake env lean --run HostPrecisionBenchmark.lean lazy larger`.
The first argument selects the solver. Use `eager` for the reference
or `lazy-regions` and `eager-regions` to count the report regions
before the final projection. The second argument is `quarter` or
`larger`. An external resource cap is reported by the caller.
-/

open Thesis.Probability Thesis.Probability.Distros.RationalLinear Thesis.Causality.WholeHost
open Thesis.Examples.WholeHostPrecision

private def rationalText (ratio : SignedRatio) : String :=
  let factor := Nat.gcd ratio.num.natAbs ratio.den
  s!"{ratio.num / (factor : Int)}/{ratio.den / factor}"

private def thresholdText {read targets old joint : Nat} {problem : HostPrecisionProblem read targets old joint} :
    problem.Threshold → String
  | .positive sharp _ (.passes _) => rationalText sharp.value ++ " (closed)"
  | .positive sharp _ (.fails ..) => rationalText sharp.value ++ " (open)"
  | .zeroOnly .. => "zero only"
  | .zeroFails .. => "zero fails"
  | .inconsistent .. => "inconsistent"

private def regionText {n : Nat} (regions : LinearFormula n) : String :=
  s!"{regions.length} report regions, {(regions.map List.length).sum} atoms"

private def nativeText {selected : ObservationDesign installed}
    (checked : selected.PrecisionCheck protocol tolerance [tagOne]) : String :=
  match checked with
  | .verified _ _ threshold => thresholdText threshold
  | .invalid _ => "invalid protocol"
  | .incompatiblePorts _ => "incompatible ports"

@[noinline] private def runBenchmark (name : String) (run : Unit → String) : IO Unit := do
  IO.println s!"{name} started"
  (← IO.getStdout).flush
  IO.println s!"{name}: {run ()}"

def main (args : List String) : IO Unit := do
  let [solver, fixture] := args
    | throw (IO.userError "Expected a solver and a fixture")
  let selected : ObservationDesign installed ← match fixture with
    | "quarter" => pure design
    | "larger" => pure mixedDesign
    | _ => throw (IO.userError "Fixture must be quarter or larger")
  let problem := selected.precision protocol tolerance [tagOne]
  let name := solver ++ " " ++ fixture
  match solver with
  | "eager" => runBenchmark name (fun _ => nativeText (selected.checkPrecision protocol tolerance [tagOne]))
  | "lazy" => runBenchmark name (fun _ => nativeText (selected.checkPrecisionLazy protocol tolerance [tagOne]))
  | "eager-regions" => runBenchmark name (fun _ => regionText problem.compiled.obstructions)
  | "lazy-regions" => runBenchmark name (fun _ => regionText problem.lazyObstructions)
  | _ => throw (IO.userError "Solver must be eager, lazy, eager-regions or lazy-regions")
