import Thesis.Examples.WholeHostRepeatedReport
import Thesis.Examples.WholeHostSmallObstruction

/-!
# Exact native host precision benchmark

Run from the Lean project with
`lake env lean --run HostPrecisionBenchmark.lean lazy larger`.
The first argument selects the solver. Use `eager` for the reference,
`lazy-regions` and `eager-regions` to count report regions, or
`reduced larger` to use the verified duplicate-reading reduction.
`compact quarter` runs the native fixed-radius obstruction replay.
An external resource cap is reported by the caller.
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

private def obstructionText (checked : Option Thesis.Examples.WholeHostSmallObstruction.Replay) : String :=
  let vectorText (point : Fin 2 → SignedRatio) :=
    "[" ++ rationalText (point 0) ++ ", " ++ rationalText (point 1) ++ "]"
  match checked with
  | none => "no certificate"
  | some report =>
    let rows := report.certificate.populations.map (fun old => vectorText old.val)
    s!"center {vectorText report.center}, {rows.length} original laws {rows}"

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
  | "reduced" =>
    if fixture == "larger" then
      runBenchmark name (fun _ => nativeText Thesis.Examples.WholeHostRepeatedReport.reducedThreshold)
    else throw (IO.userError "The reduced benchmark requires the larger fixture")
  | "compact" =>
    if fixture == "quarter" then
      runBenchmark name (fun _ => obstructionText Thesis.Examples.WholeHostSmallObstruction.replay)
    else throw (IO.userError "The compact obstruction uses the binary fixture")
  | _ => throw (IO.userError "Unknown solver")
