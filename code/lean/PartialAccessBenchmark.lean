import Thesis.Examples.SerialPartialAccessReplacement

/-! Run with `lake env lean --run PartialAccessBenchmark.lean` from the Lean project. -/

open Thesis Probability
open Thesis.Examples.PartialAccessReplacement Thesis.Examples.SerialPartialAccessReplacement

private def ratio (value : QProb) : String :=
  let common := Nat.gcd value.num value.den
  let num := value.num / common
  let den := value.den / common
  if den = 1 then toString num else s!"{num}/{den}"

private def printDistinction (label : String) (risks : Option (QProb × QProb)) : IO Unit := do
  let some (left, right) := risks | throw (IO.userError s!"{label} needs a distinguishing host")
  if QProb.Equiv left right then throw (IO.userError s!"{label} returned equal risks")
  IO.println s!"{label} gives native host risks {ratio left} and {ratio right}"

def main : IO Unit := do
  if !hiddenAgrees then throw (IO.userError "The hidden-bit replacement should pass")
  IO.println "Hiding the shared fair bit permits the replacement"
  printDistinction "Exposing the same bit" visibleWitnessRisks
  if !oneWorldAgrees then throw (IO.userError "The single-setting laws should agree")
  IO.println "The setting-dependent component passes every single-setting test"
  printDistinction "Testing two settings on the same unit" twoWorldWitnessRisks
  if !unsupportedCondition.isNone then throw (IO.userError "An unsupported condition must be undefined")
  IO.println "The impossible observation returns no conditional value"
  if ¬ (QProb.Equiv beforeRisk quarter ∧ QProb.Equiv afterRisk quarter) then
    throw (IO.userError "Both serial hosts must have risk 1/4")
  IO.println s!"Replacing two output-connected components preserves risk {ratio afterRisk}"
  let some before := beforeConditional | throw (IO.userError "The upstream true output must have support")
  let some after := afterConditional | throw (IO.userError "The replacement must preserve support")
  if ¬ (QProb.Equiv before after ∧ QProb.Equiv after ⟨1, 2, by decide⟩) then
    throw (IO.userError "Both serial hosts must have conditional risk 1/2")
  IO.println s!"Conditioning on the upstream output being true gives {ratio after} in both serial hosts"
