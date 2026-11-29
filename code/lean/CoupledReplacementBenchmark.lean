import Thesis.Examples.CoupledReplacement

/-! Run with `lake env lean --run CoupledReplacementBenchmark.lean` from the Lean project. -/

open Thesis Probability
open Thesis.Examples.CoupledReplacement

private def ratio (value : SignedRatio) : String :=
  let common := Nat.gcd value.num.natAbs value.den
  let num := value.num / Int.ofNat common
  let den := value.den / common
  if den = 1 then toString num else s!"{num}/{den}"

private def printBounds (label : String) (result : Option (SignedRatio × SignedRatio))
    (expectedLower expectedUpper : SignedRatio) : IO Unit := do
  let some (lo, hi) := result | throw (IO.userError s!"{label} should admit a coupling")
  if ¬ (SignedRatio.Equiv lo expectedLower ∧ SignedRatio.Equiv hi expectedUpper) then
    throw (IO.userError s!"Unexpected interval for {label}")
  IO.println s!"{label} gives signed risk change [{ratio lo}, {ratio hi}]"

def main : IO Unit := do
  printBounds "Fair marginals alone" (risks marginals) (.neg .one) .one
  printBounds "The paired observation" (risks paired) (.neg .one) (.neg .one)
  let some change := counterexampleChange | throw (IO.userError "Expected a counterexample")
  if ¬ SignedRatio.Equiv change (.neg .one) then throw (IO.userError "Unexpected native risk change")
  IO.println s!"The returned native host witnesses a change of {ratio change}"
  if !pairedSafe || !inconsistentExcluded then throw (IO.userError "Incorrect tolerance classification")
  IO.println "The downstream-only test passes zero tolerance and contradictory evidence is rejected"
  if ¬ SignedRatio.Equiv (independent.change agreement) .zero then
    throw (IO.userError "Independent sources should preserve agreement risk")
  IO.println "The independent coupling gives zero change, as certified by serial replacement"
