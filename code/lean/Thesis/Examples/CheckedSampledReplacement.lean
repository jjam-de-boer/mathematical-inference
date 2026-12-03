import Thesis.CausalTransport.CheckedSampledReplacement
import Thesis.Examples.SampledReplacementVerdict

/-!
A single declared cohort measures two readings from each original unit.
The paired sample keeps the diagonal and off-diagonal counts separate.
In the unresolved case both kinds of native population satisfy the same
four bands. The incompatible case supplies a genuine-shaped report that
contradicts the fixed fair-bit margins.
-/

namespace Thesis.Examples.CheckedSampledReplacement

open Probability Probability.Distros Causality.CoupledSerialHost
open Thesis.Examples.CoupledReplacement (setup marginals agreement)
open Thesis.Examples.IntervalReplacementVerdict (tolerance)
open Thesis.Examples.SampledReplacementVerdict (plan observed)

def study : SampledReplacement setup 1 1 :=
  ⟨⟨marginals, [], by decide⟩, plan, by decide⟩

def strong : List (plan.experiment.Outcome × Nat) := plan.labelledCounts observed

def boundary : List (plan.experiment.Outcome × Nat) := plan.labelledCounts (fun outcome =>
  let pair : Bool × Bool := outcome
  if pair.1 == pair.2 then 5000 else 15000)

def contrary : List (plan.experiment.Outcome × Nat) := plan.labelledCounts (fun outcome =>
  if (show Bool × Bool from outcome) == (false, false) then 40000 else 0)

def excess : List (plan.experiment.Outcome × Nat) := plan.labelledCounts (fun outcome =>
  if (show Bool × Bool from outcome) == (false, false) then 40001 else 0)

def verdictCode (report : List (plan.experiment.Outcome × Nat)) : Nat :=
  match study.check tolerance [agreement] report with
  | .malformed => 0
  | .checked _ (.inconsistent _) => 1
  | .checked _ (.safe ..) => 2
  | .checked _ (.violation ..) => 3
  | .checked _ (.unresolved ..) => 4

def oppositeChanges : Option (SignedRatio × SignedRatio) :=
  match study.check tolerance [agreement] boundary with
  | .checked _ (.unresolved good _ _ bad) => some (good.change agreement, bad.host.change bad.test)
  | _ => none

def bands (report : List (plan.experiment.Outcome × Nat)) : Option (List (Nat × Nat × Nat)) :=
  (plan.checkReport report).map fun checked => plan.categories.map fun outcome =>
    let band := checked.entry.bands outcome
    (band.lower.num, band.upper.num, band.lower.den)

#guard verdictCode excess == 0
#guard verdictCode (((false, false), 0) :: strong) == 0
#guard verdictCode contrary == 1
#guard verdictCode strong == 2
#guard verdictCode strong.reverse == 2
#guard verdictCode boundary == 4
#guard bands boundary == some [(3000, 7000, 40000), (13000, 17000, 40000), (13000, 17000, 40000), (3000, 7000, 40000)]
#guard decide (QProb.Equiv plan.failureBound ⟨1, 25, by decide⟩)
#guard match oppositeChanges with
  | some (safe, bad) => decide (Within tolerance safe ∧ ¬ Within tolerance bad)
  | none => false

end Thesis.Examples.CheckedSampledReplacement
