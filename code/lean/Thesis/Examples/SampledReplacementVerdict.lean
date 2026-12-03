import Thesis.CausalTransport.SampledIntervalLedger
import Thesis.Examples.IntervalReplacementVerdict

/-!
Fixed design: 40,000 independent population units. On each unit read
the original first output and downstream output together. The count
radius is 2,000. The checked four-cell failure bound is 1/25. The count
table is an example of a possible observed report.
-/

namespace Thesis.Examples.SampledReplacementVerdict

open Probability Probability.Distros Causality.CoupledSerialHost
open Thesis.Examples.CoupledReplacement (setup marginals agreement readFirst readNext)
open Thesis.Examples.IntervalReplacementVerdict (RunType tolerance)

def plan : SamplePlan RunType :=
  ⟨90, .paired (.before, readFirst) (.before, readNext), ⟨40000, by decide, 2000, by decide⟩⟩

def observed (outcome : plan.experiment.Outcome) : Nat :=
  let pair : Bool × Bool := outcome
  if pair.1 == pair.2 then 8000 else 12000

def measured : IntervalEntry RunType := plan.entry observed

def ledger : IntervalLedger setup 1 1 := ⟨marginals, [measured], by decide⟩

def checked : Bool :=
  match ledger.check tolerance [agreement] with
  | .safe .. => true
  | _ => false

def reportedBands : List (Nat × Nat × Nat) :=
  plan.experiment.labels.enumeration.map fun outcome =>
    let band := measured.bands outcome
    (band.lower.num, band.upper.num, band.lower.den)

#guard (plan.experiment.labels.enumeration.map observed).sum == plan.design.trials
#guard reportedBands == [(6000, 10000, 40000), (10000, 14000, 40000), (10000, 14000, 40000), (6000, 10000, 40000)]
#guard decide (QProb.Equiv plan.failureBound ⟨1, 25, by decide⟩)
#guard checked

end Thesis.Examples.SampledReplacementVerdict
