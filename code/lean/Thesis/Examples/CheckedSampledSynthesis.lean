import Thesis.CausalTransport.CheckedSampledSynthesis
import Thesis.Examples.WholeHostSynthesis
import Thesis.Examples.SampledReplacementVerdict

namespace Thesis.Examples.CheckedSampledSynthesis

open Probability Causality WholeHost CoupledSerialHost
open Thesis.Examples.WholeHostSynthesis (install agreement protocol)

/-- Each original unit supplies one agreement reading. The report's
bands are appended to the original evidence before choosing the macro. -/
def study : SampledSynthesis (install none) :=
  ⟨⟨3, .single agreement, Thesis.Examples.SampledReplacementVerdict.plan.design⟩, by decide⟩

def sampleChoosesMacro : Bool :=
  let tolerance : QProb := ⟨1, 2, by decide⟩
  match study.check protocol tolerance [agreement] [(false, 0), (true, 40000)] with
  | some ⟨_, .synthesized found⟩ =>
    let lifted := found.liftNative found.retained.reference found.retained.compatible
    decide (Within tolerance (lifted.val.change agreement))
  | _ => false

#guard sampleChoosesMacro

end Thesis.Examples.CheckedSampledSynthesis
