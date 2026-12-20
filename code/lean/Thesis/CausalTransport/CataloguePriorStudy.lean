import Thesis.CausalTransport.CataloguePosteriorBounds
import Thesis.CausalTransport.CatalogueDesign
import Thesis.Probability.Distros.PrefixPriorCode

/-!
A finite study evaluates the same target under a declared protocol
and datum, a family of permitted prior weights, and an optional
decodable reference. It reports the full family answer independently
of the value at any one reference. The possible follow-up protocols
are evaluated using their complete transcript laws.
-/

namespace Thesis.Causality.CataloguePriorStudy

open Probability Probability.Distros
open Probability.Distros.RationalLinear
open CataloguePosteriorBounds

structure Study (models : Nat) where
  sampling : CatalogueDesign.Protocol models
  datum : Event sampling.Transcript
  target : Fin models → SignedRatio
  constraints : List (Inequality models)
  followups : List (CatalogueDesign.Protocol models)

namespace Study

variable {models : Nat} (study : Study models)

def problem : Problem models :=
  Problem.ofTables study.constraints (fun i => (study.sampling.law i).record.probVal study.datum)
    (fun i => ((study.sampling.law i).record.probVal_bounds study.datum).2) study.target

def bounds : study.problem.Result := study.problem.solve

def design : CatalogueDesign.Result (fun _ => true) study.target study.followups :=
  CatalogueDesign.check (fun _ => true) study.target study.followups

/-- The selected reference can violate the declared constraints or have
null likelihood. Both findings concern that reference and leave the
family-wide verdict and design available. -/
inductive ReferenceResult (problem : Problem models) where
  | outsideFamily
  | unsupported (prior : problem.Prior)
  | posterior (point : problem.SupportedPrior)

/-- Use the semantics of a prior law, including a quotient or fitted
reference. Feasibility and conditioning support are both checked. -/
def evaluate (prior : Distro (Fin models)) : ReferenceResult study.problem :=
  let weights := fun i => (prior.pmf i).toSignedRatio
  if valid : Satisfies study.problem.rows weights then
    let admitted : study.problem.Prior := ⟨weights, valid⟩
    if live : 0 < (study.problem.evidence admitted).num then .posterior ⟨admitted, live⟩
    else .unsupported admitted
  else .outsideFamily

/-- Decode descriptions in the given language. Equivalent descriptions
contribute to the same semantic class through probability mass. -/
def evaluateCode {Description : Type u} (code : PrefixPriorCode.Tree Description)
    (meaning : Description → Fin models) (nonemptyCode : 0 < (code.mass topEvent).num) :
    ReferenceResult study.problem :=
  study.evaluate (code.semanticPrior meaning nonemptyCode)

/-- Report a reference answer and the certified family range together.
This selects no reference when a user supplies only the constraints. -/
def withReference (prior : Distro (Fin models)) : study.problem.Result × ReferenceResult study.problem :=
  (study.bounds, study.evaluate prior)

end Study
end Thesis.Causality.CataloguePriorStudy
