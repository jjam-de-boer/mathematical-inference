import Thesis.CausalTransport.CliqueParityExactChecker
import Thesis.CausalTransport.NativeCounterfactualFactualReadout

namespace Thesis.Causality.ObservedGraph

open Probability

/-!
# Exact multiworld identification on the fixed-parity class

Once compatibility is decided, every finite conditional multiworld query
on a purely bidirected graph is readable from the observed law. The
classifier separates an incompatible law, a compatible law with null
query evidence, and a compatible law with a common rational answer.
-/

variable {S : ObservedSignature.{0}} (graph : ObservedGraph S)

inductive ParityQueryResult (observed : FiniteProbRecord S.Assignment) (query : CounterfactualQuery S) where
  | infeasible (refutes : ∀ model : ProjectedHiddenDAGModel graph, graph.ParityFits observed model → False)
  | undefined (witness : ProjectedHiddenDAGModel graph) (fit : graph.ParityFits observed witness)
      (allUndefined : ∀ model : ProjectedHiddenDAGModel graph, graph.ParityFits observed model →
        query.nativeDenote model.model = none)
  | identified (value : QProb) (witness : ProjectedHiddenDAGModel graph) (fit : graph.ParityFits observed witness)
      (allAgree : ∀ model : ProjectedHiddenDAGModel graph, graph.ParityFits observed model →
        Nonempty (ProbabilityResult.Equivalent (query.nativeDenote model.model) (some value)))

private theorem undefined_of_equiv {value : ProbabilityResult.Result}
    (same : ProbabilityResult.Equivalent value none) : value = none := by
  cases same
  rfl

/-- Classify a supplied query after deciding exact observational
compatibility on the fixed-parity binary domain. -/
def solveParityQuery (triangleFree : graph.TriangleFree)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (v : Fin S.count) → S.Value v → Bool)
    (decode : (v : Fin S.count) → Bool → S.Value v)
    (roundTrip : ∀ vertex value, decode vertex (readout vertex value) = value)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0)
    (query : CounterfactualQuery S) : graph.ParityQueryResult observed query := by
  cases graph.solveParityFit triangleFree noDirected readout decode roundTrip observed parity zero with
  | infeasible refutes => exact .infeasible refutes
  | feasible witness fit =>
    have agrees (model : ProjectedHiddenDAGModel graph) (fits : graph.ParityFits observed model) :
        Nonempty (ProbabilityResult.Equivalent
          (query.nativeDenote model.model) (query.factualResult observed)) :=
      ⟨query.nativeFactualResult_sound model.model observed fits (query.factualReadable_of_noDirected noDirected)⟩
    cases checked : query.factualResult observed with
    | none =>
      refine .undefined witness fit (fun model fits => ?_)
      obtain ⟨same⟩ := agrees model fits
      rw [checked] at same
      exact undefined_of_equiv same
    | some value =>
      refine .identified value witness fit (fun model fits => ?_)
      have same := agrees model fits
      rw [checked] at same
      exact same

end Thesis.Causality.ObservedGraph
