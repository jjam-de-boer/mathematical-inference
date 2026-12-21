import Thesis.Causality.ArticulationSearch
import Thesis.CausalTransport.ArticulationParityReduction

namespace Thesis.Causality.ArticulationSplit

open Probability

/-!
# Recursive fitting by observed articulation splits

The graph search uses only the projection. Every split runs the exact
full-law replay check and then asks for the two recovered fits. Both
recursive calls remove an edge, although they keep the original
vertex labels. A region-closed graph predicate lets callers supply an
exact solver just for the unsplit regions of the class they handle.
-/

variable {S : ObservedSignature.{0}}

/-- At a terminal region the callback either produces a model of its
entire law or refutes every fit on its projection. The regional
closure proof transports the caller's graph hypotheses at each split.
A successful dispatch reconstructs one native witness on the input
graph. Failure certifies that no fitting model exists there. -/
def solveByArticulations (binary : BinaryEncoding S)
    (noDirected : ∀ first second, S.directed first second = false)
    (admissible : ObservedGraph S → Prop)
    (regionAdmissible : ∀ {graph}, admissible graph → (proper : ProperArticulation graph) →
      ∀ side, admissible (proper.split.region side))
    (solveLeaf : (graph : ObservedGraph S) → admissible graph → graph.findArticulation = none →
      (observed : FiniteProbRecord S.Assignment) → (parity : Bool) →
      (observed.probVal (parityMismatch binary.read parity)).num = 0 →
      (baseline : S.Assignment) → observed.support baseline = true → graph.ParityFitResult observed)
    (graph : ObservedGraph S) (allowed : admissible graph)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch binary.read parity)).num = 0)
    (baseline : S.Assignment) (live : observed.support baseline = true) :
    graph.ParityFitResult observed :=
  match found : graph.findArticulation with
  | none => solveLeaf graph allowed found observed parity zero baseline live
  | some proper => proper.split.solveWithRegions binary noDirected observed parity zero baseline live
      (fun _ side =>
        solveByArticulations binary noDirected admissible regionAdmissible solveLeaf
          (proper.split.region side) (regionAdmissible allowed proper side)
          (proper.split.regionalLaw binary observed baseline side) false
          (proper.split.regionalLaw_zero binary observed baseline side) binary.zeroAssignment
          (proper.split.regionalLaw_baseline_supported binary observed baseline live side))
termination_by graph.bidirectedEdgeCount
decreasing_by exact proper.region_edgeCount_lt side

end Thesis.Causality.ArticulationSplit
