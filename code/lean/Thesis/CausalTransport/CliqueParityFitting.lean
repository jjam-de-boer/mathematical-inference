import Thesis.CausalTransport.ProjectedParityFactorization

namespace Thesis.Causality.ObservedGraph

open Probability
open ProjectedHiddenDAGModel (cliqueParityReadout)
open ParitySourceFactorization (xorOn)

/-!
# Realize a parity readout by a native model

This gives the converse to the parity factorization for binary observed
alphabets. Any supplied independent clique-bit laws and vertex offsets
define a finite rational SCM on the declared projection. A full-law
test on the readout therefore certifies an actual fitting native model.
-/

variable {S : ObservedSignature.{0}} (graph : ObservedGraph S)

private def parityBitSources : LatentExtension S where
  count := graph.cliqueRootCount
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by
    have complete : ∀ value : Bool, value ∈ [false, true] := by decide +kernel
    exact fun _ value => complete value
  valueDecidableEq := fun _ => inferInstance
  incident := graph.cliqueRootMask

private def parityRootModel (decode : (v : Fin S.count) → Bool → S.Value v)
    (offset : Fin S.count → Bool) (factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool) :
    FiniteLatentSCM S where
  latent := graph.parityBitSources
  factor := factors
  prior := FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors
  product_law := FiniteProduct.record_rectangular_probVal _ _ _
  mechanism := fun vertex _ inputs => decode vertex (Bool.xor (offset vertex)
    (xorOn (List.finRange graph.cliqueRootCount)
      (fun source => if present : graph.cliqueRootMask source vertex = true then inputs source present else false)))

/-- Actual rational model witnessing a fit of the parity readout. -/
def cliqueParityNative (decode : (v : Fin S.count) → Bool → S.Value v)
    (offset : Fin S.count → Bool) (factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool) :
    ProjectedHiddenDAGModel graph :=
  .ofModel (LatentRootNative.model (graph.parityRootModel decode offset factors)) graph.cliqueRootIncident_projected

theorem cliqueParityNative_event (decode : (v : Fin S.count) → Bool → S.Value v)
    (offset : Fin S.count → Bool) (factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool)
    (event : Event S.Assignment) :
    QProb.Equiv ((graph.cliqueParityNative decode offset factors).model.observationalValue event)
      ((FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors).probVal
        (fun bits => event (fun vertex => decode vertex (cliqueParityReadout graph offset bits vertex)))) := by
  let model := graph.parityRootModel decode offset factors
  refine QProb.equiv_trans (LatentRootNative.observationalValue model event) ?_
  refine QProb.equiv_trans (model.observationalValue_eq event) ?_
  change QProb.Equiv (model.prior.probVal _) (model.prior.probVal _)
  apply model.prior.probVal_congr
  intro bits
  apply congrArg event
  funext vertex
  change model.evalNodeUnder (FiniteLatentSCM.noIntervention S) bits vertex = _
  rw [model.evalNodeUnder_unforced _ bits vertex rfl]
  change decode vertex (Bool.xor (offset vertex)
    (xorOn (List.finRange graph.cliqueRootCount)
      (fun source => if graph.cliqueRootMask source vertex = true then bits source else false))) = _
  have access :
      (fun source : Fin graph.cliqueRootCount => if graph.cliqueRootMask source vertex = true then bits source else false) =
        fun source => graph.cliqueRootMask source vertex && bits source := by
    funext source
    cases graph.cliqueRootMask source vertex <;> rfl
  exact congrArg (fun input => decode vertex (Bool.xor (offset vertex)
    (xorOn (List.finRange graph.cliqueRootCount) input))) access

/-- At fixed parity, graph-wide fitting is equivalent to independent
clique-bit fitting on one finite graph. Empty and singleton cliques can
be held at false, including when a vertex is isolated. -/
theorem exists_cliqueParityFit_iff (triangleFree : graph.TriangleFree)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (v : Fin S.count) → S.Value v → Bool)
    (decode : (v : Fin S.count) → Bool → S.Value v)
    (roundTrip : ∀ vertex value, decode vertex (readout vertex value) = value)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0) :
    (∃ model : ProjectedHiddenDAGModel graph, ∀ event,
      QProb.Equiv (model.model.observationalValue event) (observed.probVal event)) ↔
    ∃ offset : Fin S.count → Bool, ∃ factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool,
      (∀ source, (∀ first second, graph.cliqueRootMask source first = true →
        graph.cliqueRootMask source second = true → first = second) → ((factors source).probVal id).num = 0) ∧
      ∀ event : Event S.Assignment,
        QProb.Equiv ((FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors).probVal
          (fun bits => event (fun vertex => decode vertex (cliqueParityReadout graph offset bits vertex))))
          (observed.probVal event) := by
  constructor
  · intro ⟨model, fit⟩
    obtain ⟨offset, factors, smallCliques, law⟩ :=
      model.exists_cliqueParityLaw triangleFree noDirected readout parity
        ((QProb.equiv_num_zero_iff (fit _)).mpr zero)
    refine ⟨offset, factors, smallCliques, fun event => ?_⟩
    have equation :
        (fun sample => event (fun vertex => decode vertex (readout vertex (sample vertex)))) = event := by
      funext sample
      apply congrArg event
      funext vertex
      exact roundTrip vertex (sample vertex)
    have transferred := law (fun bits => event (fun vertex => decode vertex (bits vertex)))
    change QProb.Equiv (model.model.observationalValue
      (fun sample => event (fun vertex => decode vertex (readout vertex (sample vertex))))) _ at transferred
    rw [equation] at transferred
    exact QProb.equiv_trans (QProb.equiv_symm transferred) (fit event)
  · intro ⟨offset, factors, _, fit⟩
    exact ⟨graph.cliqueParityNative decode offset factors, fun event =>
      QProb.equiv_trans (graph.cliqueParityNative_event decode offset factors event) (fit event)⟩

end Thesis.Causality.ObservedGraph
