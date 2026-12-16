import Thesis.CausalTransport.ProjectedHiddenDAGModels
import Thesis.Causality.ParitySourceSupport
import Thesis.Probability.FiniteRecordAlmostSure

namespace Thesis.Causality

open Probability

/-!
# Parity factorization throughout a triangle-free projection

Use the existing native-to-root reduction and group roots by their exact
observed child masks. A triangle-free graph has no clique with three
distinct vertices. Two of its distinct clique masks therefore cannot
share two vertices. This gives the incidence hypothesis for the parity
factorization for every original finite hidden DAG of the projection.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}

namespace ObservedGraph

def TriangleFree (graph : ObservedGraph S) : Prop :=
  ∀ ⦃first second third⦄, first ≠ second → first ≠ third → second ≠ third →
    graph.bidirected first second = true → graph.bidirected first third = true →
    graph.bidirected second third = true → False

/-- A clique containing two distinct vertices consists precisely of
those vertices when the graph is triangle-free. -/
theorem clique_eq_pair (triangleFree : graph.TriangleFree) {mask : NodeSet S} (clique : graph.IsClique mask)
    {left right : Fin S.count} (different : left ≠ right) (atLeft : mask left = true)
    (atRight : mask right = true) (vertex : Fin S.count) :
    mask vertex = (decide (vertex = left) || decide (vertex = right)) := by
  by_cases leftEq : vertex = left
  · subst vertex
    simpa only [decide_true, Bool.true_or] using atLeft
  by_cases rightEq : vertex = right
  · subst vertex
    simpa only [decide_true, Bool.or_true] using atRight
  have excluded : mask vertex = false := by
    cases value : mask vertex with
    | false => rfl
    | true =>
      exact False.elim (triangleFree different (Ne.symm leftEq) (Ne.symm rightEq)
        (clique left right atLeft atRight different)
        (clique left vertex atLeft value (Ne.symm leftEq))
        (clique right vertex atRight value (Ne.symm rightEq)))
  simpa only [decide_eq_false leftEq, decide_eq_false rightEq, Bool.false_or] using excluded

private theorem cliqueRootMask_injective (first second : Fin graph.cliqueRootCount)
    (same : graph.cliqueRootMask first = graph.cliqueRootMask second) : first = second := by
  have distinct := List.pairwise_iff_getElem.mp graph.cliqueMasks_nodup
  have compared := Nat.lt_trichotomy first.val second.val
  rcases compared with before | equal | after
  · exact False.elim (distinct first.val second.val first.isLt second.isLt before same)
  · exact Fin.ext equal
  · exact False.elim (distinct second.val first.val second.isLt first.isLt after same.symm)

theorem cliqueRootMask_singleOverlap (triangleFree : graph.TriangleFree) :
    ParitySourceFactorization.SingleOverlap graph.cliqueRootMask := by
  intro first second left right distinct firstLeft firstRight secondLeft secondRight
  by_cases same : left = right
  · exact same
  · have masks : graph.cliqueRootMask first = graph.cliqueRootMask second := by
      funext vertex
      exact (clique_eq_pair triangleFree (graph.cliqueRootMask_valid first) same firstLeft firstRight vertex).trans
        (clique_eq_pair triangleFree (graph.cliqueRootMask_valid second) same secondLeft secondRight vertex).symm
    exact False.elim (distinct (cliqueRootMask_injective first second masks))

end ObservedGraph

namespace ProjectedHiddenDAGModel

private theorem rootProjection_agrees (original : ProjectedHiddenDAGModel graph) (first second : Fin S.count) :
    original.model.toLatentRootSCM.latent.projectedBidirected first second = graph.bidirected first second :=
  (original.model.toLatentRootSCM_projectedGraph first second).trans (original.projected first second)

/-- Grouped independent factors indexed by the graph's clique masks. -/
def parityGrouped (original : ProjectedHiddenDAGModel graph) : FiniteLatentSCM S :=
  original.model.toLatentRootSCM.cliqueGroupedModel graph (rootProjection_agrees original)

theorem parityGrouped_observationalValue (original : ProjectedHiddenDAGModel graph) (event : Event S.Assignment) :
    QProb.Equiv (original.parityGrouped.observationalValue event) (original.model.observationalValue event) := by
  rw [← original.model.toLatentRootSCM_observationalValue event]
  exact original.model.toLatentRootSCM.cliqueGroupedModel_observationalValue graph
    (rootProjection_agrees original) event

/-- Every fitting original model with null parity mismatch has the
independent-clique representation and pointwise parity responses. The
grouped law retains the complete original observational law. -/
theorem parityGrouped_existsResponses (original : ProjectedHiddenDAGModel graph)
    (triangleFree : graph.TriangleFree) (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (vertex : Fin S.count) → S.Value vertex → Bool) (parity : Bool)
    (zero : (original.model.observationalValue (parityMismatch readout parity)).num = 0) :
    Nonempty (original.parityGrouped.ParityResponses readout) := by
  apply original.parityGrouped.exists_parityResponses readout noDirected
    (graph.cliqueRootMask_singleOverlap triangleFree) parity
  exact (QProb.equiv_num_zero_iff (original.parityGrouped_observationalValue _)).mpr zero

open ParitySourceFactorization (xorOn)

/-- Each observed bit takes its offset and the parity of the incident clique
bits. On a triangle-free graph only two-vertex cliques can have a nontrivial
bit in the representation below. -/
def cliqueParityReadout (graph : ObservedGraph S) (offset : Fin S.count → Bool)
    (bits : Fin graph.cliqueRootCount → Bool) (vertex : Fin S.count) : Bool :=
  Bool.xor (offset vertex)
    (xorOn (List.finRange graph.cliqueRootCount) (fun source => graph.cliqueRootMask source vertex && bits source))

private def firstCliqueVertex (graph : ObservedGraph S) (source : Fin graph.cliqueRootCount) : Option (Fin S.count) :=
  (List.finRange S.count).find? (graph.cliqueRootMask source)

private def cliqueResponseBit {original : ProjectedHiddenDAGModel graph}
    {readout : (vertex : Fin S.count) → S.Value vertex → Bool}
    (responses : original.parityGrouped.ParityResponses readout)
    (source : Fin graph.cliqueRootCount) (value : original.parityGrouped.latent.Value source) : Bool :=
  match firstCliqueVertex graph source with
  | none => false
  | some vertex => responses.delta source value vertex

private theorem delta_eq_incident_bit {original : ProjectedHiddenDAGModel graph}
    {readout : (vertex : Fin S.count) → S.Value vertex → Bool}
    (responses : original.parityGrouped.ParityResponses readout)
    (triangleFree : graph.TriangleFree) (source : Fin graph.cliqueRootCount)
    (value : original.parityGrouped.latent.Value source) (vertex : Fin S.count) :
    responses.delta source value vertex =
      (graph.cliqueRootMask source vertex && cliqueResponseBit responses source value) := by
  cases reads : graph.cliqueRootMask source vertex with
  | false => exact responses.unread source value vertex reads
  | true =>
    unfold cliqueResponseBit
    cases found : firstCliqueVertex graph source with
    | none =>
      have absent := List.find?_eq_none.mp found vertex (List.mem_finRange vertex)
      rw [reads] at absent
      exact False.elim (absent rfl)
    | some pivot =>
      have atPivot : graph.cliqueRootMask source pivot = true := List.find?_some found
      change responses.delta source value vertex = responses.delta source value pivot
      by_cases same : vertex = pivot
      · rw [same]
      · apply ParitySourceFactorization.eq_of_even_pair (responses.delta source value) vertex pivot same
        · intro other notVertex notPivot
          apply responses.unread
          change graph.cliqueRootMask source other = false
          rw [graph.clique_eq_pair triangleFree (graph.cliqueRootMask_valid source) same reads atPivot other]
          simp only [decide_eq_false notVertex, decide_eq_false notPivot, Bool.false_or]
        · exact responses.even source value

/-- At a zero- or one-vertex clique the bit is identically zero, since
a single changed observed output would violate the fixed parity. -/
private theorem cliqueResponseBit_no_pair {original : ProjectedHiddenDAGModel graph}
    {readout : (vertex : Fin S.count) → S.Value vertex → Bool}
    (responses : original.parityGrouped.ParityResponses readout)
    (source : Fin graph.cliqueRootCount)
    (atMostOne : ∀ first second, graph.cliqueRootMask source first = true →
      graph.cliqueRootMask source second = true → first = second)
    (value : original.parityGrouped.latent.Value source) : cliqueResponseBit responses source value = false := by
  unfold cliqueResponseBit
  cases found : firstCliqueVertex graph source with
  | none => rfl
  | some pivot =>
    have atPivot : graph.cliqueRootMask source pivot = true := List.find?_some found
    have only (v : Fin S.count) (different : v ≠ pivot) : responses.delta source value v = false := by
      cases read : graph.cliqueRootMask source v with
      | false => exact responses.unread source value v read
      | true => exact False.elim (different (atMostOne v pivot read atPivot))
    have sum := ParitySourceFactorization.xorOn_eq_at_single (responses.delta source value) pivot only
    exact sum.symm.trans (responses.even source value)

/-- Mapping each coordinate of a rectangular product to a bit retains a
rectangular product with the pushforward factors. This establishes the
whole bit law, including tests that couple multiple bits. -/
private theorem coordinateBits_probVal (model : FiniteLatentSCM S)
    (bit : (source : Fin model.latent.count) → model.latent.Value source → Bool)
    (event : Event (Fin model.latent.count → Bool)) :
    QProb.Equiv (model.prior.probVal (fun draw => event (fun source => bit source (draw source))))
      ((FiniteProduct.record model.latent.count (fun _ => Bool) (fun source => (model.factor source).map (bit source))).probVal event) := by
  let encode (draw : model.latent.Assignment) (source : Fin model.latent.count) := bit source (draw source)
  refine QProb.equiv_trans (QProb.equiv_symm (model.prior.map_probVal encode event)) ?_
  have complete : ∀ value : Bool, value ∈ [false, true] := by decide +kernel
  apply FiniteProduct.probVal_extensional_of_rectangles _ _ (fun _ => [false, true])
    (fun _ value => complete value) (fun _ => inferInstance)
  intro tests
  have rectangles : (fun draw => FiniteProduct.rectangularEvent model.latent.count (fun _ => Bool) tests (encode draw)) =
      LatentExtension.rectangularEvent model.latent (fun source value => tests source (bit source value)) := by
    funext draw
    apply Bool.eq_iff_iff.mpr
    unfold LatentExtension.rectangularEvent
    rw [FiniteProduct.rectangularEvent_eq_true_iff, FiniteProduct.rectangularEvent_eq_true_iff]
  refine QProb.equiv_trans ((model.prior.map_probVal encode _)) ?_
  rw [rectangles]
  refine QProb.equiv_trans (model.product_law _) ?_
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr _ (fun source =>
    QProb.equiv_symm ((model.factor source).map_probVal (bit source) (tests source)))) ?_
  exact QProb.equiv_symm (FiniteProduct.record_rectangular_probVal _ _ _ tests)

/-- The complete observed bit law is the image of independent clique bits
under the parity readout, for every original finite hidden DAG of the
triangle-free projection. The bit factors on empty and singleton cliques
are concentrated at false. For genuinely Boolean recorded variables the
identity readout gives the entire observational law. -/
theorem exists_cliqueParityLaw (original : ProjectedHiddenDAGModel graph)
    (triangleFree : graph.TriangleFree) (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (vertex : Fin S.count) → S.Value vertex → Bool) (parity : Bool)
    (zero : (original.model.observationalValue (parityMismatch readout parity)).num = 0) :
    ∃ offset : Fin S.count → Bool, ∃ factors : Fin graph.cliqueRootCount → FiniteProbRecord Bool,
      (∀ source, (∀ first second, graph.cliqueRootMask source first = true →
        graph.cliqueRootMask source second = true → first = second) → ((factors source).probVal id).num = 0) ∧
      ∀ event : Event (Fin S.count → Bool),
        QProb.Equiv
          (original.model.observationalValue (fun sample => event (fun vertex => readout vertex (sample vertex))))
          ((FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors).probVal
            (fun bits => event (cliqueParityReadout graph offset bits))) := by
  obtain ⟨responses⟩ := original.parityGrouped_existsResponses triangleFree noDirected readout parity zero
  let model := original.parityGrouped
  let factors (source : Fin graph.cliqueRootCount) :=
    (model.factor source).map (cliqueResponseBit responses source)
  refine ⟨responses.offset, factors, ?_, ?_⟩
  · intro source atMostOne
    have zeroEvent :
        (fun value => id (cliqueResponseBit responses source value)) = fun _ => false := by
      funext value
      exact cliqueResponseBit_no_pair responses source atMostOne value
    have mapped := (model.factor source).map_probVal (cliqueResponseBit responses source) id
    rw [zeroEvent] at mapped
    apply (QProb.equiv_num_zero_iff mapped).mpr
    exact FiniteProbRecord.eventMass_false _
  · intro event
    let observedEvent : Event S.Assignment := fun sample => event (fun vertex => readout vertex (sample vertex))
    let derivedEvent : Event model.latent.Assignment :=
      fun draw => event (cliqueParityReadout graph responses.offset (fun source => cliqueResponseBit responses source (draw source)))
    have full : QProb.Equiv (model.prior.probVal model.prior.support) QProb.one := by
      apply (FiniteProbRecord.probVal_one_iff_complement_not_positive ..).mpr
      intro positive
      obtain ⟨draw, supported, rejected⟩ := (model.prior.eventPositive_iff_exists_supported _).mp positive
      rw [supported] at rejected
      cases rejected
    have sampleAgree (draw : model.latent.Assignment) (supported : model.prior.support draw = true) :
        (fun vertex => readout vertex (model.eval draw vertex)) =
          cliqueParityReadout graph responses.offset (fun source => cliqueResponseBit responses source (draw source)) := by
      funext vertex
      rw [responses.agrees draw supported vertex]
      have responsesAgree :
          (fun source => responses.delta source (draw source) vertex) =
            fun source => graph.cliqueRootMask source vertex && cliqueResponseBit responses source (draw source) := by
        funext source
        exact delta_eq_incident_bit responses triangleFree source (draw source) vertex
      rw [responsesAgree]
      rfl
    refine QProb.equiv_trans (QProb.equiv_symm (original.parityGrouped_observationalValue observedEvent)) ?_
    refine QProb.equiv_trans (model.observationalValue_eq observedEvent) ?_
    refine QProb.equiv_trans (model.prior.probVal_congr_on_probability_one model.prior.support _ derivedEvent full
      (fun draw pres => congrArg event (sampleAgree draw pres))) ?_
    exact coordinateBits_probVal model (cliqueResponseBit responses) (fun bits =>
      event (cliqueParityReadout graph responses.offset bits))

end ProjectedHiddenDAGModel
end Thesis.Causality
