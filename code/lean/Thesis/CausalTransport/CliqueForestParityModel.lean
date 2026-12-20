import Thesis.Causality.CliqueForestParity
import Thesis.Causality.ParitySourceSupport
import Thesis.CausalTransport.CliqueRootNative
import Thesis.CausalTransport.CliqueParityMoments

namespace Thesis.Causality.CliqueForest

open Probability
open ParitySourceFactorization (xorOn xorOn_congr)

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S} (forest : CliqueForest graph)

/-!
# Native models and recovered clique responses

Group every original independent root into a containing clique. The
grouped mechanism reads only its old inputs. Fixed observed parity then
gives independent even responses for the groups. Recovery identifies
those responses on the positive support, so their entire joint law is
a product, including any zero cells.
-/

theorem projectedBidirected (left right : Fin S.count) :
    (!(Nat.beq left.val right.val) && finAny forest.count
      (fun clique => forest.incident clique left && forest.incident clique right)) =
      graph.bidirected left right := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff, finAny_eq_true_iff]
  constructor
  · rintro ⟨different, clique, both⟩
    exact forest.valid clique left right (Bool.and_eq_true_iff.mp both).1
      (Bool.and_eq_true_iff.mp both).2 (by
        intro same
        subst right
        rw [natBeq_refl] at different
        cases different)
  · intro edge
    have different : left ≠ right := by
      intro same
      subst right
      rw [graph.bidirected_irreflexive] at edge
      cases edge
    let mask := NodeSet.union (NodeSet.singleton left) (NodeSet.singleton right)
    let root := graph.cliqueRootOf mask (graph.isClique_edge edge)
    have rootMask : graph.cliqueRootMask root = mask := graph.cliqueRootMask_of _ (graph.isClique_edge edge)
    have presentLeft : graph.cliqueRootMask root left = true := by
      rw [rootMask]
      simp only [mask, NodeSet.union, NodeSet.singleton, decide_true, Bool.true_or]
    have presentRight : graph.cliqueRootMask root right = true := by
      rw [rootMask]
      simp only [mask, NodeSet.union, NodeSet.singleton, decide_true, Bool.or_true]
    refine ⟨?_, forest.owner root, Bool.and_eq_true_iff.mpr
      ⟨forest.covers root left presentLeft, forest.covers root right presentRight⟩⟩
    cases checked : Nat.beq left.val right.val with
    | false => rfl
    | true => exact False.elim (different (Fin.ext (Nat.eq_of_beq_eq_true checked)))

private def layout (model : FiniteLatentSCM S)
    (projected : ∀ left right, model.latent.projectedBidirected left right = graph.bidirected left right) :
    LatentRootLayout model.latent where
  count := forest.count
  owner := fun root => forest.owner (model.cliqueGroupOwner graph projected root)
  incident := forest.incident
  covers := by
    intro root child present
    apply forest.covers
    rw [model.cliqueGroupOwner_mask graph projected root]
    exact present

private def responseSources : LatentExtension S where
  count := forest.count
  Value := fun _ => NodeSet S
  valueEnumeration := fun _ => CliqueParityMoments.masks S.count
  value_complete := fun _ value => CliqueParityMoments.mem_masks value
  valueDecidableEq := fun _ => FiniteProduct.assignmentDecidableEq S.count (fun _ => Bool) (fun _ => inferInstance)
  incident := forest.incident

private def responseModel (decode : (v : Fin S.count) → Bool → S.Value v) (offset : NodeSet S)
    (factors : Fin forest.count → FiniteProbRecord (NodeSet S)) : FiniteLatentSCM S where
  latent := forest.responseSources
  factor := factors
  prior := FiniteProduct.record forest.count (fun _ => NodeSet S) factors
  product_law := FiniteProduct.record_rectangular_probVal _ _ _
  mechanism := fun vertex _ inputs => decode vertex (Bool.xor (offset vertex)
    (xorOn (List.finRange forest.count)
      (fun clique => if present : forest.incident clique vertex = true then inputs clique present vertex else false)))

/-- The witness has exactly the supplied projection, including edges whose
response laws happen to be deterministic. -/
def native (decode : (v : Fin S.count) → Bool → S.Value v) (offset : NodeSet S)
    (factors : Fin forest.count → FiniteProbRecord (NodeSet S)) : ProjectedHiddenDAGModel graph :=
  .ofModel (LatentRootNative.model (forest.responseModel decode offset factors)) forest.projectedBidirected

theorem native_event (decode : (v : Fin S.count) → Bool → S.Value v) (offset : NodeSet S)
    (factors : Fin forest.count → FiniteProbRecord (NodeSet S)) (event : Event S.Assignment) :
    QProb.Equiv ((forest.native decode offset factors).model.observationalValue event)
      ((FiniteProduct.record forest.count (fun _ => NodeSet S) factors).probVal
        (fun vectors => event (fun vertex => decode vertex (forest.combine offset vectors vertex)))) := by
  let model := forest.responseModel decode offset factors
  refine QProb.equiv_trans (LatentRootNative.observationalValue model event) ?_
  refine QProb.equiv_trans (model.observationalValue_eq event) ?_
  apply model.prior.probVal_congr
  intro vectors
  apply congrArg event
  funext vertex
  change model.evalNodeUnder (FiniteLatentSCM.noIntervention S) vectors vertex = _
  rw [model.evalNodeUnder_unforced _ vectors vertex rfl]
  change decode vertex (Bool.xor (offset vertex)
    (xorOn (List.finRange forest.count)
      (fun clique => if forest.incident clique vertex = true then vectors clique vertex else false))) = _
  apply congrArg (fun bit => decode vertex (Bool.xor (offset vertex) bit))
  apply xorOn_congr
  intro clique _
  cases forest.incident clique vertex <;> rfl

/-- The probability data used by the witness are the observed marginal
laws of the recovered response vectors. -/
def recoveredFactors (encode : S.Assignment → NodeSet S) (offset : NodeSet S)
    (observed : FiniteProbRecord S.Assignment) (clique : Fin forest.count) :
    FiniteProbRecord (NodeSet S) :=
  observed.map (fun sample => forest.recover offset (encode sample) clique)

private theorem pushforward_product (model : FiniteLatentSCM S)
    (response : (clique : Fin model.latent.count) → model.latent.Value clique → NodeSet S)
    (event : Event (Fin model.latent.count → NodeSet S)) :
    QProb.Equiv (model.prior.probVal (fun draw => event (fun clique => response clique (draw clique))))
      ((FiniteProduct.record model.latent.count (fun _ => NodeSet S)
        (fun clique => (model.factor clique).map (response clique))).probVal event) := by
  let mapped (draw : model.latent.Assignment) (clique : Fin model.latent.count) := response clique (draw clique)
  refine QProb.equiv_trans (QProb.equiv_symm (model.prior.map_probVal mapped event)) ?_
  apply FiniteProduct.probVal_extensional_of_rectangles _ _ (fun _ => CliqueParityMoments.masks S.count)
    (fun _ value => CliqueParityMoments.mem_masks value)
    (fun _ => FiniteProduct.assignmentDecidableEq S.count (fun _ => Bool) (fun _ => inferInstance))
  intro tests
  refine QProb.equiv_trans (model.prior.map_probVal mapped _) ?_
  have isRectangle : (fun draw => FiniteProduct.rectangularEvent model.latent.count
        (fun _ => NodeSet S) tests (mapped draw)) =
      LatentExtension.rectangularEvent model.latent (fun clique value => tests clique (response clique value)) := by
    funext draw
    apply Bool.eq_iff_iff.mpr
    unfold LatentExtension.rectangularEvent
    rw [FiniteProduct.rectangularEvent_eq_true_iff, FiniteProduct.rectangularEvent_eq_true_iff]
  rw [isRectangle]
  refine QProb.equiv_trans (model.product_law _) ?_
  refine QProb.equiv_trans (FiniteProduct.qProduct_congr _ (fun clique =>
    QProb.equiv_symm ((model.factor clique).map_probVal (response clique) (tests clique)))) ?_
  exact QProb.equiv_symm (FiniteProduct.record_rectangular_probVal _ _ _ tests)

/-- Fixed parity and a supported observational baseline determine the
complete law of the independent grouped responses of any original fit.
The conclusion compares their recoveries with the product of the
observed marginals, through every test of the joint response vector. -/
theorem recovered_product_of_fit
    (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (v : Fin S.count) → S.Value v → Bool)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0)
    (baseline : S.Assignment) (positive : observed.EventPositive (FiniteProbRecord.singletonEvent baseline))
    (original : ProjectedHiddenDAGModel graph)
    (fit : ∀ event, QProb.Equiv (original.model.observationalValue event) (observed.probVal event)) :
    let encode (sample : S.Assignment) := fun vertex => readout vertex (sample vertex)
    let offset := encode baseline
    (∀ sample, observed.support sample = true →
      forest.combine offset (forest.recover offset (encode sample)) = encode sample ∧
        ∀ clique, forest.EvenResponse clique (forest.recover offset (encode sample) clique)) ∧
    ∀ event : Event (Fin forest.count → NodeSet S),
      QProb.Equiv (observed.probVal (fun sample => event (forest.recover offset (encode sample))))
        ((FiniteProduct.record forest.count (fun _ => NodeSet S)
          (forest.recoveredFactors encode offset observed)).probVal event) := by
  dsimp only
  let source := original.model.toLatentRootSCM
  let sourceProjection (left right : Fin S.count) :=
    (original.model.toLatentRootSCM_projectedGraph left right).trans (original.projected left right)
  let grouping := forest.layout source sourceProjection
  let model := source.blockGroupedModel grouping
  let encode (sample : S.Assignment) := fun vertex => readout vertex (sample vertex)
  let offset := encode baseline
  have groupedFit (event : Event S.Assignment) :
      QProb.Equiv (model.observationalValue event) (observed.probVal event) := by
    refine QProb.equiv_trans (source.blockGroupedModel_observationalValue grouping event) ?_
    change QProb.Equiv (original.model.toLatentRootSCM.observationalValue event) _
    rw [original.model.toLatentRootSCM_observationalValue]
    exact fit event
  have priorFit (event : Event S.Assignment) :
      QProb.Equiv (model.prior.probVal (fun draw => event (model.eval draw))) (observed.probVal event) :=
    QProb.equiv_trans (QProb.equiv_symm (model.observationalValue_eq event)) (groupedFit event)
  have drawFor (sample : S.Assignment) (present : observed.support sample = true) :
      ∃ draw, model.prior.support draw = true ∧ model.eval draw = sample := by
    have inPrior := (QProb.equiv_num_pos_iff (priorFit (FiniteProbRecord.singletonEvent sample))).mpr
      (show 0 < (observed.probVal (FiniteProbRecord.singletonEvent sample)).num from of_decide_eq_true present)
    obtain ⟨draw, presentDraw, equal⟩ :=
      (model.prior.eventPositive_iff_exists_supported
        (fun draw => FiniteProbRecord.singletonEvent sample (model.eval draw))).mp inPrior
    exact ⟨draw, presentDraw, of_decide_eq_true equal⟩
  have baselineSupported : observed.support baseline = true := decide_eq_true positive
  obtain ⟨reference, referenceSupported, referenceEq⟩ := drawFor baseline baselineSupported
  let response := model.parityResponses readout noDirected forest.singleOverlap parity
    ((QProb.equiv_num_zero_iff (groupedFit _)).mpr zero) reference referenceSupported
  have offsetEq : response.offset = offset := congrArg encode referenceEq
  have even (draw : model.latent.Assignment) (clique : Fin forest.count) :
      forest.EvenResponse clique (response.delta clique (draw clique)) :=
    ⟨response.unread clique (draw clique), response.even clique (draw clique)⟩
  have combines (draw : model.latent.Assignment) (supported : model.prior.support draw = true) :
      forest.combine offset (fun clique => response.delta clique (draw clique)) = encode (model.eval draw) := by
    funext vertex
    change forest.combine offset (fun clique => response.delta clique (draw clique)) vertex =
      readout vertex (model.eval draw vertex)
    rw [← offsetEq, response.agrees draw supported vertex]
    unfold combine
    apply congrArg (Bool.xor (response.offset vertex))
    apply xorOn_congr
    intro clique _
    cases present : forest.incident clique vertex with
    | false => rw [Bool.false_and, (even draw clique).1 vertex present]
    | true => rfl
  have recovers (draw : model.latent.Assignment) (supported : model.prior.support draw = true) :
      forest.recover offset (encode (model.eval draw)) = fun clique => response.delta clique (draw clique) := by
    rw [← combines draw supported]
    exact forest.recover_combine offset _ (even draw)
  have generated (sample : S.Assignment) (present : observed.support sample = true) :
      forest.combine offset (forest.recover offset (encode sample)) = encode sample ∧
        ∀ clique, forest.EvenResponse clique (forest.recover offset (encode sample) clique) := by
    obtain ⟨draw, supported, equal⟩ := drawFor sample present
    rw [← equal, recovers draw supported]
    exact ⟨combines draw supported, even draw⟩
  refine ⟨generated, ?_⟩
  have full : QProb.Equiv (model.prior.probVal model.prior.support) QProb.one := by
    apply (FiniteProbRecord.probVal_one_iff_complement_not_positive ..).mpr
    intro positive
    obtain ⟨draw, supported, rejected⟩ := (model.prior.eventPositive_iff_exists_supported _).mp positive
    rw [supported] at rejected
    cases rejected
  let factors (clique : Fin forest.count) := (model.factor clique).map (response.delta clique)
  have product (event : Event (Fin forest.count → NodeSet S)) :
      QProb.Equiv (observed.probVal (fun sample => event (forest.recover offset (encode sample))))
        ((FiniteProduct.record forest.count (fun _ => NodeSet S) factors).probVal event) := by
    refine QProb.equiv_trans (QProb.equiv_symm (priorFit _)) ?_
    refine QProb.equiv_trans
      (model.prior.probVal_congr_on_probability_one model.prior.support _ _ full
        (fun draw present => congrArg event (recovers draw present))) ?_
    exact pushforward_product model response.delta event
  have marginals (clique : Fin forest.count) (test : Event (NodeSet S)) :
      QProb.Equiv ((factors clique).probVal test) ((forest.recoveredFactors encode offset observed clique).probVal test) :=
    QProb.equiv_trans (QProb.equiv_symm (FiniteProduct.record_coordinate_probVal _ _ factors clique test))
      (QProb.equiv_trans (QProb.equiv_symm (product (fun vectors => test (vectors clique))))
        (QProb.equiv_symm (observed.map_probVal _ test)))
  intro event
  refine QProb.equiv_trans (product event) ?_
  apply FiniteProduct.probVal_extensional_of_rectangles _ _ (fun _ => CliqueParityMoments.masks S.count)
    (fun _ value => CliqueParityMoments.mem_masks value)
    (fun _ => FiniteProduct.assignmentDecidableEq S.count (fun _ => Bool) (fun _ => inferInstance))
  intro tests
  exact QProb.equiv_trans (FiniteProduct.record_rectangular_probVal _ _ _ tests)
    (QProb.equiv_trans (FiniteProduct.qProduct_congr _ (fun clique => marginals clique (tests clique)))
      (QProb.equiv_symm (FiniteProduct.record_rectangular_probVal _ _ _ tests)))

end Thesis.Causality.CliqueForest
