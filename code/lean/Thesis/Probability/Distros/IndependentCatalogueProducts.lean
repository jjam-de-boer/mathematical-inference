import Thesis.Probability.FiniteUniformProduct
import Thesis.Probability.Distros.MomentCatalogueMixtures
import Thesis.Probability.Distros.IndependentMomentBounds
import Thesis.Probability.Distros.RationalCovarianceAlgebra

/-!
# Products of independent catalogue mixtures

A factor may first sample a catalogue index, then sample a value from the
chosen law. Two orders of sampling give the same joint event law. We can
mix each factor before taking their product, or sample the whole tuple of
indices independently and use the product of the selected records.

The common law gives an event sum over actual catalogue products. The
coefficient of each term is the product of the local singleton weights.
This identity is unconditional, so it covers zero local weights and zero
evidence before any conditional probability is formed.
-/

namespace Thesis.Probability.FiniteProduct

open Distros

/-- Average a product of local signed rational responses under the actual
independent record. The dependent product can be empty, in which case
the response and its mean both represent one. -/
theorem record_mean_localProducts (n : Nat) (Value : Fin n → Type u)
    (laws : (i : Fin n) → FiniteProbRecord (Value i))
    (response : (i : Fin n) → Value i → SignedRatio) :
    SignedRatio.Equiv
      ((record n Value laws).rationalMean
        (fun state => RationalMonomial.product n (fun i => response i (state i))))
      (RationalMonomial.product n (fun i => (laws i).rationalMean (response i))) := by
  induction n with
  | zero =>
    exact (⟨record 0 Value laws⟩ : Distro _).rationalExpectation_constant SignedRatio.one
  | succ n ih =>
    let last := laws (Fin.last n)
    let earlier := record n (fun i => Value i.castSucc) (fun i => laws i.castSucc)
    let lastResponse := response (Fin.last n)
    let earlierResponse := fun (state : Assignment n (fun i => Value i.castSucc)) =>
      RationalMonomial.product n (fun i => response i.castSucc (state i))
    have same : record (n + 1) Value laws =
        (last.product earlier).map (fun pair => extend pair.1 pair.2) := rfl
    rw [same, FiniteProbRecord.rationalMean_map]
    refine SignedRatio.equiv_trans
      ((⟨last.product earlier⟩ : Distro _).rationalExpectation_congr _
        (fun pair => SignedRatio.mul (lastResponse pair.1) (earlierResponse pair.2)) ?_) ?_
    · intro pair
      change SignedRatio.Equiv
        (SignedRatio.mul (response (Fin.last n) (extend pair.1 pair.2 (Fin.last n)))
          (RationalMonomial.product n (fun i => response i.castSucc (extend pair.1 pair.2 i.castSucc))))
        _
      simp only [extend_last, extend_castSucc]
      exact SignedRatio.equiv_refl _
    · refine SignedRatio.equiv_trans ((⟨last⟩ : Distro _).rationalExpectation_product
        ⟨earlier⟩ lastResponse earlierResponse) ?_
      exact SignedRatio.mul_congr (SignedRatio.equiv_refl _)
        (ih (fun i => Value i.castSucc) (fun i => laws i.castSucc) (fun i => response i.castSucc))

end Thesis.Probability.FiniteProduct

namespace Thesis.Probability.Distros

open FiniteProduct FiniteProbRecord

/-- Simultaneous distribution of independent selectors through the product.
The conclusion is equality on every event, including arbitrary joint
evidence. The proof compares singleton probabilities and factors a finite
expectation over the selector coordinates. -/
theorem RecordMixture.selector_product_sameLaw (n : Nat)
    (Choice : Fin n → Type u) (Value : Fin n → Type v)
    (selector : (i : Fin n) → FiniteProbRecord (Choice i))
    (install : (i : Fin n) → Choice i → FiniteProbRecord (Value i))
    (decEq : (i : Fin n) → DecidableEq (Value i)) :
    (⟨record n Value (fun i => (ofSelector (selector i) (install i)).law)⟩ : Distro _).SameLaw
      ⟨(ofSelector (record n Choice selector) (fun choice => record n Value (fun i => install i (choice i)))).law⟩ := by
  letI : DecidableEq (Assignment n Value) := assignmentDecidableEq n Value decEq
  apply Distro.sameLaw_of_pmf
  intro state
  let event := singletonEvent state
  let localEvent := fun i value => @decide (value = state i) (decEq i _ _)
  let response := fun i choice => ((install i choice).probVal (localEvent i)).toSignedRatio
  let mixed := fun i => (ofSelector (selector i) (install i)).law
  let joint := fun (choice : Assignment n Choice) => record n Value (fun i => install i (choice i))
  have factored (laws : (i : Fin n) → FiniteProbRecord (Value i)) :
      SignedRatio.Equiv ((record n Value laws).probVal event).toSignedRatio
        (RationalMonomial.product n (fun i => ((laws i).probVal (localEvent i)).toSignedRatio)) := by
    have mass := record_rectangular_probVal n Value laws localEvent
    rw [rectangularEvent_assignment_singleton decEq state] at mass
    simpa only [QProb.toSignedRatio_qProduct] using QProb.toSignedRatio_congr mass
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (factored mixed) ?_
  refine SignedRatio.equiv_trans (RationalMonomial.product_congr n _ _ (fun i =>
    ofSelector_event (selector i) (install i) (localEvent i))) ?_
  refine SignedRatio.equiv_trans (SignedRatio.equiv_symm (record_mean_localProducts n Choice selector response)) ?_
  refine SignedRatio.equiv_trans ((⟨record n Choice selector⟩ : Distro _).rationalExpectation_congr _ _
    (fun choice => SignedRatio.equiv_symm (factored (fun i => install i (choice i))))) ?_
  exact SignedRatio.equiv_symm (ofSelector_event (record n Choice selector) joint event)

/-- Expand the same law on an explicit complete selector grid. Each tuple
is counted once, independently of repeated atoms in the actual selectors.
The selected component record supplies the entire joint event probability. -/
theorem RecordMixture.selector_product_event (n : Nat)
    (Choice : Fin n → Type u) (Value : Fin n → Type v)
    (selector : (i : Fin n) → FiniteProbRecord (Choice i))
    (install : (i : Fin n) → Choice i → FiniteProbRecord (Value i))
    (decEq : (i : Fin n) → DecidableEq (Value i))
    (choiceEq : (i : Fin n) → DecidableEq (Choice i))
    (tuples : List (Assignment n Choice)) (complete : ∀ s, s ∈ tuples) (distinct : tuples.Nodup)
    (event : Event (Assignment n Value)) :
    QProb.Equiv ((record n Value (fun i => (ofSelector (selector i) (install i)).law)).probVal event)
      (QProb.listSum (tuples.map fun s =>
        QProb.mul (qProduct n (fun i =>
          (selector i).probVal (@singletonEvent _ (choiceEq i) (s i))))
          ((record n Value (fun i => install i (s i))).probVal event))) := by
  letI : DecidableEq (Assignment n Choice) := assignmentDecidableEq n Choice choiceEq
  let selectorProduct : Distro _ := ⟨record n Choice selector⟩
  let product := fun (s : Assignment n Choice) => record n Value (fun i => install i (s i))
  apply (QProb.toSignedRatio_equiv_iff _ _).mp
  refine SignedRatio.equiv_trans (QProb.toSignedRatio_congr
    (selector_product_sameLaw n Choice Value selector install decEq event)) ?_
  refine SignedRatio.equiv_trans (ofSelector_event selectorProduct.record product event) ?_
  refine SignedRatio.equiv_trans (selectorProduct.rationalExpectation_grid_pmf tuples distinct
    (fun atom _ _ => complete atom.1) (fun s => ((product s).probVal event).toSignedRatio)) ?_
  rw [QProb.toSignedRatio_listSum, List.map_map]
  apply SignedRatio.listSum_map_congr
  intro s
  rw [Function.comp_apply, QProb.toSignedRatio_mul]
  have mass := record_rectangular_probVal n Choice selector
    (fun i value => @decide (value = s i) (choiceEq i _ _))
  rw [rectangularEvent_assignment_singleton choiceEq s] at mass
  exact SignedRatio.mul_congr (QProb.toSignedRatio_congr mass) (SignedRatio.equiv_refl _)

namespace IndependentMomentProblem

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

/-- A tuple uses one exact local catalogue index per district. The type
depends on the data and may be empty when some local problem is infeasible. -/
abbrev CatalogueIndex (i : Fin n) := Fin (problem.localProblem i).supportPoints.length

abbrev CatalogueTuple := Assignment n problem.CatalogueIndex

abbrev CatalogueSelectors := (i : Fin n) → FiniteProbRecord (problem.CatalogueIndex i)

def catalogueRecord (i : Fin n) (j : problem.CatalogueIndex i) : FiniteProbRecord (Value i) :=
  let localProblem := problem.localProblem i
  (localProblem.lawOfSupportPoint (localProblem.supportPoints.get j)).distro.record

def catalogueTuples : List problem.CatalogueTuple :=
  enumeration n problem.CatalogueIndex (fun _ => List.finRange _)

theorem mem_catalogueTuples (tuple : problem.CatalogueTuple) : tuple ∈ problem.catalogueTuples :=
  enumeration_complete n problem.CatalogueIndex (fun _ => List.finRange _)
    (fun _ j => List.mem_finRange j) tuple

theorem catalogueTuples_nodup : problem.catalogueTuples.Nodup :=
  enumeration_nodup n problem.CatalogueIndex (fun _ => List.finRange _) (fun _ => inferInstance)
    (fun _ => finRange_nodup _)

/-- First sample each district's local catalogue index and then sample
its local record. Districts retain independent randomness. -/
def mixCatalogue (selectors : problem.CatalogueSelectors) : Factors Value :=
  fun i => (RecordMixture.ofSelector (selectors i) (problem.catalogueRecord i)).law

theorem mixCatalogue_fits (selectors : problem.CatalogueSelectors) : problem.Fits (problem.mixCatalogue selectors) := by
  intro i
  letI : DecidableEq (Value i) := problem.decEq i
  apply RecordMixture.admissible_of_leaves (problem.localProblem i)
  intro leaf listed
  obtain ⟨index, _, equal⟩ := RecordMixture.ofSelector_leaf (selectors i) (problem.catalogueRecord i) leaf listed
  rw [← equal]
  let entry := (problem.localProblem i).supportPoints.get index.1
  let fitted := (problem.localProblem i).lawOfSupportPoint entry
  exact ⟨fitted.support, fitted.moments⟩

/-- Realize a fitted product law by its local indexed catalogue
decompositions. The selected records retain independent randomness. -/
def selectCatalogue (laws : Factors Value) (fit : problem.Fits laws) : problem.CatalogueSelectors :=
  fun i => (@PartialMomentProblem.catalogueSelector (Value i) (problem.decEq i)
    (problem.localProblem i) (problem.exactMoments i) ⟨laws i⟩ (fit i)).val

private theorem selectCatalogue_local_event (laws : Factors Value) (fit : problem.Fits laws)
    (i : Fin n) (event : Event (Value i)) :
    QProb.Equiv ((problem.mixCatalogue (problem.selectCatalogue laws fit) i).probVal event)
      ((laws i).probVal event) :=
  (@PartialMomentProblem.catalogueSelector (Value i) (problem.decEq i)
    (problem.localProblem i) (problem.exactMoments i) ⟨laws i⟩ (fit i)).property event

/-- Agreement on local laws implies agreement on every joint event,
including evidence spanning several districts. -/
theorem selectCatalogue_sameLaw (laws : Factors Value) (fit : problem.Fits laws)
    (event : Event (Assignment n Value)) :
    QProb.Equiv ((record n Value (problem.mixCatalogue (problem.selectCatalogue laws fit))).probVal event)
      ((record n Value laws).probVal event) := by
  let mixed := problem.mixCatalogue (problem.selectCatalogue laws fit)
  apply probVal_extensional_of_rectangles (record n Value mixed)
    (record n Value laws) problem.alphabet problem.complete problem.decEq ?_ event
  intro events
  exact QProb.equiv_trans (record_rectangular_probVal n Value mixed events)
    (QProb.equiv_trans (qProduct_congr n (fun i => problem.selectCatalogue_local_event laws fit i (events i)))
      (QProb.equiv_symm (record_rectangular_probVal n Value laws events)))

/-- The probability of choosing a tuple before observing any evidence. -/
def catalogueProductWeight (selectors : problem.CatalogueSelectors) (s : problem.CatalogueTuple) : QProb :=
  qProduct n (fun i => (selectors i).probVal (singletonEvent (s i)))

/-- An event coefficient depends only on the tuple, the fixed local
catalogue records, and the event. In particular it can be computed
before choosing any mixture weights. -/
def catalogueEventMass (event : Event (Assignment n Value)) (s : problem.CatalogueTuple) : QProb :=
  (record n Value (fun i => problem.catalogueRecord i (s i))).probVal event

def catalogueWeightedMass (selectors : problem.CatalogueSelectors) (event : Event (Assignment n Value)) : QProb :=
  QProb.listSum (problem.catalogueTuples.map fun s =>
    QProb.mul (problem.catalogueProductWeight selectors s) (problem.catalogueEventMass event s))

theorem mixCatalogue_event (selectors : problem.CatalogueSelectors) (event : Event (Assignment n Value)) :
    QProb.Equiv ((record n Value (problem.mixCatalogue selectors)).probVal event)
      (problem.catalogueWeightedMass selectors event) :=
  RecordMixture.selector_product_event n problem.CatalogueIndex Value selectors problem.catalogueRecord problem.decEq
    (fun _ => inferInstance) problem.catalogueTuples problem.mem_catalogueTuples problem.catalogueTuples_nodup event

/-- The evidence coefficient of a tuple reweights its unconditioned
frequency. The same denominator applies to every conditional readout
cell, including those with zero joint evidence mass. -/
theorem catalogue_conditional_event (selectors : problem.CatalogueSelectors) (laws : Factors Value)
    (same : ∀ event : Event (Assignment n Value),
      QProb.Equiv ((record n Value (problem.mixCatalogue selectors)).probVal event)
        ((record n Value laws).probVal event))
    (evidence : Event (Assignment n Value)) (positive : (record n Value laws).EventPositive evidence)
    (readout : Assignment n Value → B) (query : Event B) :
    let evidenceMass := problem.catalogueWeightedMass selectors evidence
    let supported : 0 < evidenceMass.num := QProb.equiv_num_pos_iff
      (QProb.equiv_trans (QProb.equiv_symm (same evidence)) (problem.mixCatalogue_event selectors evidence))
      |>.mp positive
    QProb.Equiv ((conditionalReadout (record n Value laws) evidence positive readout).record.probVal query)
      (QProb.div (problem.catalogueWeightedMass selectors (fun x => evidence x && query (readout x)))
        evidenceMass supported) := by
  let law := record n Value laws
  let event := fun x => query (readout x)
  refine QProb.equiv_trans ((law.conditionOn evidence positive).map_probVal readout query) ?_
  refine QProb.equiv_trans (law.conditionOn_probVal evidence event positive) ?_
  exact QProb.div_congr
    (QProb.equiv_trans (QProb.equiv_symm (same _)) (problem.mixCatalogue_event selectors _))
    (QProb.equiv_trans (QProb.equiv_symm (same evidence)) (problem.mixCatalogue_event selectors evidence)) _ _

end IndependentMomentProblem

end Thesis.Probability.Distros
