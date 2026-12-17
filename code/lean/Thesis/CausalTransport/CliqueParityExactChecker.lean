import Thesis.CausalTransport.CliqueParityCutLaw
import Thesis.CausalTransport.ParityMomentInversion

namespace Thesis.Causality.ObservedGraph

open Probability
open CliqueParityMoments
open ParityCutRecovery

/-!
# Exact fitting for fixed-parity binary laws

Recover edge magnitudes from the encoded observational law. After that
recovery only vertex offset bits remain to be tested. The positive branch
checks all moments and constructs a native model. A failed search rules
out the entire projected finite hidden-DAG class by the two-way parity
representation and recovery completeness.
-/

variable {S : ObservedSignature.{0}} (graph : ObservedGraph S)

def ParityFits (observed : FiniteProbRecord S.Assignment) (model : ProjectedHiddenDAGModel graph) : Prop :=
  ∀ event, QProb.Equiv (model.model.observationalValue event) (observed.probVal event)

inductive ParityFitResult (observed : FiniteProbRecord S.Assignment) where
  | feasible (model : ProjectedHiddenDAGModel graph) (fit : graph.ParityFits observed model)
  | infeasible (refutes : ∀ model : ProjectedHiddenDAGModel graph, graph.ParityFits observed model → False)

def ParityFitResult.isFeasible {observed : FiniteProbRecord S.Assignment} :
    graph.ParityFitResult observed → Bool
  | .feasible .. => true
  | .infeasible .. => false

private theorem signed_magnitude_eq (sign : Bool) (value : QProb) :
    (signed sign value).magnitude.Equiv value := by
  cases sign <;> simp only [signed, SignedRatio.magnitude, if_true, Bool.false_eq_true, if_false,
    Int.natAbs_neg, Int.natAbs_natCast] <;> exact QProb.equiv_refl _

private def agrees (data : Word S.count → SignedRatio)
    (rates : Fin graph.cliqueRootCount → QProb) (offset : Word S.count) : Bool :=
  (masks S.count).all (fun mask => decide ((predicted (cliqueEdges graph) rates offset mask).Equiv (data mask)))

private theorem agrees_iff (data : Word S.count → SignedRatio)
    (rates : Fin graph.cliqueRootCount → QProb) (offset : Word S.count) :
    graph.agrees data rates offset = true ↔ ∀ mask, (predicted (cliqueEdges graph) rates offset mask).Equiv (data mask) := by
  unfold agrees
  rw [List.all_eq_true]
  constructor
  · intro test mask
    exact of_decide_eq_true (test mask (mem_masks mask))
  · intro test mask _
    exact decide_eq_true (test mask)

private theorem checked_of_fit (triangleFree : graph.TriangleFree)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (v : Fin S.count) → S.Value v → Bool)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0)
    (model : ProjectedHiddenDAGModel graph) (fit : graph.ParityFits observed model) :
    let data := moment (observed.map (fun sample vertex => readout vertex (sample vertex)))
    let magnitude := fun mask => (data mask).magnitude
    let edges := cliqueEdges graph
    let rates := recoveredMean edges magnitude
    (∀ i, (recoveredMean? edges magnitude i).isSome = true ∧ (rates i).num ≤ (rates i).den) ∧
      ∃ offset, graph.agrees data rates offset = true := by
  let encode : S.Assignment → Word S.count := fun sample vertex => readout vertex (sample vertex)
  let encoded := observed.map encode
  let data := moment encoded
  let magnitude := fun mask => (data mask).magnitude
  let edges := cliqueEdges graph
  let recovered := recoveredMean edges magnitude
  obtain ⟨offset, factors, small, encodedLaw⟩ :=
    model.exists_cliqueParityLaw triangleFree noDirected readout parity
      ((QProb.equiv_num_zero_iff (fit _)).mpr zero)
  have momentsAgree (mask : Word S.count) :
      (moment (parityLaw graph offset factors) mask).Equiv (data mask) := by
    apply moment_congr
    intro event
    exact QProb.equiv_trans ((FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors).map_probVal
      (ProjectedHiddenDAGModel.cliqueParityReadout graph offset) event)
      (QProb.equiv_trans (QProb.equiv_symm (encodedLaw event))
        (QProb.equiv_trans (fit (fun sample => event (encode sample))) (QProb.equiv_symm (observed.map_probVal encode event))))
  let originalRates := fun i => (mean (factors i)).magnitude
  obtain ⟨shifted, shifts⟩ := magnitude_moment_form triangleFree factors
    (fun i absent => small i (small_of_none i absent)) offset
  have predictedAgrees (mask : Word S.count) :
      (predicted edges originalRates shifted mask).Equiv (data mask) :=
    SignedRatio.equiv_trans (SignedRatio.equiv_symm (shifts mask)) (momentsAgree mask)
  have fitMagnitude (mask : Word S.count) :
      (cutMass edges originalRates mask).Equiv (magnitude mask) :=
    QProb.equiv_trans (QProb.equiv_symm (signed_magnitude_eq _ _))
      (SignedRatio.magnitude_congr (predictedAgrees mask))
  obtain ⟨ready, recovery⟩ := recover_complete edges magnitude originalRates (fun i => mean_unit (factors i)) fitMagnitude
  refine ⟨fun i => ⟨(ready i).1, ?_⟩, shifted, (graph.agrees_iff _ _ _).mpr (fun mask => ?_)⟩
  · have bound := (ready i).2
    simpa only [QProb.LE, QProb.one, Nat.mul_one, Nat.one_mul] using bound
  · have compare : (predicted edges recovered shifted mask).Equiv (predicted edges originalRates shifted mask) :=
      signed_congr _ (QProb.equiv_trans (recovery mask) (QProb.equiv_symm (fitMagnitude mask)))
    exact SignedRatio.equiv_trans compare (predictedAgrees mask)

/-- Exact classifier for the supplied graph and fixed-parity binary law.
Finite sign testing uses only the vertex offsets. Source alphabets and
rational denominators in the quantified model class have no cutoff. -/
def solveParityFit (triangleFree : graph.TriangleFree)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (v : Fin S.count) → S.Value v → Bool)
    (decode : (v : Fin S.count) → Bool → S.Value v)
    (roundTrip : ∀ vertex value, decode vertex (readout vertex value) = value)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0) : graph.ParityFitResult observed := by
  let encode : S.Assignment → Word S.count := fun sample vertex => readout vertex (sample vertex)
  let decoded : Word S.count → S.Assignment := fun sample vertex => decode vertex (sample vertex)
  let encoded := observed.map encode
  let data := moment encoded
  let magnitude := fun mask => (data mask).magnitude
  let edges := cliqueEdges graph
  let rates := recoveredMean edges magnitude
  let check (i : Fin graph.cliqueRootCount) :=
    (recoveredMean? edges magnitude i).isSome && decide ((rates i).num ≤ (rates i).den)
  have necessary (model : ProjectedHiddenDAGModel graph) (fit : graph.ParityFits observed model) :
      ((List.finRange graph.cliqueRootCount).all check = true) ∧ ∃ offset, graph.agrees data rates offset = true := by
    obtain ⟨bounds, signs⟩ := graph.checked_of_fit triangleFree noDirected readout observed parity zero model fit
    refine ⟨List.all_eq_true.mpr (fun i _ => Bool.and_eq_true_iff.mpr ⟨(bounds i).1, decide_eq_true (bounds i).2⟩), signs⟩
  if ready : (List.finRange graph.cliqueRootCount).all check = true then
    cases found : (masks S.count).find? (graph.agrees data rates) with
    | none =>
      exact .infeasible (fun model fit => by
        obtain ⟨offset, passes⟩ := (necessary model fit).2
        exact (List.find?_eq_none.mp found offset (mem_masks offset)) passes)
    | some offset =>
      have passes := (graph.agrees_iff data rates offset).mp (List.find?_some found)
      have bounds (i : Fin graph.cliqueRootCount) : (rates i).num ≤ (rates i).den :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ready i (List.mem_finRange i))).2
      have small (i : Fin graph.cliqueRootCount) (absent : edges i = none) : rates i = QProb.one :=
        recoveredMean_no_edge edges magnitude i absent
      let factors := fun i => bitLaw (rates i) (bounds i)
      let model := graph.cliqueParityNative decode offset factors
      refine .feasible model (fun event => ?_)
      have equalLaw := probVal_eq_of_moments (parityLaw graph offset factors) encoded
        (fun mask => SignedRatio.equiv_trans (moment_bitLaw triangleFree rates bounds small offset mask) (passes mask))
        (fun bits => event (decoded bits))
      have mapped := (FiniteProduct.record graph.cliqueRootCount (fun _ => Bool) factors).map_probVal
        (ProjectedHiddenDAGModel.cliqueParityReadout graph offset) (fun bits => event (decoded bits))
      refine QProb.equiv_trans (graph.cliqueParityNative_event decode offset factors event)
        (QProb.equiv_trans (QProb.equiv_symm mapped) (QProb.equiv_trans equalLaw ?_))
      refine QProb.equiv_trans (observed.map_probVal encode _) ?_
      apply observed.probVal_congr
      intro sample
      apply congrArg event
      funext vertex
      exact roundTrip vertex (sample vertex)
  else
    exact .infeasible (fun model fit => ready (necessary model fit).1)

theorem solveParityFit_feasible_iff (triangleFree : graph.TriangleFree)
    (noDirected : ∀ parent child, S.directed parent child = false)
    (readout : (v : Fin S.count) → S.Value v → Bool)
    (decode : (v : Fin S.count) → Bool → S.Value v)
    (roundTrip : ∀ vertex value, decode vertex (readout vertex value) = value)
    (observed : FiniteProbRecord S.Assignment) (parity : Bool)
    (zero : (observed.probVal (parityMismatch readout parity)).num = 0) :
    (graph.solveParityFit triangleFree noDirected readout decode roundTrip observed parity zero).isFeasible = true ↔
      ∃ model : ProjectedHiddenDAGModel graph, graph.ParityFits observed model := by
  cases graph.solveParityFit triangleFree noDirected readout decode roundTrip observed parity zero with
  | feasible model fits => exact ⟨fun _ => ⟨model, fits⟩, fun _ => rfl⟩
  | infeasible refutes =>
    constructor
    · intro impossible
      cases impossible
    · intro ⟨model, fit⟩
      exact False.elim (refutes model fit)

end Thesis.Causality.ObservedGraph
