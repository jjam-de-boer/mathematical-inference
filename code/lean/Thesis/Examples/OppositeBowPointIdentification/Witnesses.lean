import Thesis.Examples.OppositeBowPointIdentification.EdgeModel
import Thesis.CausalTransport.HiddenDAGProbability

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Opposite arrows on a bidirected four-cycle

Vertices 0, 1, 2 and 3 are respectively A, B, C and D. The two
directed arrows run from A to B and from C to D. Independent edge
sources sit on AB, BC, CD and DA in that order. The Boolean interaction
selects the parity shared by the two pairs in the factual world.
-/

private abbrev latent : LatentExtension signature where
  count := 4
  Value := fun _ => Bool
  valueEnumeration := fun _ => [false, true]
  value_complete := by intro _ value; cases value <;> decide
  valueDecidableEq := fun _ => inferInstance
  incident := endpoints

private def word (a b c d : Bool) : signature.Assignment := fun i => [a,b,c,d].get i

private def bitLaw (numerator denominator : Nat) (positive : 0 < denominator)
    (bound : numerator ≤ denominator) : FiniteProbRecord Bool where
  atoms := [(false, denominator - numerator), (true, numerator)]
  den := denominator
  den_pos := positive
  total_mass := by
    change denominator - numerator + numerator = denominator
    omega

private def armB (gate : Bool → Bool → Bool) (action u v : Bool) : Bool :=
  Bool.xor action (gate (Bool.xor action u) v)

private def armD (gate : Bool → Bool → Bool) (action w r : Bool) : Bool :=
  Bool.xor action (gate r (Bool.xor action w))

private def mechanism (gate : Bool → Bool → Bool) (vertex : Fin 4)
    (parents : signature.ParentValues vertex) (inputs : latent.Inputs vertex) : Bool :=
  if atA : vertex = 0 then Bool.xor (inputs 0 (by subst vertex; decide)) (inputs 3 (by subst vertex; decide))
  else if atB : vertex = 1 then
    armB gate (parents 0 (by subst vertex; decide)) (inputs 0 (by subst vertex; decide))
      (inputs 1 (by subst vertex; decide))
  else if atC : vertex = 2 then Bool.xor (inputs 2 (by subst vertex; decide)) (inputs 1 (by subst vertex; decide))
  else
    have atD : vertex = 3 := by
      have alternatives : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
      rcases alternatives vertex with equal | equal | equal | equal
      · exact False.elim (atA equal)
      · exact False.elim (atB equal)
      · exact False.elim (atC equal)
      · exact equal
    armD gate (parents 2 (by subst vertex; decide)) (inputs 2 (by subst vertex; decide))
      (inputs 3 (by subst vertex; decide))

private def edgeModel (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool) :
    ExactModel signature where
  latent := latent
  factor := factors
  prior := FiniteProduct.record 4 (fun _ => Bool) factors
  product_law := FiniteProduct.record_rectangular_probVal 4 _ _
  mechanism := mechanism gate

private theorem compatible (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool) :
    Compatible (edgeModel gate factors) graph.cliqueRootProjection.observedGraph := by
  constructor
  · change latent.CanonicalSemiMarkovian
    unfold LatentExtension.CanonicalSemiMarkovian
    decide +kernel
  · change ∀ first second : Fin 4, latent.projectedBidirected first second = graph.bidirected first second
    decide +kernel

private def native (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool) :
    ProjectedHiddenDAGModel graph :=
  .onCliqueGraph ((edgeModel gate factors).toHiddenDAGSCM (compatible gate factors))

private def readout (gate : Bool → Bool → Bool) (draw : latent.Assignment) : signature.Assignment :=
  let a := Bool.xor (draw 0) (draw 3)
  let c := Bool.xor (draw 2) (draw 1)
  word a (armB gate a (draw 0) (draw 1)) c (armD gate c (draw 2) (draw 3))

private theorem eval_natural (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool)
    (draw : latent.Assignment) : (edgeModel gate factors).eval draw = readout gate draw := by
  let model := edgeModel gate factors
  let target := FiniteLatentSCM.noIntervention signature
  have a : model.evalNodeUnder target draw 0 = Bool.xor (draw 0) (draw 3) := by
    rw [model.evalNodeUnder_unforced target draw 0 rfl]
    rfl
  have c : model.evalNodeUnder target draw 2 = Bool.xor (draw 2) (draw 1) := by
    rw [model.evalNodeUnder_unforced target draw 2 rfl]
    rfl
  have b : model.evalNodeUnder target draw 1 =
      armB gate (Bool.xor (draw 0) (draw 3)) (draw 0) (draw 1) := by
    rw [model.evalNodeUnder_unforced target draw 1 rfl]
    change armB gate (model.evalNodeUnder target draw 0) (draw 0) (draw 1) = _
    rw [a]
  have d : model.evalNodeUnder target draw 3 =
      armD gate (Bool.xor (draw 2) (draw 1)) (draw 2) (draw 3) := by
    rw [model.evalNodeUnder_unforced target draw 3 rfl]
    change armD gate (model.evalNodeUnder target draw 2) (draw 2) (draw 3) = _
    rw [c]
  funext vertex
  have alternatives : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases alternatives vertex with rfl | rfl | rfl | rfl
  · exact a
  · exact b
  · exact c
  · exact d

private theorem forced_B (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool)
    (draw : latent.Assignment) :
    (edgeModel gate factors).evalUnder setAZero.value draw (1 : Fin 4) = gate (draw 0) (draw 1) := by
  let model := edgeModel gate factors
  change model.evalNodeUnder setAZero.value draw 1 = _
  rw [model.evalNodeUnder_unforced setAZero.value draw 1 (by decide +kernel)]
  change armB gate (model.evalNodeUnder setAZero.value draw 0) (draw 0) (draw 1) = _
  have forced : model.evalNodeUnder setAZero.value draw 0 = false :=
    model.evalUnder_effectiveness setAZero.value draw 0 false rfl
  rw [forced]
  simp [armB]

private def witnessFactors (u v w r : FiniteProbRecord Bool) : Fin 4 → FiniteProbRecord Bool :=
  fun i => [u,v,w,r].get i

private def squareAnd := witnessFactors (bitLaw 3 8 (by decide) (by decide))
  (bitLaw 5 7 (by decide) (by decide)) (bitLaw 1 2 (by decide) (by decide))
  (bitLaw 3 4 (by decide) (by decide))

private def squareXor := witnessFactors (bitLaw 3 4 (by decide) (by decide))
  (bitLaw 9 14 (by decide) (by decide)) (bitLaw 1 2 (by decide) (by decide))
  (bitLaw 3 8 (by decide) (by decide))

private def noSquareAnd := witnessFactors (bitLaw 3 8 (by decide) (by decide))
  (bitLaw 7 9 (by decide) (by decide)) (bitLaw 1 2 (by decide) (by decide))
  (bitLaw 3 4 (by decide) (by decide))

def andFit : ProjectedHiddenDAGModel graph := native Bool.and squareAnd

def xorFit : ProjectedHiddenDAGModel graph := native Bool.xor squareXor

def nonSquareFit : ProjectedHiddenDAGModel graph := native Bool.and noSquareAnd

private def observedRecord (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool) :
    FiniteProbRecord signature.Assignment :=
  (FiniteProduct.record 4 (fun _ => Bool) factors).map (readout gate)

def squareLaw := observedRecord Bool.and squareAnd

def nonSquareLaw := observedRecord Bool.and noSquareAnd

local instance : DecidableEq signature.Assignment := signature.assignmentDecidableEq

/-- The non-square instance has full support on the eight even cells,
exactly the same support as the instance with two fitted responses. -/
theorem witness_laws_support (row : signature.Assignment) :
    squareLaw.support row = !odd row ∧ nonSquareLaw.support row = !odd row := by
  have checked : signature.assignmentEnumeration.all (fun sample =>
      decide (squareLaw.support sample = !odd sample ∧ nonSquareLaw.support sample = !odd sample)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked row (signature.assignmentEnumeration_complete row))

private theorem native_observed (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool)
    (event : Event signature.Assignment) :
    QProb.Equiv ((native gate factors).model.observationalValue event) ((observedRecord gate factors).probVal event) := by
  let model := edgeModel gate factors
  refine QProb.equiv_trans (q := model.observationalValue event)
    (model.toHiddenDAGSCM_observationalValue (P := graph.cliqueRootProjection) (compatible gate factors) event) ?_
  refine QProb.equiv_trans (model.observationalValue_eq event) ?_
  have same := model.prior.probVal_congr _ _ (fun draw => congrArg event (eval_natural gate factors draw))
  exact QProb.equiv_trans same (QProb.equiv_symm (model.prior.map_probVal (readout gate) event))

/-- The non-square observational law is compatible with the same graph. -/
theorem nonSquare_fits (event : Event signature.Assignment) :
    QProb.Equiv (nonSquareFit.model.observationalValue event) (nonSquareLaw.probVal event) :=
  native_observed Bool.and noSquareAnd event

theorem square_and_fits (event : Event signature.Assignment) :
    QProb.Equiv (andFit.model.observationalValue event) (squareLaw.probVal event) :=
  native_observed Bool.and squareAnd event

/-- The two mechanisms reproduce the whole observed distribution,
including its null cells. -/
theorem square_fits_same_law (event : Event signature.Assignment) :
    QProb.Equiv (andFit.model.observationalValue event) (xorFit.model.observationalValue event) := by
  refine QProb.equiv_trans (native_observed Bool.and squareAnd event)
    (QProb.equiv_trans ?_ (QProb.equiv_symm (native_observed Bool.xor squareXor event)))
  exact FiniteProbRecord.probVal_extensional_of_singletons _ _ signature.assignmentEnumeration
    signature.assignmentEnumeration_nodup signature.assignmentEnumeration_complete
    (by
      have test : signature.assignmentEnumeration.all (fun row => decide (QProb.Equiv
          (squareLaw.probVal (FiniteProbRecord.singletonEvent row))
          ((observedRecord Bool.xor squareXor).probVal (FiniteProbRecord.singletonEvent row)))) = true := by
        decide +kernel
      exact fun row => of_decide_eq_true (List.all_eq_true.mp test row
        (signature.assignmentEnumeration_complete row))) event

private theorem native_risk (gate : Bool → Bool → Bool) (factors : Fin 4 → FiniteProbRecord Bool) :
    QProb.Equiv (childRisk (native gate factors))
      ((FiniteProduct.record 4 (fun _ => Bool) factors).probVal (fun draw => gate (draw 0) (draw 1))) := by
  let model := edgeModel gate factors
  refine QProb.equiv_trans (q := model.interventionalValue setAZero.value (fun sample => sample 1))
    (model.toHiddenDAGSCM_interventionalValue (P := graph.cliqueRootProjection) (compatible gate factors) _ _) ?_
  refine QProb.equiv_trans (model.interventionalValue_eq setAZero.value _) ?_
  exact model.prior.probVal_congr _ _ (fun draw => forced_B gate factors draw)

theorem and_risk : QProb.Equiv (childRisk andFit) ⟨15, 56, by decide⟩ :=
  QProb.equiv_trans (native_risk Bool.and squareAnd) (by decide +kernel)

theorem xor_risk : QProb.Equiv (childRisk xorFit) ⟨3, 7, by decide⟩ :=
  QProb.equiv_trans (native_risk Bool.xor squareXor) (by decide +kernel)

theorem nonSquare_witness_risk : QProb.Equiv (childRisk nonSquareFit) ⟨7, 24, by decide⟩ :=
  QProb.equiv_trans (native_risk Bool.and noSquareAnd) (by decide +kernel)

theorem square_disagreement : ¬ QProb.Equiv (childRisk andFit) (childRisk xorFit) := by
  intro same
  have targets := QProb.equiv_trans (QProb.equiv_symm and_risk) (QProb.equiv_trans same xor_risk)
  exact (by decide : ¬ QProb.Equiv ⟨15, 56, by decide⟩ ⟨3, 7, by decide⟩) targets

end Thesis.Causality.Examples.OppositeBowPointIdentification
