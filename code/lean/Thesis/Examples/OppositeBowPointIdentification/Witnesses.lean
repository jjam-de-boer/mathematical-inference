import Thesis.Examples.OppositeBowPointIdentification.Classification
import Thesis.Examples.OppositeBowPointIdentification.FamilyRates
import Thesis.CausalTransport.ParityMomentInversion
import Thesis.CausalTransport.HiddenDAGProbability
import Thesis.Probability.FiniteProductReplacement
import Thesis.Probability.RationalMixture
import Thesis.Probability.RationalValues

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability FiniteProbRecord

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

/-!
## Exact fitting witnesses throughout the parameter interval

The factual assignment is determined by the three bits A, J and C.
The seven nontrivial parity moments of this triple are its three
A/J moments and four moments involving C. The fair CD source
makes the last four vanish even when the readout also uses BC.
Parity inversion therefore compares the entire observational law.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:65 " +ₛ " => SignedRatio.add
local infixl:70 " *ₛ " => SignedRatio.mul

private def rateFactors (rates : ArmRates) : Fin 4 → FiniteProbRecord Bool :=
  witnessFactors
    (bitLaw rates.shift.num rates.shift.den rates.shift.den_pos rates.shiftBound)
    (bitLaw rates.outgoing.num rates.outgoing.den rates.outgoing.den_pos rates.outgoingBound)
    (bitLaw 1 2 (by decide) (by decide))
    (bitLaw rates.incoming.num rates.incoming.den rates.incoming.den_pos rates.incomingBound)

private def bits : ArmBits (fun _ => Bool) := ⟨id, id, id⟩

private theorem bitLaw_rate (rate : QProb) (bound : rate.num ≤ rate.den) :
    (bitLaw rate.num rate.den rate.den_pos bound).probVal id = rate := by
  cases rate
  rfl

private theorem shift_rate (rates : ArmRates) : bits.shiftProb (rateFactors rates) = rates.shift :=
  bitLaw_rate rates.shift rates.shiftBound

private theorem incoming_rate (rates : ArmRates) : bits.incomingProb (rateFactors rates) = rates.incoming :=
  bitLaw_rate rates.incoming rates.incomingBound

private theorem outgoing_rate (rates : ArmRates) : bits.outgoingProb (rateFactors rates) = rates.outgoing :=
  bitLaw_rate rates.outgoing rates.outgoingBound

private def tripleWord (a j c : Bool) : Fin 3 → Bool := fun i => [a,j,c].get i

private def triple (gate : Bool → Bool → Bool) (draw : latent.Assignment) : Fin 3 → Bool :=
  tripleWord (bits.parentBit draw) (bits.gateBit gate draw) (Bool.xor (draw 2) (draw 1))

private def restore (row : Fin 3 → Bool) : signature.Assignment :=
  word (row 0) (Bool.xor (row 0) (row 1)) (row 2) (Bool.xor (row 2) (row 1))

private theorem readout_rebuild (gate : Bool → Bool → Bool) (draw : latent.Assignment) :
    readout gate draw = restore (triple gate draw) := by
  have recover : ∀ a b : Bool, ((a ^^ b) ^^ a) = b := by decide
  unfold readout restore triple armB armD
  change word (draw 0 ^^ draw 3) ((draw 0 ^^ draw 3) ^^ gate ((draw 0 ^^ draw 3) ^^ draw 0) (draw 1))
    (draw 2 ^^ draw 1) ((draw 2 ^^ draw 1) ^^ gate (draw 3) ((draw 2 ^^ draw 1) ^^ draw 2)) =
    word (draw 0 ^^ draw 3) ((draw 0 ^^ draw 3) ^^ gate (draw 3) (draw 1))
      (draw 2 ^^ draw 1) ((draw 2 ^^ draw 1) ^^ gate (draw 3) (draw 1))
  rw [recover, recover]

private abbrev prior (rates : ArmRates) :=
  FiniteProduct.record 4 (fun _ => Bool) (rateFactors rates)

private def tripleLaw (gate : Bool → Bool → Bool) (rates : ArmRates) : FiniteProbRecord (Fin 3 → Bool) :=
  (prior rates).map (triple gate)

private theorem selectedTriple (mask : Fin 3 → Bool) (a j c : Bool) :
    CliqueParityMoments.selectedParity mask (tripleWord a j c) =
      Bool.xor (mask 0 && a) (Bool.xor (mask 1 && j) (mask 2 && c)) := by
  change Bool.xor (mask 0 && a) (Bool.xor (mask 1 && j) (Bool.xor (mask 2 && c) false)) = _
  rw [Bool.xor_false]

private theorem tripleMoment_eq (gate : Bool → Bool → Bool) (rates : ArmRates) (mask : Fin 3 → Bool) :
    CliqueParityMoments.moment (tripleLaw gate rates) mask ≈ₛ
      signMean (prior rates) (fun draw => CliqueParityMoments.selectedParity mask (triple gate draw)) := by
  change expect (tripleLaw gate rates) (fun row => characterSign (CliqueParityMoments.selectedParity mask row)) ≈ₛ _
  unfold expect tripleLaw
  rw [signedMass_map]
  exact expect_sign _ _

private theorem moment_with_C (gate : Bool → Bool → Bool) (rates : ArmRates) (mask : Fin 3 → Bool)
    (selected : mask 2 = true) :
    CliqueParityMoments.moment (tripleLaw gate rates) mask ≈ₛ SignedRatio.zero := by
  let owner : Fin 4 → Fin 2 := fun i => if i = 2 then 1 else 0
  let left (block : FiniteProductGrouping.Block (fun _ : Fin 4 => Bool) owner 0) :=
    Bool.xor (mask 0 && Bool.xor (block 0 rfl) (block 3 rfl))
      (Bool.xor (mask 1 && gate (block 3 rfl) (block 1 rfl)) (block 1 rfl))
  let right (block : FiniteProductGrouping.Block (fun _ : Fin 4 => Bool) owner 1) := block 2 rfl
  let model := edgeModel gate (rateFactors rates)
  have matrix (draw : latent.Assignment) :
      CliqueParityMoments.selectedParity mask (triple gate draw) =
        Bool.xor (left (FiniteProductGrouping.encode owner draw 0)) (right (FiniteProductGrouping.encode owner draw 1)) := by
    unfold triple
    rw [selectedTriple, selected, Bool.true_and]
    have reorder : ∀ a j w v : Bool, (a ^^ (j ^^ (w ^^ v))) = ((a ^^ (j ^^ v)) ^^ w) := by decide
    exact reorder ..
  have fair : signMean (prior rates) (fun draw => right (FiniteProductGrouping.encode owner draw 1)) ≈ₛ SignedRatio.zero := by
    refine SignedRatio.equiv_trans (signed_congr ?_) (by
      change signed ((bitLaw 1 2 (by decide) (by decide)).probVal id) ≈ₛ SignedRatio.zero
      decide +kernel)
    exact FiniteProduct.record_coordinate_probVal 4 Bool (rateFactors rates) 2 id
  refine SignedRatio.equiv_trans (tripleMoment_eq gate rates mask) ?_
  refine SignedRatio.equiv_trans (signed_congr ((prior rates).probVal_congr _ _ matrix)) ?_
  refine SignedRatio.equiv_trans (grouped_xor model owner left right) ?_
  exact SignedRatio.equiv_trans (SignedRatio.mul_congr (SignedRatio.equiv_refl _) fair) (SignedRatio.mul_zero _)

private structure TripleMoments (p : FamilyParameter) (gate : Bool → Bool → Bool) (rates : ArmRates) : Prop where
  a : signMean (prior rates) bits.parentBit ≈ₛ meanA
  j : signMean (prior rates) (bits.gateBit gate) ≈ₛ signed p.joint
  b : signMean (prior rates) (bits.factualBit gate) ≈ₛ p.childMean

private theorem triple_eq {p : FamilyParameter} {g h : Bool → Bool → Bool} {rates other : ArmRates}
    (first : TripleMoments p g rates) (second : TripleMoments p h other) (event : Event (Fin 3 → Bool)) :
    QProb.Equiv ((tripleLaw g rates).probVal event) ((tripleLaw h other).probVal event) := by
  apply CliqueParityMoments.probVal_eq_of_moments _ _ _ event
  intro mask
  cases atC : mask 2
  · have reads (gate : Bool → Bool → Bool) (draw : latent.Assignment) :
        CliqueParityMoments.selectedParity mask (triple gate draw) =
          Bool.xor (mask 0 && bits.parentBit draw) (mask 1 && bits.gateBit gate draw) := by
      unfold triple
      rw [selectedTriple, atC, Bool.false_and, Bool.xor_false]
    have transfers (gate : Bool → Bool → Bool) (r : ArmRates) :=
      SignedRatio.equiv_trans (tripleMoment_eq gate r mask)
        (signed_congr ((prior r).probVal_congr _ _ (reads gate)))
    have left := transfers g rates
    have right := transfers h other
    refine SignedRatio.equiv_trans left (SignedRatio.equiv_trans ?_ (SignedRatio.equiv_symm right))
    cases mask 0 <;> cases mask 1 <;> simp only [Bool.false_and, Bool.true_and,
      Bool.false_xor, Bool.xor_false]
    · have zero (r : ArmRates) : signMean (prior r) (fun _ => false) ≈ₛ SignedRatio.one :=
        SignedRatio.equiv_trans (SignedRatio.equiv_symm (expect_sign _ _)) (expect_const _ 1)
      exact SignedRatio.equiv_trans (zero rates) (SignedRatio.equiv_symm (zero other))
    · exact SignedRatio.equiv_trans first.j (SignedRatio.equiv_symm second.j)
    · exact SignedRatio.equiv_trans first.a (SignedRatio.equiv_symm second.a)
    · exact SignedRatio.equiv_trans first.b (SignedRatio.equiv_symm second.b)
  · exact SignedRatio.equiv_trans (moment_with_C g rates mask atC)
      (SignedRatio.equiv_symm (moment_with_C h other mask atC))

private theorem observed_eq_from_triples {p : FamilyParameter} {g h : Bool → Bool → Bool} {rates other : ArmRates}
    (first : TripleMoments p g rates) (second : TripleMoments p h other) (event : Event signature.Assignment) :
    QProb.Equiv ((observedRecord g (rateFactors rates)).probVal event)
      ((observedRecord h (rateFactors other)).probVal event) := by
  have transport (gate : Bool → Bool → Bool) (r : ArmRates) :
      QProb.Equiv ((observedRecord gate (rateFactors r)).probVal event)
        ((tripleLaw gate r).probVal (fun row => event (restore row))) := by
    refine QProb.equiv_trans ((prior r).map_probVal (readout gate) event) ?_
    refine QProb.equiv_trans ((prior r).probVal_congr _ _
      (fun draw => congrArg event (readout_rebuild gate draw))) ?_
    exact QProb.equiv_symm ((prior r).map_probVal (triple gate) (fun row => event (restore row)))
  exact QProb.equiv_trans (transport g rates)
    (QProb.equiv_trans (triple_eq first second _) (QProb.equiv_symm (transport h other)))

namespace FamilyParameter

variable (p : FamilyParameter)

/-- The family's observational law is the complete law of the AND witness. -/
def law : FiniteProbRecord signature.Assignment := observedRecord Bool.and (rateFactors p.andRates)

def andWitness : ProjectedHiddenDAGModel graph := native Bool.and (rateFactors p.andRates)

def xorWitness (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    ProjectedHiddenDAGModel graph := native Bool.xor (rateFactors (p.xorRates root square))

private theorem and_triplet : TripleMoments p Bool.and p.andRates := by
  have parent := bits.parentMoment (rateFactors p.andRates)
  have parity := signed_congr (bits.andGateProbability (rateFactors p.andRates))
  have child := bits.andFactualMoment (rateFactors p.andRates)
  rw [shift_rate, incoming_rate] at parent
  rw [incoming_rate, outgoing_rate] at parity
  rw [shift_rate, incoming_rate, outgoing_rate] at child
  refine ⟨SignedRatio.equiv_trans parent p.andRates_parent,
    SignedRatio.equiv_trans parity (signed_congr p.andRates_joint), ?_⟩
  have shift : signed p.andRates.shift ≈ₛ ⟨1, 4, by decide⟩ := by
    change signed ⟨3, 8, by decide⟩ ≈ₛ ⟨1, 4, by decide⟩
    decide +kernel
  exact SignedRatio.equiv_trans child (SignedRatio.equiv_trans
    (SignedRatio.add_congr p.andRates_parent (SignedRatio.mul_congr
      (SignedRatio.mul_congr (SignedRatio.equiv_refl _) shift) (asSigned_congr p.andRates_joint))) p.cornerMean)

private theorem xor_triplet (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    TripleMoments p Bool.xor (p.xorRates root square) := by
  have parent := bits.parentMoment (rateFactors (p.xorRates root square))
  have parity := bits.xorGateMoment (rateFactors (p.xorRates root square))
  have child := bits.xorFactualMoment (rateFactors (p.xorRates root square))
  rw [shift_rate, incoming_rate] at parent
  rw [incoming_rate, outgoing_rate] at parity
  rw [outgoing_rate, shift_rate] at child
  exact ⟨SignedRatio.equiv_trans parent (p.xorRates_parent root square),
    SignedRatio.equiv_trans parity (p.xorRates_gate root square),
    SignedRatio.equiv_trans child (p.xorRates_child root square)⟩

theorem and_fits : Fits p.andWitness p.law := native_observed Bool.and (rateFactors p.andRates)

theorem xor_fits (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    Fits (p.xorWitness root square) p.law := by
  intro event
  exact QProb.equiv_trans (native_observed Bool.xor (rateFactors (p.xorRates root square)) event)
    (observed_eq_from_triples (p.xor_triplet root square) p.and_triplet event)

theorem and_risk_eq : QProb.Equiv (childRisk p.andWitness) p.andRisk := by
  have forced := bits.andForcedProbability (rateFactors p.andRates)
  rw [shift_rate, outgoing_rate] at forced
  exact QProb.equiv_trans (native_risk Bool.and (rateFactors p.andRates))
    (QProb.equiv_trans forced p.andRates_forced)

theorem xor_risk_eq (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter) :
    QProb.Equiv (childRisk (p.xorWitness root square)) p.xorRisk := by
  apply p.xor_probability
  have native := signed_congr (native_risk Bool.xor (rateFactors (p.xorRates root square)))
  have cancels : ∀ a v r : Bool, (a ^^ v) = ((a ^^ r) ^^ (r ^^ v)) := by decide
  refine SignedRatio.equiv_trans native (SignedRatio.equiv_trans
    (signed_congr ((prior (p.xorRates root square)).probVal_congr _ _ (fun draw => ?_)))
    (p.xor_triplet root square).b)
  exact cancels ..

private theorem map_event_zero (R : FiniteProbRecord Ω) (f : Ω → X) (event : Event X)
    (never : ∀ source, event (f source) = false) : ((R.map f).probVal event).num = 0 := by
  have replay := QProb.equiv_trans (R.map_probVal f event) (R.probVal_congr _ _ never)
  exact (QProb.equiv_num_zero_iff replay).mpr (eventMass_false R.atoms)

theorem law_moments : FamilyLawMoments p p.law := by
  have transport (event : Event signature.Assignment) (test : Event latent.Assignment)
      (same : ∀ draw, event (readout Bool.and draw) = test draw) :
      QProb.Equiv (p.law.probVal event) ((prior p.andRates).probVal test) :=
    QProb.equiv_trans ((prior p.andRates).map_probVal _ _)
      ((prior p.andRates).probVal_congr _ _ same)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply map_event_zero (prior p.andRates) (readout Bool.and) odd
    intro draw
    rw [readout_rebuild]
    have even : ∀ a j c : Bool, odd (restore (tripleWord a j c)) = false := by decide +kernel
    exact even ..
  · exact SignedRatio.equiv_trans (signed_congr (transport aEvent bits.parentBit (fun _ => rfl))) p.and_triplet.a
  · refine SignedRatio.equiv_trans (signed_congr (transport jEvent (bits.gateBit Bool.and) (fun draw => ?_)))
      p.and_triplet.j
    rw [readout_rebuild]
    have parity : ∀ a j c : Bool, jEvent (restore (tripleWord a j c)) = j := by decide +kernel
    exact parity ..
  · refine SignedRatio.equiv_trans (signed_congr (transport bEvent (bits.factualBit Bool.and) (fun draw => ?_)))
      p.and_triplet.b
    rw [readout_rebuild]
    rfl

private theorem bitLaw_support (rate : QProb) (positive : 0 < rate.num) (interior : rate.num < rate.den)
    (value : Bool) :
    (bitLaw rate.num rate.den rate.den_pos (Nat.le_of_lt interior)).support value = true := by
  apply decide_eq_true
  apply (eventMass_pos_iff_exists_atom ..).mpr
  cases value
  · exact ⟨(false, rate.den - rate.num), List.mem_cons_self .., Nat.sub_pos_of_lt interior, rfl⟩
  · exact ⟨(true, rate.num), List.mem_cons_of_mem _ (List.mem_cons_self ..), positive, rfl⟩

private theorem factor_present (i : Fin 4) (value : Bool) :
    (edgeModel Bool.and (rateFactors p.andRates)).factorSupport i value = true := by
  have coverage : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
  rcases coverage i with rfl | rfl | rfl | rfl
  · exact bitLaw_support ⟨3, 8, by decide⟩ (by decide) (by decide) value
  · apply bitLaw_support p.andRates.outgoing
    · have := p.half_lt
      change 0 < 4 * p.joint.num
      omega
    · have := p.upper
      have := p.joint.den_pos
      change 4 * p.joint.num < 3 * p.joint.den
      omega
  · exact bitLaw_support ⟨1, 2, by decide⟩ (by decide) (by decide) value
  · exact bitLaw_support ⟨3, 4, by decide⟩ (by decide) (by decide) value

private theorem every_even_row (row : signature.Assignment) (even : odd row = false) :
    ∃ draw : latent.Assignment, readout Bool.and draw = row := by
  let a := row 0
  let j := jEvent row
  let c := row 2
  let draw : latent.Assignment := word (Bool.xor a j) true (!c) j
  have restored : restore (tripleWord a j c) = row := by
    have row_eq : word (row 0) (row 1) (row 2) (row 3) = row := by
      have coverage : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
      funext i
      rcases coverage i with rfl | rfl | rfl | rfl <;> rfl
    have check : ∀ a b c d : Bool, odd (word a b c d) = false →
        restore (tripleWord a (a ^^ b) c) = word a b c d := by decide +kernel
    exact (check (row 0) (row 1) (row 2) (row 3) (by rw [row_eq]; exact even)).trans row_eq
  refine ⟨draw, ?_⟩
  rw [readout_rebuild]
  have equal : triple Bool.and draw = tripleWord a j c := by
    have check : ∀ (a j c : Bool) (i : Fin 3),
        triple Bool.and (word (a ^^ j) true (!c) j) i = tripleWord a j c i := by decide +kernel
    exact funext (check a j c)
  rw [equal]
  exact restored

private theorem map_supported [DecidableEq Ω] [DecidableEq X] (R : FiniteProbRecord Ω)
    (f : Ω → X) (source : Ω) (value : X) (supported : R.support source = true)
    (same : f source = value) : (R.map f).support value = true := by
  have positive : R.EventPositive (fun source => singletonEvent value (f source)) :=
    (R.eventPositive_iff_exists_supported _).mpr ⟨source, supported, decide_eq_true same⟩
  exact decide_eq_true ((QProb.equiv_num_pos_iff (R.map_probVal f (singletonEvent value))).mpr positive)

private theorem unsupported_at_null_event [DecidableEq Ω] (R : FiniteProbRecord Ω)
    (event : Event Ω) (zero : (R.probVal event).num = 0) (value : Ω)
    (selected : event value = true) : R.support value = false := by
  cases supported : R.support value with
  | false => rfl
  | true =>
    have positive := (R.eventPositive_iff_exists_supported event).mpr ⟨value, supported, selected⟩
    exact False.elim (Nat.ne_of_gt positive zero)

/-- All members of the family have exactly the eight even cells in
their observed support. The AND witness reaches every even cell. -/
theorem law_support (row : signature.Assignment) : p.law.support row = !odd row := by
  cases parity : odd row with
  | false =>
    obtain ⟨draw, equal⟩ := every_even_row row parity
    let model := edgeModel Bool.and (rateFactors p.andRates)
    have supported : model.prior.support draw = true :=
      (model.prior_support_iff_factorSupport draw).mpr (fun i => p.factor_present i (draw i))
    exact map_supported (prior p.andRates) (readout Bool.and) draw row supported equal
  | true =>
    exact unsupported_at_null_event p.law odd p.law_moments.even row parity

private def referenceParameter : FamilyParameter := ⟨⟨15, 28, by decide⟩, by decide, by decide⟩

private def referenceLaw : FiniteProduct.IndependentLaw (fun _ : Fin 4 => Bool) :=
  ⟨rateFactors referenceParameter.andRates, prior referenceParameter.andRates,
    FiniteProduct.record_rectangular_probVal 4 _ _⟩

private def branchEvent (event : Event signature.Assignment) (value : Bool) (draw : latent.Assignment) : Bool :=
  event (readout Bool.and (FiniteProduct.replaceCoordinate (1 : Fin 4) value draw))

/-- The two fixed observational readouts obtained by selecting the BC
bit before drawing the remaining independent factors. -/
def branchProbability (value : Bool) (event : Event signature.Assignment) : QProb :=
  referenceLaw.prior.probVal (branchEvent event value)

private theorem mixtureOfBranches (rate : QProb) (bound : rate.num ≤ rate.den) (R : FiniteProbRecord Ω)
    (test : Event (Bool × Ω)) :
    (((bitLaw rate.num rate.den rate.den_pos bound).product R).probVal test).toSignedRatio ≈ₛ
      (SignedRatio.sub SignedRatio.one rate.toSignedRatio) *ₛ (R.probVal (fun x => test (false, x))).toSignedRatio +ₛ
        rate.toSignedRatio *ₛ (R.probVal (fun x => test (true, x))).toSignedRatio := by
  let left := R.probVal (fun x => test (false, x))
  let right := R.probVal (fun x => test (true, x))
  let complement : QProb := ⟨rate.den - rate.num, rate.den, rate.den_pos⟩
  have complement_eq : complement.toSignedRatio ≈ₛ SignedRatio.sub SignedRatio.one rate.toSignedRatio := by
    change ((rate.den - rate.num : Nat) : Int) * ↑(1 * rate.den) =
      (1 * (rate.den : Int) + -(rate.num : Int) * 1) * (rate.den : Int)
    rw [Nat.one_mul, Int.natCast_sub bound]
    simp only [Int.one_mul, Int.mul_one]
    rfl
  have raw : QProb.Equiv (((bitLaw rate.num rate.den rate.den_pos bound).product R).probVal test)
      (QProb.add (QProb.mul complement left) (QProb.mul rate right)) := by
    change eventMass (weightedCartesian [(false, rate.den - rate.num), (true, rate.num)] R.atoms) test * _ = _
    rw [eventMass_weightedCartesian_bind]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    change ((rate.den - rate.num) * left.num + rate.num * right.num) *
      ((rate.den * R.den) * (rate.den * R.den)) =
      (((rate.den - rate.num) * left.num) * (rate.den * R.den) +
        (rate.num * right.num) * (rate.den * R.den)) * (rate.den * R.den)
    simp only [Nat.add_mul, Nat.mul_assoc]
  have lift := QProb.toSignedRatio_congr raw
  rw [QProb.toSignedRatio_add, QProb.toSignedRatio_mul, QProb.toSignedRatio_mul] at lift
  exact SignedRatio.equiv_trans lift (SignedRatio.add_congr
    (SignedRatio.mul_congr complement_eq (SignedRatio.equiv_refl _)) (SignedRatio.equiv_refl _))

/-- Every observational event probability on the family is affine in
the outgoing BC rate. Only that one independent factor varies. -/
theorem law_affine (event : Event signature.Assignment) :
    (p.law.probVal event).toSignedRatio ≈ₛ
      (SignedRatio.sub SignedRatio.one p.andRates.outgoing.toSignedRatio) *ₛ (branchProbability false event).toSignedRatio +ₛ
        p.andRates.outgoing.toSignedRatio *ₛ (branchProbability true event).toSignedRatio := by
  let rate := p.andRates.outgoing
  let factor := bitLaw rate.num rate.den rate.den_pos p.andRates.outgoingBound
  let target := referenceLaw.replace (1 : Fin 4) factor
  let test : Event latent.Assignment := fun draw => event (readout Bool.and draw)
  have factors : FiniteProduct.replaceFactor referenceLaw.factor (1 : Fin 4) factor = rateFactors p.andRates := by
    have alternatives : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide +kernel
    funext i
    rcases alternatives i with rfl | rfl | rfl | rfl <;> rfl
  have complete : ∀ b : Bool, b ∈ [false, true] := by decide
  have canonical := FiniteProduct.canonical_probVal target (fun _ => [false, true])
    (fun _ => complete) (fun _ => inferInstance) test
  change QProb.Equiv ((FiniteProduct.record 4 _ (FiniteProduct.replaceFactor referenceLaw.factor (1 : Fin 4) factor)).probVal test)
    (target.prior.probVal test) at canonical
  rw [factors] at canonical
  have replaced : QProb.Equiv (target.prior.probVal test)
      ((factor.product referenceLaw.prior).probVal (fun pair => branchEvent event pair.1 pair.2)) :=
    (factor.product referenceLaw.prior).map_probVal _ _
  have law_eq := QProb.equiv_trans ((prior p.andRates).map_probVal (readout Bool.and) event)
    (QProb.equiv_trans canonical replaced)
  exact SignedRatio.equiv_trans (QProb.toSignedRatio_congr law_eq)
    (mixtureOfBranches rate p.andRates.outgoingBound referenceLaw.prior (fun pair => branchEvent event pair.1 pair.2))

end FamilyParameter
end Thesis.Causality.Examples.OppositeBowPointIdentification
