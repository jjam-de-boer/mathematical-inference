import Thesis.Examples.OppositeBowPointIdentification.ArmMoments
import Thesis.Examples.OppositeBowPointIdentification.SupportedGate
import Thesis.Examples.OppositeBowPointIdentification.FamilyConstraints

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability FiniteProbRecord

/-!
# Graph-wide upper classification of attainable risks

The three signed moments and null odd mass are enough to force the
AND risk or the XOR risk with a rational square-root witness. This
direction applies to every finite hidden DAG of the projection, before
any construction of fitting examples for the family.
-/

local infix:50 " ≈ₛ " => SignedRatio.Equiv
local infixl:70 " *ₛ " => SignedRatio.mul

/-- Agreement on every observed event, including zero-probability cells. -/
abbrev Fits (original : ProjectedHiddenDAGModel graph)
    (law : FiniteProbRecord signature.Assignment) :=
  ∀ event, QProb.Equiv (original.model.observationalValue event) (law.probVal event)

def aEvent (sample : signature.Assignment) := sample 0
def bEvent (sample : signature.Assignment) := sample 1
def jEvent (sample : signature.Assignment) := Bool.xor (sample 0) (sample 1)

/-- Observational constraints used by the graph-wide exclusion. -/
structure FamilyLawMoments (p : FamilyParameter) (law : FiniteProbRecord signature.Assignment) : Prop where
  even : (law.probVal odd).num = 0
  parent : signMean law aEvent ≈ₛ meanA
  parity : signMean law jEvent ≈ₛ signed p.joint
  child : signMean law bEvent ≈ₛ p.childMean

/-- The upper classification keeps the square-root witness in the XOR case. -/
def AllowedRisk (p : FamilyParameter) (risk : QProb) : Prop :=
  QProb.Equiv risk p.andRisk ∨
    (∃ root : QProb, QProb.Equiv (QProb.mul root root) p.squareParameter ∧ QProb.Equiv risk p.xorRisk)

variable {p : FamilyParameter} {law : FiniteProbRecord signature.Assignment}

private abbrev Draw (original : ProjectedHiddenDAGModel graph) := ArmBits.Draw (EdgeValue original)
private def factual (original : ProjectedHiddenDAGModel graph) (event : Event signature.Assignment) :
    Event (Draw original) := fun draw => event ((grouped original).eval draw)

private def setEvent (original : ProjectedHiddenDAGModel graph) : Event (Draw original) :=
  fun draw => (grouped original).evalUnder setAZero.value draw (1 : Fin 4)

private abbrev drawSupported (original : ProjectedHiddenDAGModel graph) (draw : Draw original) :=
  (grouped original).prior.support draw = true

private def onSupport {original : ProjectedHiddenDAGModel graph} {draw : Draw original}
    (present : drawSupported original draw) (i : Fin 4) : Supported original i :=
  ⟨draw i, ((grouped original).prior_support_iff_factorSupport draw).mp present i⟩

private def extend {original : ProjectedHiddenDAGModel graph} {i : Fin 4}
    (bit : Supported original i → Bool) (value : EdgeValue original i) : Bool :=
  if present : (grouped original).factorSupport i value = true then bit ⟨value, present⟩ else false

private theorem extend_on {original : ProjectedHiddenDAGModel graph} {i : Fin 4}
    (bit : Supported original i → Bool) (value : Supported original i) :
    extend bit value.val = bit value := by simp only [extend, dif_pos value.property]

private theorem prior_congr (original : ProjectedHiddenDAGModel graph) {test read : Event (Draw original)}
    (agrees : ∀ draw, drawSupported original draw → test draw = read draw) :
    QProb.Equiv ((grouped original).prior.probVal test) ((grouped original).prior.probVal read) := by
  let law := (grouped original).prior
  apply law.probVal_congr_on_probability_one law.support test read _ agrees
  apply (law.probVal_one_iff_complement_not_positive law.support).mpr
  intro positive
  obtain ⟨draw, present, impossible⟩ := (law.eventPositive_iff_exists_supported _).mp positive
  rw [present] at impossible
  cases impossible

private theorem moment_congr (original : ProjectedHiddenDAGModel graph) {test read : Event (Draw original)}
    (agrees : ∀ draw, drawSupported original draw → test draw = read draw) :
    signMean (grouped original).prior test ≈ₛ signMean (grouped original).prior read :=
  signed_congr (prior_congr original agrees)

private theorem dataMoment (original : ProjectedHiddenDAGModel graph) (fits : Fits original law)
    (event : Event signature.Assignment) (mean : SignedRatio)
    (known : signMean law event ≈ₛ mean) :
    signMean (grouped original).prior (factual original event) ≈ₛ mean := by
  refine SignedRatio.equiv_trans (signed_congr ?_) known
  exact QProb.equiv_trans (QProb.equiv_symm ((grouped original).observationalValue_eq event))
    (QProb.equiv_trans (grouped_observationalValue original event) (fits event))

private theorem odd_null (original : ProjectedHiddenDAGModel graph) (fits : Fits original law)
    (moments : FamilyLawMoments p law) :
    (original.model.observationalValue odd).num = 0 :=
  (QProb.equiv_num_zero_iff (fits odd)).mpr moments.even

private theorem xorRelations : ∀ a b j : Bool, (a ^^ b) = j → b = (a ^^ j) ∧ a = (b ^^ j) := by decide

private theorem fittedParity (original : ProjectedHiddenDAGModel graph)
    (parity : Supported original 3 → Supported original 1 → Bool)
    (shared : ∀ (u : Supported original 0) (r : Supported original 3) (v : Supported original 1),
      Bool.xor (outputA original u.val r.val)
        (outputB original (outputA original u.val r.val) u.val v.val) = parity r v)
    (draw : Draw original) (present : drawSupported original draw) :
    factual original jEvent draw = parity (onSupport present 3) (onSupport present 1) := by
  change Bool.xor ((grouped original).eval draw 0) ((grouped original).eval draw 1) = _
  rw [eval_A, eval_B]
  exact shared (onSupport present 0) (onSupport present 3) (onSupport present 1)

private theorem exclude_left_independent (original : ProjectedHiddenDAGModel graph)
    (fits : Fits original law) (moments : FamilyLawMoments p law) (fromBC : Supported original 1 → Bool)
    (shared : ∀ (draw : Draw original) (present : drawSupported original draw),
      factual original jEvent draw = fromBC (onSupport present 1)) : False := by
  let owner : Fin 4 → Fin 2 := fun i => if i = 1 then 1 else 0
  let left (block : FiniteProductGrouping.Block (EdgeValue original) owner 0) :=
    outputA original (block 0 rfl) (block 3 rfl)
  let right (block : FiniteProductGrouping.Block (EdgeValue original) owner 1) :=
    extend fromBC (block 1 rfl)
  let readA : Event (Draw original) := fun draw => left (FiniteProductGrouping.encode owner draw 0)
  let readJ : Event (Draw original) := fun draw => right (FiniteProductGrouping.encode owner draw 1)
  have readA_eq (draw : Draw original) : factual original aEvent draw = readA draw := eval_A original draw
  have readJ_eq (draw : Draw original) (present : drawSupported original draw) :
      factual original jEvent draw = readJ draw :=
    (shared draw present).trans (extend_on fromBC (onSupport present 1)).symm
  have readB_eq (draw : Draw original) (present : drawSupported original draw) :
      factual original bEvent draw = Bool.xor (readA draw) (readJ draw) := by
    have read := (xorRelations _ _ _ (readJ_eq draw present)).1
    change factual original bEvent draw = (factual original aEvent draw ^^ readJ draw) at read
    rw [readA_eq draw] at read
    exact read
  have split := grouped_xor (grouped original) owner left right
  have a := dataMoment original fits aEvent meanA moments.parent
  have b := dataMoment original fits bEvent p.childMean moments.child
  have j := dataMoment original fits jEvent (signed p.joint) moments.parity
  have aRead := SignedRatio.equiv_trans
    (SignedRatio.equiv_symm (moment_congr original (fun draw _ => readA_eq draw))) a
  have jRead := SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original readJ_eq)) j
  have bRead := SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original readB_eq)) b
  exact p.noIncomingIndependent (SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.mul_congr aRead jRead))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm split) bRead))

private theorem exclude_right_independent (original : ProjectedHiddenDAGModel graph)
    (fits : Fits original law) (moments : FamilyLawMoments p law) (fromDA : Supported original 3 → Bool)
    (fromAB : Supported original 0 → Bool)
    (shared : ∀ (draw : Draw original) (present : drawSupported original draw),
      factual original jEvent draw = fromDA (onSupport present 3))
    (child : ∀ (draw : Draw original) (present : drawSupported original draw),
      factual original bEvent draw = fromAB (onSupport present 0)) : False := by
  let owner : Fin 4 → Fin 2 := fun i => if i = 3 then 1 else 0
  let left (block : FiniteProductGrouping.Block (EdgeValue original) owner 0) :=
    extend fromAB (block 0 rfl)
  let right (block : FiniteProductGrouping.Block (EdgeValue original) owner 1) :=
    extend fromDA (block 3 rfl)
  let readB : Event (Draw original) := fun draw => left (FiniteProductGrouping.encode owner draw 0)
  let readJ : Event (Draw original) := fun draw => right (FiniteProductGrouping.encode owner draw 1)
  have readB_eq (draw : Draw original) (present : drawSupported original draw) :
      factual original bEvent draw = readB draw :=
    (child draw present).trans (extend_on fromAB (onSupport present 0)).symm
  have readJ_eq (draw : Draw original) (present : drawSupported original draw) :
      factual original jEvent draw = readJ draw :=
    (shared draw present).trans (extend_on fromDA (onSupport present 3)).symm
  have readA_eq (draw : Draw original) (present : drawSupported original draw) :
      factual original aEvent draw = Bool.xor (readB draw) (readJ draw) := by
    have read := (xorRelations _ _ _ (readJ_eq draw present)).2
    change factual original aEvent draw = (factual original bEvent draw ^^ readJ draw) at read
    rw [readB_eq draw present] at read
    exact read
  have split := grouped_xor (grouped original) owner left right
  have a := dataMoment original fits aEvent meanA moments.parent
  have b := dataMoment original fits bEvent p.childMean moments.child
  have j := dataMoment original fits jEvent (signed p.joint) moments.parity
  have bRead := SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original readB_eq)) b
  have jRead := SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original readJ_eq)) j
  have aRead := SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original readA_eq)) a
  exact p.noOutgoingIndependent (SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.mul_congr bRead jRead))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm split) aRead))

private structure GateAgreement {original : ProjectedHiddenDAGModel graph}
    (bits : ArmBits (EdgeValue original)) (gate : Bool → Bool → Bool) : Prop where
  parent : ∀ draw, drawSupported original draw → factual original aEvent draw = bits.parentBit draw
  parity : ∀ draw, drawSupported original draw → factual original jEvent draw = bits.gateBit gate draw
  forced : ∀ draw, drawSupported original draw → setEvent original draw = bits.forcedBit gate draw

private theorem GateAgreement.factualValue {original : ProjectedHiddenDAGModel graph}
    {bits : ArmBits (EdgeValue original)} {gate : Bool → Bool → Bool} (agrees : GateAgreement bits gate)
    (draw : Draw original) (present : drawSupported original draw) :
    factual original bEvent draw = bits.factualBit gate draw := by
  have read := (xorRelations _ _ _ (agrees.parity draw present)).1
  change factual original bEvent draw = (factual original aEvent draw ^^ bits.gateBit gate draw) at read
  rw [agrees.parent draw present] at read
  exact read

private theorem xor_case {original : ProjectedHiddenDAGModel graph} (fits : Fits original law)
    (moments : FamilyLawMoments p law) (bits : ArmBits (EdgeValue original))
    (agrees : GateAgreement (original := original) bits Bool.xor) :
    AllowedRisk p (childRisk original) := by
  let factor := (grouped original).factor
  let a := signed (bits.shiftProb factor)
  let v := signed (bits.outgoingProb factor)
  let r := signed (bits.incomingProb factor)
  have A : a *ₛ r ≈ₛ meanA := SignedRatio.equiv_trans (SignedRatio.equiv_symm (bits.parentMoment factor))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.parent))
      (dataMoment original fits aEvent meanA moments.parent))
  have J : r *ₛ v ≈ₛ signed p.joint := SignedRatio.equiv_trans (SignedRatio.equiv_symm (bits.xorGateMoment factor))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.parity))
      (dataMoment original fits jEvent (signed p.joint) moments.parity))
  have B : v *ₛ a ≈ₛ p.childMean := SignedRatio.equiv_trans (SignedRatio.equiv_symm (bits.xorFactualMoment factor))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.factualValue))
      (dataMoment original fits bEvent p.childMean moments.child))
  have rearranged : (a *ₛ r) *ₛ (r *ₛ v) ≈ₛ (v *ₛ a) *ₛ (r *ₛ r) := by
    simp only [SignedRatio.Equiv, SignedRatio.mul, Int.natCast_mul]
    ac_rfl
  have square := p.square_of_xor r (SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.mul_congr A J))
    (SignedRatio.equiv_trans rearranged (SignedRatio.mul_congr B (SignedRatio.equiv_refl (r *ₛ r)))))
  have cancels : ∀ a r v : Bool, ((a ^^ r) ^^ (r ^^ v)) = (a ^^ v) := by decide
  have equal (draw : Draw original) (present : drawSupported original draw) :
      setEvent original draw = factual original bEvent draw :=
    (agrees.forced draw present).trans ((cancels ..).symm.trans (agrees.factualValue draw present).symm)
  have riskLaw : QProb.Equiv (childRisk original) ((grouped original).prior.probVal (factual original bEvent)) :=
    QProb.equiv_trans (QProb.equiv_symm (grouped_childRisk original))
      (QProb.equiv_trans ((grouped original).interventionalValue_eq setAZero.value bEvent) (prior_congr original equal))
  have risk := p.xor_probability _ (SignedRatio.equiv_trans (signed_congr riskLaw)
    (dataMoment original fits bEvent p.childMean moments.child))
  exact Or.inr ⟨⟨r.num.natAbs, r.den, r.den_pos⟩, square, risk⟩

private theorem corner_value {original : ProjectedHiddenDAGModel graph} (fits : Fits original law) (moments : FamilyLawMoments p law)
    (bits : ArmBits (EdgeValue original)) (agrees : GateAgreement (original := original) bits Bool.and) :
    QProb.Equiv (childRisk original) p.andRisk := by
  let factor := (grouped original).factor
  have a := SignedRatio.equiv_trans (SignedRatio.equiv_symm (bits.parentMoment factor))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.parent))
      (dataMoment original fits aEvent meanA moments.parent))
  have j := SignedRatio.equiv_trans (SignedRatio.equiv_symm (signed_congr (bits.andGateProbability factor)))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.parity))
      (dataMoment original fits jEvent (signed p.joint) moments.parity))
  have b := SignedRatio.equiv_trans (SignedRatio.equiv_symm (bits.andFactualMoment factor))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.factualValue))
      (dataMoment original fits bEvent p.childMean moments.child))
  exact QProb.equiv_trans (QProb.equiv_symm (grouped_childRisk original))
    (QProb.equiv_trans ((grouped original).interventionalValue_eq setAZero.value bEvent)
      (QProb.equiv_trans (prior_congr original agrees.forced)
        (QProb.equiv_trans (bits.andForcedProbability factor) (p.cornerRisk _ _ _ a j b))))

private theorem exclude_complement_corner {original : ProjectedHiddenDAGModel graph}
    (fits : Fits original law) (moments : FamilyLawMoments p law) (bits : ArmBits (EdgeValue original))
    (agrees : GateAgreement (original := original) bits (fun r v => !(r && v))) : False := by
  let factor := (grouped original).factor
  have a := SignedRatio.equiv_trans (SignedRatio.equiv_symm (bits.parentMoment factor))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.parent))
      (dataMoment original fits aEvent meanA moments.parent))
  have j := SignedRatio.equiv_trans (SignedRatio.equiv_symm
      (SignedRatio.neg_congr (signed_congr (bits.andGateProbability factor))))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (signed_neg_complement _ (bits.gateBit Bool.and)))
      (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original agrees.parity))
        (dataMoment original fits jEvent (signed p.joint) moments.parity)))
  have flip : ∀ a b : Bool, (a ^^ !b) = !(a ^^ b) := by decide
  have factualNeg (draw : Draw original) (present : drawSupported original draw) :
      factual original bEvent draw = !bits.factualBit Bool.and draw :=
    (agrees.factualValue draw present).trans (flip ..)
  have b := SignedRatio.equiv_trans (SignedRatio.equiv_symm (SignedRatio.neg_congr (bits.andFactualMoment factor)))
    (SignedRatio.equiv_trans (SignedRatio.equiv_symm (signed_neg_complement _ (bits.factualBit Bool.and)))
      (SignedRatio.equiv_trans (SignedRatio.equiv_symm (moment_congr original factualNeg))
        (dataMoment original fits bEvent p.childMean moments.child)))
  exact p.noComplementCorner _ _ _ a j b

private theorem solve_table {original : ProjectedHiddenDAGModel graph} (fits : Fits original law) (moments : FamilyLawMoments p law)
    (bits : ArmBits (EdgeValue original)) (gate : Bool → Bool → Bool) (agrees : GateAgreement (original := original) bits gate)
    (usesLeft : ∃ v, gate false v ≠ gate true v) (usesRight : ∃ r, gate r false ≠ gate r true) :
    AllowedRisk p (childRisk original) := by
  rcases OppositeBowParity.interactionCases gate usesLeft usesRight with ⟨offset, equation⟩ |
    ⟨hitR, hitV, rare, equation⟩
  · let changed : ArmBits (EdgeValue original) := ⟨bits.shift, fun v => Bool.xor offset (bits.outgoing v), bits.incoming⟩
    have reorder : ∀ c a b : Bool, (c ^^ (a ^^ b)) = (a ^^ (c ^^ b)) := by decide
    apply xor_case fits moments changed ⟨agrees.parent, ?_, ?_⟩
    · intro draw present
      exact (agrees.parity draw present).trans ((equation ..).trans (reorder ..))
    · intro draw present
      exact (agrees.forced draw present).trans ((equation ..).trans (reorder ..))
  · let changed : ArmBits (EdgeValue original) :=
      ⟨fun u => bits.shift u == hitR, fun v => bits.outgoing v == hitV, fun r => bits.incoming r == hitR⟩
    have preserves : ∀ a r hit : Bool, (a ^^ r) = ((a == hit) ^^ (r == hit)) := by decide
    have parent (draw : Draw original) (present : drawSupported original draw) :
        factual original aEvent draw = changed.parentBit draw :=
      (agrees.parent draw present).trans (preserves ..)
    cases rare
    · have flipped : ∀ trigger : Bool, (if trigger then false else !false) = !trigger := by decide
      apply False.elim (exclude_complement_corner fits moments changed ⟨parent, ?_, ?_⟩)
      · intro draw present
        exact (agrees.parity draw present).trans ((equation ..).trans (flipped _))
      · intro draw present
        exact (agrees.forced draw present).trans ((equation ..).trans (flipped _))
    · have unchanged : ∀ trigger : Bool, (if trigger then true else !true) = trigger := by decide
      apply Or.inl (corner_value fits moments changed ⟨parent, ?_, ?_⟩)
      · intro draw present
        exact (agrees.parity draw present).trans ((equation ..).trans (unchanged _))
      · intro draw present
        exact (agrees.forced draw present).trans ((equation ..).trans (unchanged _))

/-- Native fits give only one of the two indicated risks, and the XOR
value requires a rational square root. -/
theorem allowedRisk_of_moments (original : ProjectedHiddenDAGModel graph) (fits : Fits original law) (moments : FamilyLawMoments p law) :
    AllowedRisk p (childRisk original) := by
  obtain ⟨parity, shared, cases⟩ := parityCases original (odd_null original fits moments)
  have j := fittedParity original parity shared
  rcases cases with ⟨fromBC, noR⟩ | ⟨fromDA, fromAB, noV, child⟩ |
    ⟨shift, incoming, outgoing, gate, parent, table, forced, usesLeft, usesRight⟩
  · exact False.elim (exclude_left_independent original fits moments fromBC
      (fun draw present => (j draw present).trans (noR _ _)))
  · apply False.elim (exclude_right_independent original fits moments fromDA fromAB
      (fun draw present => (j draw present).trans (noV _ _)) ?_)
    intro draw present
    unfold factual bEvent
    rw [eval_B]
    exact child _ (onSupport present 0) (onSupport present 1)
  · let bits : ArmBits (EdgeValue original) := ⟨extend shift, extend outgoing, extend incoming⟩
    apply solve_table fits moments bits gate ⟨?_, ?_, ?_⟩ usesLeft usesRight
    · intro draw present
      change (grouped original).eval draw 0 = Bool.xor (extend shift (draw (0 : Fin 4)))
        (extend incoming (draw (3 : Fin 4)))
      rw [eval_A]
      have fromShift := extend_on shift (onSupport present 0)
      have fromIncoming := extend_on incoming (onSupport present 3)
      change extend shift (draw (0 : Fin 4)) = _ at fromShift
      change extend incoming (draw (3 : Fin 4)) = _ at fromIncoming
      rw [fromShift, fromIncoming]
      exact parent (onSupport present 0) (onSupport present 3)
    · intro draw present
      change _ = gate (extend incoming (draw (3 : Fin 4))) (extend outgoing (draw (1 : Fin 4)))
      have fromIncoming := extend_on incoming (onSupport present 3)
      have fromOutgoing := extend_on outgoing (onSupport present 1)
      change extend incoming (draw (3 : Fin 4)) = _ at fromIncoming
      change extend outgoing (draw (1 : Fin 4)) = _ at fromOutgoing
      rw [fromIncoming, fromOutgoing]
      exact (j draw present).trans (table ..)
    · intro draw present
      change (grouped original).evalUnder setAZero.value draw 1 =
        gate (extend shift (draw (0 : Fin 4))) (extend outgoing (draw (1 : Fin 4)))
      rw [eval_setAZero_B]
      have reduced := forced false (onSupport present 0) (onSupport present 1)
      simp only [Bool.false_xor, Bool.xor_false] at reduced
      have fromShift := extend_on shift (onSupport present 0)
      have fromOutgoing := extend_on outgoing (onSupport present 1)
      change extend shift (draw (0 : Fin 4)) = _ at fromShift
      change extend outgoing (draw (1 : Fin 4)) = _ at fromOutgoing
      rw [fromShift, fromOutgoing]
      exact reduced

end Thesis.Causality.Examples.OppositeBowPointIdentification
