import Thesis.Causality.ResponseParityMeasurement
import Thesis.Probability.FiniteProductExtensional

namespace Thesis.Causality.ResponseParityMeasurement

open Probability FiniteProbRecord

variable {count : Nat}

/-!
# Replay the entire observed row from a parity allocation

An allocation records only the response parity and the choice of
certificate. Independent fair signs furnish the zero-setting outputs.
At any specified setting the actual outputs are again independent fair
signs. The only other recorded data are the certificate and the signs it
requires, so this gives the same row for every admissible allocation with
the specified report marginal. The statement covers arbitrary events,
including events involving coordinates the reporter did not name.
-/

def describe (route : Route count) (signs : Word count) : Report count :=
  match route with
  | none => .all signs
  | some i => .failure i (signs i)

/-- The parity asserted at a coordinate. When a failure is reported,
only the value at the named coordinate is used. -/
def claimed (demand : Word count) (route : Route count) (i : Fin count) : Bool :=
  match route with
  | none => demand i
  | some j => if j.val = i.val then !demand i else demand i

def Route.Honest (route : Route count) (demand parity : Word count) : Prop :=
  match route with
  | none => ∀ i, parity i = demand i
  | some i => parity i = !demand i

def flipWord (mask signs : Word count) : Word count :=
  fun i => Bool.xor (signs i) (mask i)

def fairBit : FiniteProbRecord Bool where
  atoms := [(false, 1), (true, 1)]
  den := 2
  den_pos := by decide
  total_mass := rfl

def fairSigns (count : Nat) : FiniteProbRecord (Word count) :=
  FiniteProduct.record count (fun _ => Bool) (fun _ => fairBit)

private theorem fairBit_flip (mask : Bool) (event : Event Bool) :
    (fairBit.probVal (fun bit => event (Bool.xor bit mask))).Equiv (fairBit.probVal event) := by
  cases mask <;> cases f : event false <;> cases t : event true <;>
    simp [QProb.Equiv, probVal, fairBit, eventMass, f, t]

private theorem fairSigns_flip (mask : Word count) (event : Event (Word count)) :
    ((fairSigns count).probVal (fun signs => event (flipWord mask signs))).Equiv
      ((fairSigns count).probVal event) := by
  refine QProb.equiv_trans (QProb.equiv_symm ((fairSigns count).map_probVal (flipWord mask) event)) ?_
  -- Rectangles reduce the coordinatewise flip to the two atoms of a fair bit.
  have compare (test : Event (Word count)) :
      (((fairSigns count).map (flipWord mask)).probVal test).Equiv ((fairSigns count).probVal test) := by
    refine FiniteProduct.probVal_extensional_of_rectangles _ _ (fun _ => [false, true])
      (fun _ bit => by cases bit <;> simp) (fun _ => inferInstance) (fun coordinate => ?_) test
    let flipped := fun i bit => coordinate i (Bool.xor bit (mask i))
    refine QProb.equiv_trans ((fairSigns count).map_probVal (flipWord mask) _) ?_
    have equalEvents (signs : Word count) :
        FiniteProduct.rectangularEvent count (fun _ => Bool) coordinate (flipWord mask signs) =
          FiniteProduct.rectangularEvent count (fun _ => Bool) flipped signs := by
      apply Bool.eq_iff_iff.mpr
      simp only [FiniteProduct.rectangularEvent_eq_true_iff, flipWord, flipped]
    refine QProb.equiv_trans ((fairSigns count).probVal_congr _ _ equalEvents) ?_
    refine QProb.equiv_trans (FiniteProduct.record_rectangular_probVal count _ _ flipped) ?_
    refine QProb.equiv_trans (FiniteProduct.qProduct_congr count (fun i => fairBit_flip (mask i) (coordinate i))) ?_
    exact QProb.equiv_symm (FiniteProduct.record_rectangular_probVal count _ _ coordinate)
  exact compare event

/-- Read the observed row from its report marginal and fair replies
at the supplied setting. The reported reference signs are reconstructed
only at positions where the admitted label names a parity. -/
def referenceView (demand setting : Word count) (unit : Route count × Word count) : Observation count :=
  (unit.2, describe unit.1 (flipWord (fun i => setting i && claimed demand unit.1 i) unit.2))

def referenceRow (reports : FiniteProbRecord (Route count)) (demand setting : Word count) :
    FiniteProbRecord (Observation count) :=
  (reports.product (fairSigns count)).map (referenceView demand setting)

private theorem xor_cancel (bit mask : Bool) : Bool.xor (Bool.xor bit mask) mask = bit := by
  cases bit <;> cases mask <;> rfl

theorem referenceView_accepts (demand setting : Word count) (unit : Route count × Word count) :
    (referenceView demand setting unit).2.accepts demand setting (referenceView demand setting unit).1 = true := by
  obtain ⟨route, replies⟩ := unit
  cases route with
  | none =>
    apply List.all_eq_true.mpr
    intro i _
    change (replies i == Bool.xor (Bool.xor (replies i) (setting i && demand i)) (setting i && demand i)) = true
    rw [xor_cancel, beq_self_eq_true]
  | some i =>
    change (replies i == Bool.xor (flipWord (fun j => setting j && claimed demand (some i) j) replies i)
      (setting i && !demand i)) = true
    simp only [flipWord, claimed, if_true, xor_cancel, beq_self_eq_true]

theorem referenceRow_zero (reports : FiniteProbRecord (Route count))
    (demand setting : Word count) :
    ((referenceRow reports demand setting).probVal
      (fun outcome => !(outcome.2.accepts demand setting outcome.1))).num = 0 := by
  let base := reports.product (fairSigns count)
  let rejects : Event (Observation count) := fun outcome => !(outcome.2.accepts demand setting outcome.1)
  have transferred := base.map_probVal (referenceView demand setting) rejects
  have empty := base.probVal_congr (fun unit => rejects (referenceView demand setting unit)) (fun _ => false)
    (fun unit => by simp only [rejects, referenceView_accepts, Bool.not_true])
  exact (QProb.equiv_num_zero_iff (QProb.equiv_trans transferred
    (QProb.equiv_trans empty (base.probVal_false)))).mpr rfl

theorem referenceRow_allMass (reports : FiniteProbRecord (Route count))
    (demand setting : Word count) :
    ((referenceRow reports demand setting).probVal (fun outcome => outcome.2.isAll)).Equiv
      (reports.probVal Option.isNone) := by
  let base := reports.product (fairSigns count)
  refine QProb.equiv_trans (base.map_probVal (referenceView demand setting) _) ?_
  have event_eq (unit : Route count × Word count) :
      (referenceView demand setting unit).2.isAll = (unit.1.isNone && topEvent unit.2) := by
    obtain ⟨route, replies⟩ := unit
    cases route <;> rfl
  refine QProb.equiv_trans (base.probVal_congr _ _ event_eq) ?_
  exact QProb.equiv_trans (reports.product_probVal (fairSigns count) Option.isNone topEvent)
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (fairSigns count).normalization) (QProb.mul_one _))

/-- If the complete row at every setting fits the reference table,
its advertised all-report probability constrains the response rates.
No positive-mass assumption is imposed on the reports themselves. -/
theorem fittedProduct {Value : Fin count → Type u}
    (factors : (i : Fin count) → FiniteProbRecord (Value i))
    (privateNoise : FiniteProbRecord Noise)
    (response : (i : Fin count) → Value i → Bool → Bool)
    (report : (FiniteProduct.Assignment count Value × Noise) → Report count)
    (reports : FiniteProbRecord (Route count)) (demand : Word count)
    (fit : let panel := independentPanel factors privateNoise response report
      ∀ setting event, (panel.prior.probVal (fun unit => event (panel.observe setting unit))).Equiv
        ((referenceRow reports demand setting).probVal event)) :
    (reports.probVal Option.isNone).Equiv
      (FiniteProduct.qProduct count (fun i => (factors i).probVal
        (fun value => passes (demand i) (response i value)))) := by
  let panel := independentPanel factors privateNoise response report
  have zero (setting : Word count) : (panel.prior.probVal (fun unit =>
      !((panel.report unit).accepts demand setting (panel.observe setting unit).1))).num = 0 :=
    (QProb.equiv_num_zero_iff (fit setting (fun outcome => !(outcome.2.accepts demand setting outcome.1)))).mpr
      (referenceRow_zero reports demand setting)
  let setting : Word count := fun _ => false
  have agrees := QProb.equiv_trans (fit setting (fun outcome => outcome.2.isAll))
    (referenceRow_allMass reports demand setting)
  exact QProb.equiv_trans (QProb.equiv_symm agrees)
    (independentPanel_reportMass_eq_product factors privateNoise response report demand zero)

/-- The fair signs are sampled independently of both routing and the
parities themselves. This builds the response rows and report together. -/
def allocatedPanel (routing : FiniteProbRecord (Word count × Route count)) :
    Panel ((Word count × Route count) × Word count) count where
  prior := routing.product (fairSigns count)
  response := fun unit i setting => Bool.xor (unit.2 i) (setting && unit.1.1 i)
  report := fun unit => describe unit.1.2 unit.2

private theorem view_after_flip {routing : FiniteProbRecord (Word count × Route count)} (demand setting parity signs : Word count) (route : Route count)
    (honest : route.Honest demand parity) :
    (allocatedPanel routing).observe setting ((parity, route), signs) =
      referenceView demand setting (route, flipWord (fun i => setting i && parity i) signs) := by
  have restored (i : Fin count) (agrees : parity i = claimed demand route i) :
      flipWord (fun j => setting j && claimed demand route j)
        (flipWord (fun j => setting j && parity j) signs) i = signs i := by
    simp only [flipWord, ← agrees, xor_cancel]
  apply Prod.ext
  · rfl
  change describe route signs =
    describe route (flipWord (fun i => setting i && claimed demand route i)
      (flipWord (fun i => setting i && parity i) signs))
  cases route with
  | none =>
    apply congrArg Report.all
    funext i
    exact (restored i (honest i)).symm
  | some i =>
    apply congrArg (Report.failure i)
    apply Eq.symm
    apply restored
    simpa only [Route.Honest, claimed, if_true] using honest

/-- Execute a finite routing allocation and remove its independent
sign flip at each positive-mass atom. -/
private theorem replay_by_signs (routing : FiniteProbRecord (Word count × Route count))
    (setting : Word count)
    (observe : (Word count × Route count) × Word count → Observation count)
    (target : Route count × Word count → Observation count)
    (same : ∀ atom ∈ routing.atoms, 0 < atom.2 → ∀ signs,
      observe (atom.1, signs) = target (atom.1.2, flipWord (fun i => setting i && atom.1.1 i) signs))
    (event : Event (Observation count)) :
    ((routing.product (fairSigns count)).probVal (fun unit => event (observe unit))).Equiv
      ((((routing.map Prod.snd).product (fairSigns count)).map target).probVal event) := by
  let signs := fairSigns count
  have sameMass (atom : (Word count × Route count) × Nat) (listed : atom ∈ routing.atoms) :
      atom.2 * eventMass signs.atoms (fun sign => event (observe (atom.1, sign))) =
        atom.2 * eventMass signs.atoms (fun reply => event (target (atom.1.2, reply))) := by
    by_cases zero : atom.2 = 0
    · simp [zero]
    have lawful := same atom listed (Nat.pos_of_ne_zero zero)
    have flip := fairSigns_flip (fun i => setting i && atom.1.1 i)
      (fun reply => event (target (atom.1.2, reply)))
    apply congrArg (atom.2 * ·)
    apply Nat.eq_of_mul_eq_mul_right signs.den_pos
    exact (QProb.equiv_trans (signs.probVal_congr _ _ (fun sign => congrArg event (lawful sign))) flip)
  refine QProb.equiv_trans ?_ (QProb.equiv_symm
    (((routing.map Prod.snd).product signs).map_probVal target event))
  change QProb.Equiv ((routing.product signs).probVal _)
    (((routing.map Prod.snd).product signs).probVal (fun pair => event (target pair)))
  unfold QProb.Equiv
  simp only [probVal, product, map, eventMass_weightedCartesian_bind, List.map_map, Function.comp_def]
  apply congrArg (· * (routing.den * signs.den))
  apply congrArg List.sum
  exact List.map_congr_left sameMass

/-- Replay the full observed law, even when choosing among the allowed
failure labels depends on the entire hidden parity pattern. -/
theorem allocatedPanel_replay (routing : FiniteProbRecord (Word count × Route count))
    (demand : Word count)
    (honest : ∀ atom ∈ routing.atoms, 0 < atom.2 → atom.1.2.Honest demand atom.1.1)
    (setting : Word count) (event : Event (Observation count)) :
    ((allocatedPanel routing).prior.probVal (fun unit => event ((allocatedPanel routing).observe setting unit))).Equiv
      ((referenceRow (routing.map Prod.snd) demand setting).probVal event) :=
  replay_by_signs routing setting ((allocatedPanel routing).observe setting) (referenceView demand setting)
    (fun atom listed positive signs =>
      view_after_flip demand setting atom.1.1 signs atom.1.2 (honest atom listed positive)) event

/-- An arithmetic test can mention just some response coordinates. An
all-pass report fills every unmeasured sign field with false, so it
does not reveal a response pattern on those coordinates. -/
def describeOn (active : Word count) (route : Route count) (signs : Word count) : Report count :=
  match route with
  | none => .all (fun i => active i && signs i)
  | some i => .failure i (signs i)

def referenceViewOn (active demand setting : Word count) (unit : Route count × Word count) : Observation count :=
  (unit.2, describeOn active unit.1 (flipWord (fun i => setting i && claimed demand unit.1 i) unit.2))

def referenceRowOn (reports : FiniteProbRecord (Route count)) (active demand setting : Word count) :
    FiniteProbRecord (Observation count) :=
  (reports.product (fairSigns count)).map (referenceViewOn active demand setting)

/-- The selected coordinates are authoritative for which failure labels
the reference law may give positive mass. -/
def Route.admitted (active : Word count) : Route count → Bool
  | none => true
  | some i => active i

theorem referenceViewOn_accepts (active demand setting : Word count) (unit : Route count × Word count) :
    (referenceViewOn active demand setting unit).2.acceptsOn active demand setting unit.2 =
      unit.1.admitted active := by
  obtain ⟨route, replies⟩ := unit
  cases route with
  | none =>
    apply List.all_eq_true.mpr
    intro i _
    cases enabled : active i <;>
      simp only [enabled, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.true_or, Bool.false_or,
        flipWord, claimed, xor_cancel, beq_self_eq_true]
  | some i =>
    simp only [referenceViewOn, Report.acceptsOn, Route.admitted, describeOn, flipWord, claimed,
      if_true, xor_cancel, beq_self_eq_true, Bool.and_true]

/-- Every observable test violation has zero mass when the report
distribution only uses labels allowed by that measurement. -/
theorem referenceRowOn_zero (reports : FiniteProbRecord (Route count))
    (active demand setting : Word count)
    (admitted : (reports.probVal (fun route => !route.admitted active)).num = 0) :
    ((referenceRowOn reports active demand setting).probVal
        (fun outcome => !(outcome.2.acceptsOn active demand setting outcome.1))).num = 0 := by
  let base := reports.product (fairSigns count)
  refine (QProb.equiv_num_zero_iff (base.map_probVal (referenceViewOn active demand setting) _)).mpr ?_
  have event_eq (unit : Route count × Word count) :
      (!((referenceViewOn active demand setting unit).2.acceptsOn active demand setting unit.2)) =
        (!unit.1.admitted active && topEvent unit.2) := by
    rw [referenceViewOn_accepts]
    exact (Bool.and_true _).symm
  have observed := base.probVal_congr _ _ event_eq
  have rectangular := reports.product_probVal (fairSigns count) (fun route => !route.admitted active) topEvent
  have product := QProb.equiv_trans observed rectangular
  apply (QProb.equiv_num_zero_iff product).mpr
  change (reports.probVal (fun route => !route.admitted active)).num * _ = 0
  rw [admitted, Nat.zero_mul]

/-- Erasing the signs recovers the whole advertised distribution of
report labels, even for an event that combines several labels. -/
theorem referenceRowOn_routeMass (reports : FiniteProbRecord (Route count))
    (active demand setting : Word count) (event : Event (Route count)) :
    ((referenceRowOn reports active demand setting).probVal (fun outcome => event outcome.2.route)).Equiv
      (reports.probVal event) := by
  let base := reports.product (fairSigns count)
  refine QProb.equiv_trans (base.map_probVal (referenceViewOn active demand setting) _) ?_
  have event_eq (unit : Route count × Word count) :
      event (referenceViewOn active demand setting unit).2.route = (event unit.1 && topEvent unit.2) := by
    obtain ⟨route, replies⟩ := unit
    cases route <;> exact (Bool.and_true _).symm
  refine QProb.equiv_trans (base.probVal_congr _ _ event_eq) ?_
  exact QProb.equiv_trans (reports.product_probVal (fairSigns count) event topEvent)
    (QProb.equiv_trans (QProb.mul_congr (QProb.equiv_refl _) (fairSigns count).normalization) (QProb.mul_one _))

theorem referenceRowOn_allMass (reports : FiniteProbRecord (Route count)) (active demand setting : Word count) :
    ((referenceRowOn reports active demand setting).probVal (fun outcome => outcome.2.isAll)).Equiv
      (reports.probVal Option.isNone) := by
  refine QProb.equiv_trans ((referenceRowOn reports active demand setting).probVal_congr _
    (fun outcome => outcome.2.route.isNone) (fun outcome => ?_)) ?_
  · obtain ⟨replies, report⟩ := outcome
    cases report <;> rfl
  · exact referenceRowOn_routeMass reports active demand setting Option.isNone

def routedView (active setting : Word count) (unit : (Word count × Route count) × Word count) : Observation count :=
  (flipWord (fun i => setting i && unit.1.1 i) unit.2, describeOn active unit.1.2 unit.2)

/-- The reference row retains all the observed replies, including those
at unmeasured coordinates. Only the public certificate omits their signs. -/
theorem routedView_replay (routing : FiniteProbRecord (Word count × Route count))
    (active demand setting : Word count)
    (honest : ∀ atom ∈ routing.atoms, 0 < atom.2 → atom.1.2.HonestOn active demand atom.1.1)
    (event : Event (Observation count)) :
    ((routing.product (fairSigns count)).probVal (fun unit => event (routedView active setting unit))).Equiv
      ((referenceRowOn (routing.map Prod.snd) active demand setting).probVal event) := by
  apply replay_by_signs routing setting _ _ _ event
  intro atom listed positive signs
  let route := atom.1.2
  let parity := atom.1.1
  have lawful : route.HonestOn active demand parity := honest atom listed positive
  have restored (i : Fin count) (agrees : parity i = claimed demand route i) :
      flipWord (fun j => setting j && claimed demand route j)
        (flipWord (fun j => setting j && parity j) signs) i = signs i := by
    simp only [flipWord, ← agrees, xor_cancel]
  apply Prod.ext
  · rfl
  change describeOn active route signs = describeOn active route
    (flipWord (fun j => setting j && claimed demand route j)
      (flipWord (fun j => setting j && parity j) signs))
  cases routeEq : route with
  | none =>
    rw [routeEq] at lawful restored
    apply congrArg Report.all
    funext i
    cases checked : active i
    · simp only [Bool.false_and]
    · have eq := restored i (lawful i checked)
      simp only [Bool.true_and, eq]
  | some i =>
    rw [routeEq] at lawful restored
    apply congrArg (Report.failure i)
    apply Eq.symm
    apply restored
    simpa only [claimed, if_true] using lawful.2

end Thesis.Causality.ResponseParityMeasurement
