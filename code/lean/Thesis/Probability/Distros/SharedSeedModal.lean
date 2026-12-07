import Thesis.Probability.Distros.SharedSeedRejection
import Thesis.Probability.Distros.SharedSeedJoint
import Thesis.Probability.FiniteRecordConsistencyBounds
import Thesis.Probability.FiniteRecordOverlap

/-!
For a fixed seed, choose each coordinate's more likely value. When a
single bit flip always leaves the acceptance set, the probability of
a local mismatch is bounded by the conditional rejection probability.
A finite union bound controls the entire word. Rejected modes can be
replaced by supplied accepted fallbacks, including fallbacks that
preserve an invariant bit across experiments. The resulting comparison
uses the original seed distribution and needs no conditioning at null
seed labels.
-/

namespace Thesis.Probability.Distros.SharedSeedAcceptance

open FiniteProbRecord FiniteProduct

local instance modalWordDecEq (n : Nat) : DecidableEq (Word n) :=
  assignmentDecidableEq n (fun _ => Bool) (fun _ => inferInstance)

/-- Ties choose true. The same marginal in two settings therefore gives
the same modal bit, including at a tie. -/
def modalBit (chance : QProb) : Bool := decide (chance.den - chance.num ≤ chance.num)

theorem modalBit_error (p : QProb) (bounded : QProb.LE p QProb.one) :
    QProb.Equiv ((bitLaw p bounded).pmf (!modalBit p)) (minorMass p) := by
  by_cases high : p.den - p.num ≤ p.num
  · have same : otherMass p = minorMass p := by
      simp only [otherMass, minorMass, Nat.min_eq_right high]
    simp only [modalBit, decide_eq_true high, Bool.not_true, ← same]
    exact bitLaw_pmf_false p bounded
  · have here : p.num ≤ p.den - p.num := by omega
    have same : p = minorMass p := by
      cases p
      simp only [minorMass, Nat.min_eq_left here]
    simp only [modalBit, decide_eq_false high, Bool.not_false]
    rw [← same]
    exact bitLaw_pmf_true p bounded

def Protocol.modalWord [DecidableEq Z] (model : Protocol Z n) (z : Z) : Word n :=
  fun i => modalBit (model.chance z i)

private theorem probVal_union_le (record : FiniteProbRecord A) (first second : Event A) :
    QProb.LE (record.probVal (union first second))
      (QProb.add (record.probVal first) (record.probVal second)) := by
  let c := eventMass record.atoms (union first second)
  let a := eventMass record.atoms first
  let b := eventMass record.atoms second
  have split := eventMass_union_add_inter record.atoms first second
  have count : c ≤ a + b := by
    change c + eventMass record.atoms (inter first second) = a + b at split
    omega
  refine QProb.le_congr (QProb.equiv_refl _) (QProb.equiv_symm
    (QProb.add_mk_same_den record.den record.den_pos a b)) ?_
  exact QProb.le_of_same_den rfl count

private theorem scale_succ_equiv (p : QProb) (k : Nat) :
    QProb.Equiv (QProb.add p (QProb.scale k p)) (QProb.scale (k + 1) p) := by
  refine QProb.equiv_trans (QProb.add_mk_same_den p.den p.den_pos p.num (k * p.num)) ?_
  simp only [QProb.Equiv, QProb.scale, Nat.succ_mul, Nat.add_comm]

private theorem probVal_unionList_map_le (record : FiniteProbRecord W) (events : A → Event W)
    (indices : List A) (bound : QProb)
    (individually : ∀ i ∈ indices, QProb.LE (record.probVal (events i)) bound) :
    QProb.LE (record.probVal (unionList (indices.map events))) (QProb.scale indices.length bound) := by
  induction indices with
  | nil =>
      apply QProb.le_congr (QProb.equiv_symm record.probVal_false) (QProb.equiv_refl _)
      exact QProb.zero_le _
  | cons i rest ih =>
      refine QProb.le_trans (probVal_union_le record (events i) (unionList (rest.map events))) ?_
      refine QProb.le_congr (QProb.equiv_refl _) (scale_succ_equiv bound rest.length) ?_
      exact QProb.add_le_add (individually i (List.mem_cons_self ..))
        (ih (fun j present => individually j (List.mem_cons_of_mem _ present)))

private theorem unionList_map_false (events : A → Event W) (values : List A) (w : W) :
    unionList (values.map events) w = false ↔ ∀ a ∈ values, events a w = false := by
  induction values with
  | nil => simp only [List.map_nil, unionList, bottomEvent, List.not_mem_nil, false_implies, implies_true]
  | cons a rest ih =>
      change (events a w || unionList (rest.map events) w) = false ↔ _
      rw [Bool.or_eq_false_iff, ih]
      constructor
      · intro ⟨here, later⟩ x listed
        rcases List.mem_cons.mp listed with rfl | inRest
        · exact here
        · exact later x inRest
      · intro all
        exact ⟨all a (List.mem_cons_self ..), fun x listed => all x (List.mem_cons_of_mem _ listed)⟩

private theorem modalCoordinate_error [DecidableEq Z] (model : Protocol Z n) (z : Z) (i : Fin n) :
    QProb.Equiv ((model.component z).probVal (fun word => decide (word i ≠ model.modalWord z i)))
      (minorMass (model.chance z i)) := by
  let event : Event Bool := singletonEvent (!model.modalWord z i)
  have different (word : Word n) : decide (word i ≠ model.modalWord z i) = event (word i) := by
    cases actual : word i <;> cases mode : model.modalWord z i <;>
      simp only [event, singletonEvent, mode, Bool.not_true, Bool.not_false] <;> decide
  refine QProb.equiv_trans ((model.component z).probVal_congr _ _ different) ?_
  have coordinate := record_coordinate_probVal n Bool
    (fun j => QProb.bernoulliRecord (model.chance z j) (model.bounded z j)) i event
  exact QProb.equiv_trans coordinate (modalBit_error _ (model.bounded z i))

/-- The probability of a proposal differing from its component mode is
at most the number of coordinates times the component's rejection rate. -/
theorem Protocol.modalWord_error_le [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n))
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false) :
    QProb.LE ((model.component z).probVal (fun word => decide (word ≠ model.modalWord z)))
      (QProb.scale n ((model.component z).probVal (fun word => !accept word))) := by
  let tests : Fin n → Event (Word n) := fun i word => decide (word i ≠ model.modalWord z i)
  have same : unionList ((List.finRange n).map tests) =
      fun word => decide (word ≠ model.modalWord z) := by
    funext word
    have yes : unionList ((List.finRange n).map tests) word = false ↔
        decide (word ≠ model.modalWord z) = false := by
      simp only [unionList_map_false, List.mem_finRange, true_implies, tests, decide_eq_false_iff_not]
      constructor
      · intro pointwise different
        exact different (funext fun i => Decidable.byContradiction (pointwise i))
      · intro notDifferent i unlike
        exact notDifferent (fun equal => unlike (congrFun equal i))
    cases left : unionList ((List.finRange n).map tests) word <;>
      cases right : decide (word ≠ model.modalWord z) <;> simp only [left, right] at yes ⊢
    · exact Bool.noConfusion (yes.mp True.intro)
    · exact Bool.noConfusion (yes.mpr True.intro)
  have bound := probVal_unionList_map_le (model.component z) tests (List.finRange n)
    ((model.component z).probVal (fun word => !accept word)) (fun i _ =>
      QProb.le_congr (QProb.equiv_symm (modalCoordinate_error model z i)) (QProb.equiv_refl _)
        (model.minor_le_excluded_flip_rejection z i accept (separated i)))
  rw [same, List.length_finRange] at bound
  exact bound

/-- Replace rejected modes by the supplied accepted readout. The fallback
may encode an invariant coordinate shared by several settings. -/
def Protocol.acceptedMode [DecidableEq Z] (model : Protocol Z n)
    (accept : Event (Word n)) (fallback : Z → Word n) (z : Z) : Word n :=
  if accept (model.modalWord z) then model.modalWord z else fallback z

theorem Protocol.acceptedMode_accepted [DecidableEq Z] (model : Protocol Z n)
    (accept : Event (Word n)) (fallback : Z → Word n)
    (live : ∀ z, accept (fallback z) = true) (z : Z) :
    accept (model.acceptedMode accept fallback z) = true := by
  cases h : accept (model.modalWord z)
  · simpa only [Protocol.acceptedMode, h, Bool.false_eq_true, if_false] using live z
  · simp only [Protocol.acceptedMode, h, if_true]

/-- If the mode is rejected, the mode itself contributes to rejection
and the union bound covers its complement. In that case the bound is at
least one, so even a fallback with zero proposal mass is allowed. -/
theorem Protocol.acceptedMode_error_le [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n)) (fallback : Z → Word n)
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false) :
    QProb.LE ((model.component z).probVal
        (fun word => decide (word ≠ model.acceptedMode accept fallback z)))
      (QProb.scale (n + 1) ((model.component z).probVal (fun word => !accept word))) := by
  let law := model.component z
  let reject := law.probVal (fun word => !accept word)
  let mode := model.modalWord z
  let miss : Event (Word n) := fun word => decide (word ≠ mode)
  have missed := model.modalWord_error_le z accept separated
  cases h : accept mode
  · have includes : QProb.LE (law.probVal (singletonEvent mode)) reject := by
      apply law.probVal_mono
      intro word has
      change decide (word = mode) = true at has
      rw [of_decide_eq_true has, h]
      rfl
    have complement : (fun word => !(singletonEvent mode word)) = miss := by
      funext word
      apply Bool.eq_iff_iff.mpr
      simp only [singletonEvent, Bool.not_eq_true', decide_eq_false_iff_not, miss, decide_eq_true_eq]
    have partition := (⟨law⟩ : Distro (Word n)).probVal_complement_balance (singletonEvent mode)
    rw [complement] at partition
    have total := QProb.le_congr partition (scale_succ_equiv reject n)
      (QProb.add_le_add includes missed)
    exact QProb.le_trans (law.probVal_le_one _) total
  · have same : model.acceptedMode accept fallback z = mode := by
      change (if accept mode then mode else fallback z) = mode
      simp only [h, if_true]
    rw [same]
    apply QProb.le_trans missed
    exact QProb.le_of_same_den rfl (Nat.mul_le_mul_right _ (Nat.le_succ n))

/-- The probability of disagreement between the proposal and the chosen
accepted seed readout, measured on the genuine joint seed-output record. -/
theorem Protocol.tagged_acceptedMode_error_le [DecidableEq Z] (model : Protocol Z n)
    (accept : Event (Word n)) (fallback : Z → Word n)
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false) :
    QProb.LE (model.tagged.probVal
        (fun pair => decide (pair.2 ≠ model.acceptedMode accept fallback pair.1)))
      (QProb.scale (n + 1) (model.proposal.probVal (fun word => !accept word))) := by
  let miss : Event (Z × Word n) := fun pair =>
    decide (pair.2 ≠ model.acceptedMode accept fallback pair.1)
  let rejected := fun z => (model.component z).probVal (fun word => !accept word)
  let raw := fun z => QProb.mul (model.seed.pmf z) (rejected z)
  have pointwise (z : Z) :
      QProb.LE (QProb.mul (model.seed.pmf z) ((model.component z).probVal (fun word => miss (z, word))))
        (QProb.scale (n + 1) (raw z)) := by
    refine QProb.le_congr (QProb.equiv_refl _) ?_
      (QProb.mul_le_mul (QProb.le_refl (model.seed.pmf z))
        (model.acceptedMode_error_le z accept fallback separated))
    simp only [QProb.Equiv, QProb.mul, QProb.scale, raw]
    ac_rfl
  have lifted := QProb.listSum_map_mono model.grid.cells _ _ (fun z _ => pointwise z)
  have summed := QProb.listSum_scale (model.grid.cells.map raw) (n + 1)
  rw [List.map_map] at summed
  exact QProb.le_congr (QProb.equiv_symm (model.tagged_event miss))
    (QProb.equiv_trans summed (QProb.scale_congr _ (QProb.equiv_symm
      (model.proposal_event (fun word => !accept word))))) lifted

/-- Every event has approximately the same mass under the original
proposal and under the seed's accepted modal readout. Both comparisons
pay the same disagreement probability and work for arbitrary fallback
maps. Combined with support-aware entropy grouping, this bound allows
the modal readout to serve as a lower bound on the seed's cost. -/
theorem Protocol.acceptedMode_event_bounds [DecidableEq Z] (model : Protocol Z n)
    (accept : Event (Word n)) (fallback : Z → Word n)
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false)
    (event : Event (Word n)) :
    let readout := model.seed.record.map (model.acceptedMode accept fallback)
    let error := QProb.scale (n + 1) (model.proposal.probVal (fun word => !accept word))
    QProb.LE (model.proposal.probVal event) (QProb.add (readout.probVal event) error) ∧
      QProb.LE (readout.probVal event) (QProb.add (model.proposal.probVal event) error) := by
  let modal := model.acceptedMode accept fallback
  let readout := model.seed.record.map modal
  let output : Event (Z × Word n) := fun pair => event pair.2
  let predicted : Event (Z × Word n) := fun pair => event (modal pair.1)
  let bad : Event (Z × Word n) := fun pair => decide (pair.2 ≠ modal pair.1)
  have equal (pair : Z × Word n) (good : bad pair = false) : output pair = predicted pair := by
    have same : pair.2 = modal pair.1 := Decidable.byContradiction (decide_eq_false_iff_not.mp good)
    exact congrArg event same
  have bounds := model.tagged.probVal_agree_except_bounds output predicted bad equal
  have proposalLaw := model.tagged_output event
  have predictorLaw := QProb.equiv_trans (model.tagged_seed_marginal (fun z => event (modal z)))
    (QProb.equiv_symm (model.seed.record.map_probVal modal event))
  have errorBound := model.tagged_acceptedMode_error_le accept fallback separated
  exact ⟨QProb.le_trans (QProb.le_congr proposalLaw
      (QProb.add_congr predictorLaw (QProb.equiv_refl _)) bounds.1)
      (QProb.add_le_add (QProb.le_refl _) errorBound),
    QProb.le_trans (QProb.le_congr predictorLaw
      (QProb.add_congr proposalLaw (QProb.equiv_refl _)) bounds.2)
      (QProb.add_le_add (QProb.le_refl _) errorBound)⟩

/-- Every event on the conditioned output differs from the accepted
modal readout by at most `(n + 2)` times the rejection rate. The
additional unit of rejection accounts for conditioning and remains
valid for any supported accepted law, uniform or otherwise. -/
theorem Protocol.conditioned_acceptedMode_event_bounds [DecidableEq Z] (model : Protocol Z n)
    (accept : Event (Word n)) (fallback : Z → Word n)
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false)
    (positive : model.proposal.EventPositive accept) (event : Event (Word n)) :
    let readout := model.seed.record.map (model.acceptedMode accept fallback)
    let target := model.proposal.conditionOn accept positive
    let error := QProb.scale (n + 2) (model.proposal.probVal (complement accept))
    QProb.LE (target.probVal event) (QProb.add (readout.probVal event) error) ∧
      QProb.LE (readout.probVal event) (QProb.add (target.probVal event) error) := by
  let reject := model.proposal.probVal (complement accept)
  let coupling := QProb.scale (n + 1) reject
  let total := QProb.scale (n + 2) reject
  have modal := model.acceptedMode_event_bounds accept fallback separated event
  have conditioned := model.proposal.probVal_conditionOn_event_bounds accept event positive
  have combine (p : QProb) : QProb.Equiv (QProb.add (QProb.add p coupling) reject) (QProb.add p total) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _)
      (QProb.add_congr (QProb.equiv_refl _) (QProb.equiv_trans (QProb.add_comm _ _) (scale_succ_equiv reject (n + 1))))
  have combine' (p : QProb) : QProb.Equiv (QProb.add (QProb.add p reject) coupling) (QProb.add p total) :=
    QProb.equiv_trans (QProb.add_assoc _ _ _)
      (QProb.add_congr (QProb.equiv_refl _) (scale_succ_equiv reject (n + 1)))
  exact ⟨QProb.le_trans conditioned.2 (QProb.le_congr (QProb.equiv_refl _) (combine _)
      (QProb.add_le_add modal.1 (QProb.le_refl _))),
    QProb.le_trans modal.2 (QProb.le_congr (QProb.equiv_refl _) (combine' _)
      (QProb.add_le_add conditioned.1 (QProb.le_refl _)))⟩

end Thesis.Probability.Distros.SharedSeedAcceptance
