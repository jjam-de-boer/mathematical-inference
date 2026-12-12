import Thesis.Probability.IndependentConditioning
import Thesis.Probability.FiniteProductResponse
import Thesis.Probability.FiniteEnumerationBounds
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

/-- The sum of two event masses bounds their union, with or without overlap. -/
theorem probVal_union_le (record : FiniteProbRecord A) (first second : Event A) :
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

/-- A finite union has mass at most the number of terms times any
common upper bound on the individual masses. -/
theorem probVal_unionList_map_le (record : FiniteProbRecord W) (events : A → Event W)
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

/-- Membership fails for a finite union exactly when every test fails. -/
theorem unionList_map_false (events : A → Event W) (values : List A) (w : W) :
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

/-- A mismatch at one coordinate has exactly its Bernoulli minor mass. -/
theorem modalCoordinate_error [DecidableEq Z] (model : Protocol Z n) (z : Z) (i : Fin n) :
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

/-- A rejected modal word is itself part of the rejection event. The
complement is controlled by the coordinate union bound, so a rejected
mode requires at least (1/(n+1)) conditional rejection. -/
theorem Protocol.one_le_reject_of_mode_reject [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n))
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false)
    (rejected : accept (model.modalWord z) = false) :
    QProb.LE QProb.one (QProb.scale (n + 1) ((model.component z).probVal (fun word => !accept word))) := by
  let law := model.component z
  let reject := law.probVal (fun word => !accept word)
  let mode := model.modalWord z
  let miss : Event (Word n) := fun word => decide (word ≠ mode)
  have includes : QProb.LE (law.probVal (singletonEvent mode)) reject := by
    apply law.probVal_mono
    intro word has
    change decide (word = mode) = true at has
    rw [of_decide_eq_true has, rejected]
    rfl
  have complement : (fun word => !(singletonEvent mode word)) = miss := by
    funext word
    apply Bool.eq_iff_iff.mpr
    simp only [singletonEvent, Bool.not_eq_true', decide_eq_false_iff_not, miss, decide_eq_true_eq]
  have partition := (⟨law⟩ : Distro (Word n)).probVal_complement_balance (singletonEvent mode)
  rw [complement] at partition
  exact QProb.le_congr partition (scale_succ_equiv reject n)
    (QProb.add_le_add includes (model.modalWord_error_le z accept separated))

/-- If the mode is rejected, the bound is at least one, so even a
fallback with zero proposal mass is allowed. -/
theorem Protocol.acceptedMode_error_le [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n)) (fallback : Z → Word n)
    (separated : ∀ i word, accept word = true → accept (flipAt i word) = false) :
    QProb.LE ((model.component z).probVal
        (fun word => decide (word ≠ model.acceptedMode accept fallback z)))
      (QProb.scale (n + 1) ((model.component z).probVal (fun word => !accept word))) := by
  cases h : accept (model.modalWord z)
  · exact QProb.le_trans ((model.component z).probVal_le_one _)
      (model.one_le_reject_of_mode_reject z accept separated h)
  · have same : model.acceptedMode accept fallback z = model.modalWord z := by
      simp only [Protocol.acceptedMode, h, if_true]
    rw [same]
    apply QProb.le_trans (model.modalWord_error_le z accept separated)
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

/-- Distinct coordinates of an independent product have the product of
their marginal event masses. The other coordinates are unrestricted. -/
private theorem record_two_coordinates (recordAt : Fin n → FiniteProbRecord Bool)
    (i j : Fin n) (different : i ≠ j) (left right : Event Bool) :
    QProb.Equiv ((record n (fun _ => Bool) recordAt).probVal (fun w => left (w i) && right (w j)))
      (QProb.mul ((recordAt i).probVal left) ((recordAt j).probVal right)) := by
  let E := fun k : Fin n => fun b => if k = i then left b else true
  let F := fun k : Fin n => fun b => if k = j then right b else true
  let R := record n (fun _ => Bool) recordAt
  have equality : (fun w : Word n => left (w i) && right (w j)) =
      rectangularEvent n (fun _ => Bool) (fun k b => E k b && F k b) := by
    rw [← rectangularEvent_inter]
    funext w
    rw [rectangularEvent_singleton n Bool i left w, rectangularEvent_singleton n Bool j right w]
  rw [equality]
  refine QProb.equiv_trans (record_rectangular_probVal n (fun _ => Bool) recordAt _) ?_
  have split (k : Fin n) : QProb.Equiv ((recordAt k).probVal (fun b => E k b && F k b))
      (QProb.mul (if k = i then (recordAt i).probVal left else QProb.one)
        (if k = j then (recordAt j).probVal right else QProb.one)) := by
    by_cases atI : k = i
    · subst k
      simp only [E, F, if_pos rfl, if_neg different, Bool.and_true]
      exact QProb.equiv_symm (QProb.mul_one _)
    · by_cases atJ : k = j
      · subst k
        simp only [E, F, if_pos rfl, if_neg atI, Bool.true_and]
        exact QProb.equiv_trans (QProb.equiv_refl _) (QProb.equiv_symm (QProb.one_mul _))
      · simpa only [E, F, if_neg atI, if_neg atJ, Bool.and_self, topEvent] using
          QProb.equiv_trans (recordAt k).normalization (QProb.equiv_symm (QProb.mul_one QProb.one))
  refine QProb.equiv_trans (qProduct_congr n split) ?_
  refine QProb.equiv_trans (qProduct_pointwise_mul n _ _) ?_
  exact QProb.mul_congr (qProduct_singleton n i _) (qProduct_singleton n j _)

/-- An outcome other than the center and its individual bit flips
must have mismatches at two distinct coordinates. -/
theorem requires_two_errors (first second : Word n) (different : second ≠ first)
    (excluded : ∀ i, second ≠ flipAt i first) :
    ∃ i j : Fin n, i ≠ j ∧ second i ≠ first i ∧ second j ≠ first j := by
  have mismatch : ∃ i, second i ≠ first i := by
    by_cases found : ∃ i, second i ≠ first i
    · exact found
    · exact False.elim (different (funext (fun i => Decidable.byContradiction (fun h => found ⟨i, h⟩))))
  obtain ⟨i, here⟩ := mismatch
  by_cases other : ∃ j, i ≠ j ∧ second j ≠ first j
  · obtain ⟨j, distinct, changed⟩ := other
    exact ⟨i, j, distinct, here, changed⟩
  · have equal : second = flipAt i first := by
      funext j
      by_cases position : j = i
      · subst j
        rw [flipAt_here]
        cases one : first i <;> cases two : second i <;> simp only [one, two, Bool.not_false, Bool.not_true] at here ⊢ <;>
          first | rfl | exact False.elim (here rfl)
      · rw [flipAt_else _ _ _ position]
        exact Decidable.byContradiction (fun changed => other ⟨j, Ne.symm position, changed⟩)
    exact False.elim (excluded i equal)

/-- Inside a separated acceptance set, different accepted words disagree
in two distinct coordinates. If all differences were confined to one
coordinate, the second word would be the rejected single flip. -/
theorem two_different (accept : Event (Word n))
    (separated : ∀ i w, accept w = true → accept (flipAt i w) = false)
    (first second : Word n) (a : accept first = true) (b : accept second = true)
    (different : second ≠ first) :
    ∃ i j : Fin n, i ≠ j ∧ second i ≠ first i ∧ second j ≠ first j := by
  apply requires_two_errors first second different
  intro i same
  rw [same, separated i first a] at b
  cases b

/-- A union bound for any event whose occurrence requires at least
two distinct mismatches from the component mode. Independence
gives the product of the two minor masses at each tested pair. -/
theorem Protocol.two_error_event_le_square [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n))
    (separated : ∀ i w, accept w = true → accept (flipAt i w) = false)
    (event : Event (Word n))
    (requires : ∀ word, event word = true →
      ∃ i j : Fin n, i ≠ j ∧ word i ≠ model.modalWord z i ∧ word j ≠ model.modalWord z j) :
    let reject := (model.component z).probVal (complement accept)
    QProb.LE ((model.component z).probVal event)
      (QProb.scale (n*n) (QProb.mul reject reject)) := by
  let R := model.component z
  let chosen := model.modalWord z
  let reject := R.probVal (complement accept)
  let pairs := (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (i,j)))
  let test : Fin n × Fin n → Event (Word n) := fun pair word =>
    decide (pair.1 ≠ pair.2) && (decide (word pair.1 ≠ chosen pair.1) && decide (word pair.2 ≠ chosen pair.2))
  have inclusion : QProb.LE (R.probVal event)
      (R.probVal (unionList (pairs.map test))) := by
    apply R.probVal_mono
    intro word kept
    obtain ⟨i, j, diff, first, second⟩ := requires word kept
    have located : (i,j) ∈ pairs := List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, List.mem_map_of_mem (List.mem_finRange j)⟩
    -- An explicitly selected true pair rules out the empty union event.
    cases all : unionList (pairs.map test) word
    · have impossible := (unionList_map_false test pairs word).mp all (i,j) located
      have yes : test (i,j) word = true :=
        Bool.and_eq_true_iff.mpr ⟨decide_eq_true diff,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true first, decide_eq_true second⟩⟩
      rw [yes] at impossible
      cases impossible
    · rfl
  have each (pair : Fin n × Fin n) (_ : pair ∈ pairs) :
      QProb.LE (R.probVal (test pair)) (QProb.mul reject reject) := by
    rcases pair with ⟨i,j⟩
    by_cases same : i = j
    · have empty : test (i,j) = fun _ => false := by
        funext word
        change (decide (i ≠ j) && _) = false
        rw [decide_eq_false (fun apart => apart same), Bool.false_and]
      rw [empty]
      exact QProb.le_congr (QProb.equiv_symm R.probVal_false) (QProb.equiv_refl _) (QProb.zero_le _)
    · have multiplied := record_two_coordinates
        (fun k => QProb.bernoulliRecord (model.chance z k) (model.bounded z k)) i j same
          (fun b => decide (b ≠ chosen i)) (fun b => decide (b ≠ chosen j))
      have left := record_coordinate_probVal n Bool
        (fun k => QProb.bernoulliRecord (model.chance z k) (model.bounded z k)) i
          (fun b => decide (b ≠ chosen i))
      have right := record_coordinate_probVal n Bool
        (fun k => QProb.bernoulliRecord (model.chance z k) (model.bounded z k)) j
          (fun b => decide (b ≠ chosen j))
      have minors := QProb.mul_congr
        (QProb.equiv_trans (QProb.equiv_symm left) (modalCoordinate_error model z i))
        (QProb.equiv_trans (QProb.equiv_symm right) (modalCoordinate_error model z j))
      have equal : QProb.Equiv (R.probVal (test (i,j)))
          (QProb.mul (minorMass (model.chance z i)) (minorMass (model.chance z j))) := by
        have event : test (i,j) = fun w => decide (w i ≠ chosen i) && decide (w j ≠ chosen j) := by
          funext word
          change (decide (i ≠ j) && _) = _
          rw [decide_eq_true same, Bool.true_and]
        rw [event]
        exact QProb.equiv_trans multiplied minors
      exact QProb.le_congr (QProb.equiv_symm equal) (QProb.equiv_refl _)
        (QProb.mul_le_mul (model.minor_le_excluded_flip_rejection z i accept (separated i))
          (model.minor_le_excluded_flip_rejection z j accept (separated j)))
  have bound := probVal_unionList_map_le R test pairs (QProb.mul reject reject) each
  have size : pairs.length = n * n := by
    unfold pairs
    rw [length_flatMap_of_length _ _ n (by intro i; rw [List.length_map, List.length_finRange]), List.length_finRange]
  rw [size] at bound
  exact QProb.le_trans inclusion bound

/-- If a seed's modal word is accepted, the conditional probability of
reaching any other accepted word is at most `n²` times its squared
conditional rejection rate. The estimate counts all pairs of distinct
mismatches and allows both deterministic factors and zero rejection. -/
theorem Protocol.modal_transfer_bound [DecidableEq Z] (model : Protocol Z n) (z : Z)
    (accept : Event (Word n))
    (separated : ∀ i w, accept w = true → accept (flipAt i w) = false)
    (accepted : accept (model.modalWord z) = true) :
    let reject := (model.component z).probVal (complement accept)
    QProb.LE ((model.component z).probVal (fun word => accept word && decide (word ≠ model.modalWord z)))
      (QProb.scale (n * n) (QProb.mul reject reject)) := by
  apply model.two_error_event_le_square z accept separated
  intro word kept
  exact two_different accept separated (model.modalWord z) word accepted (Bool.and_eq_true_iff.mp kept).1
    (of_decide_eq_true (Bool.and_eq_true_iff.mp kept).2)

end Thesis.Probability.Distros.SharedSeedAcceptance
