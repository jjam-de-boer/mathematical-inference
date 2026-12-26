import Thesis.CausalTransport.NativeBlockEquivalence
import Thesis.CausalTransport.ProtocolQuotient

/-!
The quotient groups catalogue entries by actual same-unit block laws.
The finite checker reads each block by a single pushforward of the unit
law. It neither creates adaptive policy trees nor assigns arbitrary
couplings to distinct fresh-only actions.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros FiniteProbRecord

variable {actions outcomes depth modelCount : Nat} {reuse : Fin actions → Bool}
variable {S : ObservedSignature}

def readBlock (order : List (Fin actions)) (unit : Responses actions outcomes) : Readings actions outcomes :=
  order.map (fun action => (action, unit action))

def blockLaw (source : Distro (Responses actions outcomes)) (order : List (Fin actions)) :
    Distro (Readings actions outcomes) :=
  source.map (readBlock order)

@[simp] theorem readBlock_order (order : List (Fin actions)) (unit : Responses actions outcomes) :
    (readBlock order unit).map Prod.fst = order := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
      change a :: (readBlock rest unit).map Prod.fst = a :: rest
      rw [ih]

private theorem readsAs_eq (unit : Responses actions outcomes) (readings : Readings actions outcomes) :
    readsAs readings unit = true ↔ readBlock (readings.map Prod.fst) unit = readings := by
  induction readings with
  | nil => simp [readsAs, readBlock]
  | cons r rest ih =>
      obtain ⟨a,y⟩ := r
      change ((unit a == y) && readsAs rest unit) = true ↔
        (a, unit a) :: readBlock (rest.map Prod.fst) unit = (a,y) :: rest
      simp only [Bool.and_eq_true, beq_iff_eq, ih, List.cons.injEq, Prod.mk.injEq, true_and]

theorem blockLaw_cell (source : Distro (Responses actions outcomes)) (order : List (Fin actions))
    (reading : Readings actions outcomes) (shape : reading.map Prod.fst = order) :
    QProb.Equiv ((blockLaw source order).pmf reading) (blockMass source reading) := by
  refine QProb.equiv_trans (source.map_probVal _ _) (source.record.probVal_congr _ _ ?_)
  intro unit
  apply Bool.eq_iff_iff.mpr
  rw [← shape]
  exact ⟨fun h => (readsAs_eq unit reading).mpr (of_decide_eq_true h),
    fun h => decide_eq_true ((readsAs_eq unit reading).mp h)⟩

private theorem blockLaw_cell_zero (source : Distro (Responses actions outcomes)) (order : List (Fin actions))
    (reading : Readings actions outcomes) (shape : reading.map Prod.fst ≠ order) :
    QProb.Equiv ((blockLaw source order).pmf reading) QProb.zero := by
  refine QProb.equiv_trans (source.map_probVal _ _)
    (QProb.equiv_trans (source.record.probVal_congr _ (fun _ => false) ?_) source.record.probVal_false)
  intro unit
  have mismatch : readBlock order unit ≠ reading := by
    intro same
    have tags := congrArg (List.map Prod.fst) same
    exact shape (tags.symm.trans (readBlock_order order unit))
  exact decide_eq_false mismatch

theorem blockLaw_same_of_agreement {left right : Distro (Responses actions outcomes)}
    (same : BlockAgreement reuse depth left right) (order : List (Fin actions))
    (length : order.length ≤ depth) (legal : ∀ a ∈ order.drop 1, reuse a = true) :
    (blockLaw left order).SameLaw (blockLaw right order) := by
  apply Distro.sameLaw_of_pmf
  intro reading
  by_cases shape : reading.map Prod.fst = order
  · have size : reading.length ≤ depth := by
      have := congrArg List.length shape
      simp only [List.length_map] at this
      omega
    have allowed : BlockLegal reuse reading := by
      intro r listed
      apply legal r.1
      rw [← shape, ← List.map_drop]
      exact List.mem_map_of_mem listed
    exact QProb.equiv_trans (blockLaw_cell left order reading shape)
      (QProb.equiv_trans (same reading size allowed) (QProb.equiv_symm (blockLaw_cell right order reading shape)))
  · exact QProb.equiv_trans (blockLaw_cell_zero left order reading shape)
      (QProb.equiv_symm (blockLaw_cell_zero right order reading shape))

private def ordersUpTo (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap (fun a => (ordersUpTo alphabet n).map (List.cons a))

private theorem mem_ordersUpTo {alphabet : List A} (complete : ∀ a, a ∈ alphabet) (depth : Nat) (order : List A) :
    order ∈ ordersUpTo alphabet depth ↔ order.length ≤ depth := by
  induction depth generalizing order with
  | zero =>
      cases order <;> simp [ordersUpTo]
  | succ n ih =>
      cases order with
      | nil => simp [ordersUpTo]
      | cons a tail =>
          simp only [ordersUpTo, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨b, _, rest, listed, eq⟩
            obtain ⟨rfl,rfl⟩ := List.cons.inj eq
            exact Nat.succ_le_succ ((ih _).mp listed)
          · intro fits
            exact ⟨a, complete a, tail, (ih _).mpr (Nat.le_of_succ_le_succ fits), rfl⟩

/-- All legal block orders through the horizon. Empty blocks are
included for normalization. Repetitions are legal and keep their positions. -/
def blockOrders (reuse : Fin actions → Bool) (depth : Nat) : List (List (Fin actions)) :=
  (ordersUpTo (List.finRange actions) depth).filter fun order => (order.drop 1).all reuse

theorem mem_blockOrders (order : List (Fin actions)) :
    order ∈ blockOrders reuse depth ↔ order.length ≤ depth ∧ ∀ a ∈ order.drop 1, reuse a = true := by
  rw [blockOrders, List.mem_filter, mem_ordersUpTo List.mem_finRange, List.all_eq_true]

theorem blockAgreement_iff_laws {left right : Distro (Responses actions outcomes)} :
    BlockAgreement reuse depth left right ↔
      ∀ order ∈ blockOrders reuse depth, (blockLaw left order).SameLaw (blockLaw right order) := by
  constructor
  · intro same order listed
    have good := (mem_blockOrders _).mp listed
    exact blockLaw_same_of_agreement same order good.1 good.2
  · intro same reading length permitted
    let order := reading.map Prod.fst
    have fits : order ∈ blockOrders reuse depth := by
      apply (mem_blockOrders _).mpr
      refine ⟨by simpa only [order, List.length_map] using length, ?_⟩
      intro a included
      change a ∈ (reading.map Prod.fst).drop 1 at included
      rw [← List.map_drop] at included
      obtain ⟨r, listed, rfl⟩ := List.mem_map.mp included
      exact permitted r listed
    exact QProb.equiv_trans (QProb.equiv_symm (blockLaw_cell left order reading rfl))
      (QProb.equiv_trans (same order fits (singletonEvent reading)) (blockLaw_cell right order reading rfl))

/-- The longest necessary block reads one initial setting and every
setting available for reuse. Every legal ordered block with that first
action is a projection, possibly repeating coordinates. -/
def maximalBlock (reuse : Fin actions → Bool) (first : Fin actions) : List (Fin actions) :=
  first :: (List.finRange actions).filter reuse

theorem maximalBlock_legal (first : Fin actions) : maximalBlock reuse first ∈ blockOrders reuse (actions + 1) := by
  refine (mem_blockOrders _).mpr ⟨?_, ?_⟩
  · exact Nat.succ_le_succ (by
      simpa only [List.length_finRange] using List.length_filter_le reuse (List.finRange actions))
  · intro a present
    exact (List.mem_filter.mp present).2

private theorem readBlock_contains (order : List (Fin actions)) (unit : Responses actions outcomes)
    (r : Fin actions × Fin outcomes) (listed : r.1 ∈ order) :
    r ∈ readBlock order unit ↔ unit r.1 = r.2 := by
  constructor
  · intro member
    obtain ⟨a, _, eq⟩ := List.mem_map.mp member
    obtain ⟨first, second⟩ := Prod.ext_iff.mp eq
    exact (congrArg unit first).symm.trans second
  · intro value
    exact List.mem_map.mpr ⟨r.1, listed, Prod.ext rfl value⟩

private theorem blockMass_observable (source : Distro (Responses actions outcomes))
    (order : List (Fin actions)) (reading : Readings actions outcomes)
    (includes : ∀ r ∈ reading, r.1 ∈ order) :
    QProb.Equiv ((blockLaw source order).record.probVal
      (fun data => reading.all fun r => decide (r ∈ data))) (blockMass source reading) := by
  refine QProb.equiv_trans (source.map_probVal _ _) (source.record.probVal_congr _ _ ?_)
  intro unit
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq, readsAs, beq_iff_eq]
  exact ⟨fun inside r member => (readBlock_contains _ _ _ (includes r member)).mp (inside r member),
    fun inside r member => (readBlock_contains _ _ _ (includes r member)).mpr (inside r member)⟩

/-- Agreement at depth `actions+1` is enough at every depth. One can
equivalently compare just the maximal blocks indexed by first action. -/
theorem maximalBlocks_iff_allDepth {left right : Distro (Responses actions outcomes)} :
    (∀ a, (blockLaw left (maximalBlock reuse a)).SameLaw (blockLaw right (maximalBlock reuse a))) ↔
    ∀ horizon, BlockAgreement reuse horizon left right := by
  constructor
  · intro same horizon reading _ legal
    cases reading with
    | nil => exact QProb.equiv_trans left.normalization (QProb.equiv_symm right.normalization)
    | cons first tail =>
        let order := maximalBlock reuse first.1
        have includes (r) (present : r ∈ first :: tail) : r.1 ∈ order := by
          rcases List.mem_cons.mp present with rfl | later
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_finRange _, legal r later⟩)
        have law := same first.1 (fun data => (first :: tail).all fun r => decide (r ∈ data))
        exact QProb.equiv_trans (QProb.equiv_symm (blockMass_observable left order _ includes))
          (QProb.equiv_trans law (blockMass_observable right order _ includes))
  · intro all a
    exact (blockAgreement_iff_laws.mp (all (actions + 1))) _ (maximalBlock_legal a)

theorem blockAgreement_allDepth {left right : Distro (Responses actions outcomes)}
    (same : BlockAgreement reuse (actions + 1) left right) (horizon : Nat) :
    BlockAgreement reuse horizon left right :=
  maximalBlocks_iff_allDepth.mp (fun a => (blockAgreement_iff_laws.mp same) _ (maximalBlock_legal a)) horizon

def Menu.blockProtocol (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (order : List (Fin actions)) : CatalogueDesign.Protocol modelCount := by
  let laws := fun i => blockLaw (menu.responseLaw (models i)) order
  let cells := (List.finRange modelCount).flatMap (fun i => (laws i).record.atoms.map Prod.fst)
  exact ⟨Readings actions outcomes, inferInstance, ⟨deduplicate cells, deduplicate_nodup cells⟩, laws,
    fun i atom listed _ => (mem_deduplicate _ _).mpr
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem listed⟩)⟩

def Menu.blockProtocols (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (depth : Nat) : List (CatalogueDesign.Protocol modelCount) :=
  (blockOrders menu.reuse depth).map (menu.blockProtocol models)

theorem Menu.blockProtocols_iff (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (depth : Nat) (i j : Fin modelCount) :
    CatalogueDesign.Indistinguishable (menu.blockProtocols models depth) i j ↔
      CatalogueDesign.Indistinguishable (menu.protocols models depth) i j := by
  have blocks :
      CatalogueDesign.Indistinguishable (menu.blockProtocols models depth) i j ↔
        BlockAgreement menu.reuse depth (menu.responseLaw (models i)) (menu.responseLaw (models j)) := by
    rw [blockAgreement_iff_laws]
    constructor
    · intro same order listed
      exact same _ (List.mem_map_of_mem listed)
    · intro same protocol listed
      obtain ⟨order, present, rfl⟩ := List.mem_map.mp listed
      exact same order present
  refine blocks.trans (blockAgreement_iff_transcript.trans ?_)
  constructor
  · intro same protocol listed
    obtain ⟨policy, _, rfl⟩ := List.mem_map.mp listed
    exact same policy
  · intro same policy
    exact same _ (menu.protocol_mem_protocols models policy)

/-- The block checker uses the original representative ordering while
replacing the list of adaptive policies by one-unit tests. -/
def Menu.blockClass (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (depth : Nat) (target : Fin modelCount → SignedRatio) (i : Fin modelCount) : Fin modelCount :=
  CatalogueDesign.protocolClass target (menu.blockProtocols models depth) i

theorem Menu.blockClass_eq_protocolClass (menu : Menu S actions outcomes) (models : Fin modelCount → ExactModel S)
    (depth : Nat) (target : Fin modelCount → SignedRatio) (i : Fin modelCount) :
    menu.blockClass models depth target i = CatalogueDesign.protocolClass target (menu.protocols models depth) i :=
  CatalogueDesign.protocolClass_congr_protocols target _ _ (menu.blockProtocols_iff models depth) i

/-- A concrete observable block and one of its possible readings refute
equality of the two models' transcript laws. -/
structure BlockDisagreement (reuse : Fin actions → Bool) (depth : Nat)
    (left right : Distro (Responses actions outcomes)) where
  reading : Readings actions outcomes
  length : reading.length ≤ depth
  legal : BlockLegal reuse reading
  different : ¬ QProb.Equiv (blockMass left reading) (blockMass right reading)

def BlockDisagreement.probe {left right : Distro (Responses actions outcomes)}
    (different : BlockDisagreement reuse depth left right) : Policy reuse outcomes depth :=
  blockProbe depth (different.reading.map Prod.fst) (by simpa only [List.length_map] using different.length)
    (fun a included => by
      rw [← List.map_drop] at included
      obtain ⟨r, listed, rfl⟩ := List.mem_map.mp included
      exact different.legal r listed)

theorem BlockDisagreement.probe_distinguishes {left right : Distro (Responses actions outcomes)}
    (different : BlockDisagreement reuse depth left right) :
    ¬ QProb.Equiv ((different.probe.transcriptLaw left).pmf (blockTrace different.reading))
      ((different.probe.transcriptLaw right).pmf (blockTrace different.reading)) :=
  fun agrees => different.different (QProb.equiv_trans
    (QProb.equiv_symm (blockProbe_cell left different.reading depth different.length different.legal))
    (QProb.equiv_trans agrees (blockProbe_cell right different.reading depth different.length different.legal)))

/-- All possible readings on the declared ordered action list. Repeated
actions may appear with contradictory answers, which have zero mass. -/
def blockReadings (outcomes : Nat) : List (Fin actions) → List (Readings actions outcomes)
  | [] => [[]]
  | a :: tail => (List.finRange outcomes).flatMap (fun y =>
      (blockReadings outcomes tail).map (List.cons (a, y)))

theorem blockReadings_complete (reading : Readings actions outcomes) :
    reading ∈ blockReadings outcomes (reading.map Prod.fst) := by
  induction reading with
  | nil => exact List.mem_cons_self
  | cons head tail ih =>
      exact List.mem_flatMap.mpr ⟨head.2, List.mem_finRange _, List.mem_map_of_mem ih⟩

theorem blockReadings_tags (order : List (Fin actions)) (reading : Readings actions outcomes)
    (listed : reading ∈ blockReadings outcomes order) : reading.map Prod.fst = order := by
  induction order generalizing reading with
  | nil =>
      simp only [blockReadings, List.mem_singleton] at listed
      cases listed
      rfl
  | cons a tail ih =>
      obtain ⟨y, _, member⟩ := List.mem_flatMap.mp listed
      obtain ⟨rest, supported, rfl⟩ := List.mem_map.mp member
      exact congrArg (List.cons a) (ih rest supported)

/-- The finite list of cylinders used by the executable comparison and
the macro constraint compiler. -/
def observableReadings (reuse : Fin actions → Bool) (outcomes depth : Nat) :
    List (Readings actions outcomes) :=
  (blockOrders reuse depth).flatMap (blockReadings outcomes)

theorem mem_observableReadings (reading : Readings actions outcomes) :
    reading ∈ observableReadings reuse outcomes depth ↔ reading.length ≤ depth ∧ BlockLegal reuse reading := by
  constructor
  · intro present
    obtain ⟨order, orderListed, member⟩ := List.mem_flatMap.mp present
    have aligned := blockReadings_tags order reading member
    have info := (mem_blockOrders _).mp orderListed
    constructor
    · have shape := congrArg List.length aligned
      simp only [List.length_map] at shape
      exact shape.symm ▸ info.1
    · intro r listed
      apply info.2 r.1
      rw [← aligned, ← List.map_drop]
      exact List.mem_map_of_mem listed
  · rintro ⟨fits, allowed⟩
    have orderListed : reading.map Prod.fst ∈ blockOrders reuse depth := by
      apply (mem_blockOrders _).mpr
      refine ⟨by simpa only [List.length_map] using fits, ?_⟩
      intro a listed
      rw [← List.map_drop] at listed
      obtain ⟨r, member, rfl⟩ := List.mem_map.mp listed
      exact allowed r member
    exact List.mem_flatMap.mpr ⟨_, orderListed, blockReadings_complete reading⟩

/-- Search block cylinders directly. A negative comparison is returned
with a witness and a nonadaptive policy can be obtained from it. -/
def compareBlocks (reuse : Fin actions → Bool) (depth : Nat)
    (left right : Distro (Responses actions outcomes)) :
    PSum (BlockAgreement reuse depth left right) (BlockDisagreement reuse depth left right) := by
  let cases := observableReadings reuse outcomes depth
  let bad := fun r => decide (¬ QProb.Equiv (blockMass left r) (blockMass right r))
  match found : cases.find? bad with
  | none =>
      apply PSum.inl
      intro reading fits allowed
      have admitted := (mem_observableReadings reading).mpr ⟨fits, allowed⟩
      have excluded := List.find?_eq_none.mp found reading admitted
      exact Decidable.byContradiction (fun no => excluded (decide_eq_true no))
  | some reading =>
      have good := (mem_observableReadings reading).mp (List.mem_of_find?_eq_some found)
      have rejected : bad reading = true := List.find?_some found
      exact .inr ⟨reading, good.1, good.2, of_decide_eq_true rejected⟩

end Thesis.Causality.NativeProtocols
