import Thesis.CausalTransport.NativeTerminalFactorization
import Thesis.Probability.FiniteEnumerationBounds

/-!
# Finite terminal summaries for strict products

Keep one original factor that witnesses each minimum status or flag. The
complete state is preserved, including observational statuses outside the
native demand and the action-free flag. These equalities concern the
recognizer. Checked derivations are reconstructed separately.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalSummaryCompression

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding NativeTargetRecognition

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

inductive Coordinate (profiles : List (NativeTemplateInstance P)) where
  | native (index : Fin profiles.length) (reference : S.Assignment)
  | observational (reference : S.Assignment)
  | coherent
  | actionFree

def coordinates (profiles : List (NativeTemplateInstance P)) : List (Coordinate profiles) :=
  .coherent :: .actionFree ::
    (List.finRange profiles.length).flatMap (fun index => S.assignmentEnumeration.map (.native index)) ++
    S.assignmentEnumeration.map .observational

theorem mem_coordinates (coordinate : Coordinate profiles) : coordinate ∈ coordinates profiles := by
  cases coordinate with
  | coherent => exact List.mem_cons_self
  | actionFree => exact List.mem_cons_of_mem _ List.mem_cons_self
  | native index reference =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨index, List.mem_finRange _, List.mem_map_of_mem (S.assignmentEnumeration_complete reference)⟩)))
  | observational reference =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (S.assignmentEnumeration_complete reference))))

theorem length_coordinates (profiles : List (NativeTemplateInstance P)) :
    (coordinates profiles).length = (profiles.length + 1) * S.assignmentEnumeration.length + 2 := by
  simp only [coordinates, List.length_cons, List.length_append, List.length_map]
  rw [length_flatMap_of_length _ _ S.assignmentEnumeration.length (fun _ => List.length_map _),
    List.length_finRange, Nat.add_mul, Nat.one_mul]
  omega

private def statusRank : ProbabilityResult.Status → Nat
  | .undefined => 0
  | .zero => 1
  | .positive => 2

private theorem statusRank_eq {left right : ProbabilityResult.Status}
    (same : statusRank left = statusRank right) : left = right := by
  cases left <;> cases right <;> first | rfl | cases same

private theorem boolRank_eq {left right : Bool} (same : left.toNat = right.toNat) :
    left = right := by
  cases left <;> cases right <;> first | rfl | cases same

def rank (coordinate : Coordinate profiles) (state : State profiles) : Nat :=
  match coordinate with
  | .native index reference => statusRank (state.native index reference)
  | .observational reference => statusRank (state.observational reference)
  | .coherent => state.coherent.toNat
  | .actionFree => state.actionFree.toNat

private theorem state_eq_of_ranks {left right : State profiles} (sameDemand : left.demand = right.demand)
    (same : ∀ coordinate : Coordinate profiles, rank coordinate left = rank coordinate right) : left = right := by
  have native : left.native = right.native := by
    funext index reference
    exact statusRank_eq (same (.native index reference))
  have observational : left.observational = right.observational := by
    funext reference
    exact statusRank_eq (same (.observational reference))
  have coherent : left.coherent = right.coherent := boolRank_eq (same .coherent)
  have actionFree : left.actionFree = right.actionFree := boolRank_eq (same .actionFree)
  cases left
  cases right
  cases sameDemand
  cases native
  cases observational
  cases coherent
  cases actionFree
  rfl

private theorem rank_product (coordinate : Coordinate profiles) (left right : State profiles)
    (leftDemand : left.demand = demand) (rightDemand : right.demand = demand) :
    rank coordinate (State.multiply demand left right) =
      min (rank coordinate left) (rank coordinate right) := by
  have reflexive := (demandEqual_exact profiles demand demand).mpr rfl
  cases coordinate with
  | native index reference =>
    simp only [rank, State.multiply, State.strictBinary]
    cases left.native index reference <;> cases right.native index reference <;> rfl
  | observational reference =>
    simp only [rank, State.multiply, State.strictBinary]
    cases left.observational reference <;> cases right.observational reference <;> rfl
  | coherent =>
    simp only [rank, State.multiply, State.strictBinary, State.annotations, leftDemand, rightDemand,
      reflexive, Bool.true_and]
    cases left.coherent <;> cases right.coherent <;> rfl
  | actionFree =>
    simp only [rank, State.multiply, State.strictBinary]
    cases left.actionFree <;> cases right.actionFree <;> rfl

private def least {Item : Type} (score : Item → Nat) (first : Item) : List Item → Item
  | [] => first
  | next :: rest =>
    if score next < score first then least score next rest else least score first rest

private theorem least_spec {Item : Type} (score : Item → Nat) (first : Item) (rest : List Item) :
    least score first rest ∈ first :: rest ∧ ∀ item ∈ first :: rest, score (least score first rest) ≤ score item := by
  induction rest generalizing first with
  | nil =>
    exact ⟨List.mem_cons_self, fun item member => by
      rw [List.mem_singleton.mp member]
      exact Nat.le_refl _⟩
  | cons next rest ih =>
    by_cases nextLower : score next < score first
    · rw [least, if_pos nextLower]
      obtain ⟨kept, lower⟩ := ih next
      exact ⟨List.mem_cons_of_mem _ kept, fun item member => by
        rcases List.mem_cons.mp member with current | tail
        · rw [current]
          exact Nat.le_trans (lower next List.mem_cons_self) (Nat.le_of_lt nextLower)
        · exact lower item tail⟩
    · rw [least, if_neg nextLower]
      obtain ⟨kept, lower⟩ := ih first
      constructor
      · rcases List.mem_cons.mp kept with current | tail
        · exact current.symm ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
      · intro item member
        rcases List.mem_cons.mp member with current | tail
        · rw [current]
          exact lower first List.mem_cons_self
        · rcases List.mem_cons.mp tail with nextItem | restItem
          · rw [nextItem]
            exact Nat.le_trans (lower first List.mem_cons_self) (Nat.le_of_not_gt nextLower)
          · exact lower item (List.mem_cons_of_mem _ restItem)

variable {Item : Type}

private def productState (pattern : S.Assignment → Bool) (demand : Demand profiles)
    (term : Item → Term profiles) (items : List Item) : State profiles :=
  summarize pattern (Term.strictProduct demand (items.map term))

private theorem productDemand (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (items : List Item) (matching : ∀ item ∈ items, (term item).demand = demand) :
    (productState pattern demand term items).demand = demand := by
  unfold productState
  rw [demand_summarize]
  cases items with
  | nil => rfl
  | cons first rest =>
    cases rest with
    | nil => exact matching first List.mem_cons_self
    | cons next suffix => rfl

private theorem product_minimum (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (coordinate : Coordinate profiles) (first : Item) (rest : List Item)
    (matching : ∀ item ∈ first :: rest, (term item).demand = demand) :
    (∃ item ∈ first :: rest, rank coordinate (productState pattern demand term (first :: rest)) =
      rank coordinate (summarize pattern (term item))) ∧
    ∀ item ∈ first :: rest, rank coordinate (productState pattern demand term (first :: rest)) ≤
      rank coordinate (summarize pattern (term item)) := by
  induction rest generalizing first with
  | nil =>
    refine ⟨⟨first, List.mem_cons_self, rfl⟩, ?_⟩
    intro item member
    rw [List.mem_singleton.mp member]
    exact Nat.le_refl _
  | cons next tail ih =>
    have matchesTail := fun item member => matching item (List.mem_cons_of_mem first member)
    obtain ⟨⟨item, member, leastEq⟩, minimal⟩ := ih next matchesTail
    have firstDemand := (demand_summarize pattern (term first)).trans (matching first List.mem_cons_self)
    have restDemand := productDemand pattern term (next :: tail) matchesTail
    have combined : rank coordinate (productState pattern demand term (first :: next :: tail)) =
        min (rank coordinate (summarize pattern (term first)))
          (rank coordinate (productState pattern demand term (next :: tail))) :=
      rank_product coordinate _ _ firstDemand restDemand
    refine ⟨?_, ?_⟩
    · rw [combined]
      by_cases firstLower : rank coordinate (summarize pattern (term first)) ≤
          rank coordinate (productState pattern demand term (next :: tail))
      · exact ⟨first, List.mem_cons_self, Nat.min_eq_left firstLower⟩
      · exact ⟨item, List.mem_cons_of_mem _ member,
          (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge firstLower))).trans leastEq⟩
    · intro other listed
      rw [combined]
      rcases List.mem_cons.mp listed with current | tailMember
      · rw [current]
        exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (minimal other tailMember)

/-- Keep an original item witnessing each coordinate minimum. The
empty list stays empty. Each output item retains all data and proofs
from the input item, including a history's actual endpoints. -/
def retain (pattern : S.Assignment → Bool) (term : Item → Term profiles) : List Item → List Item
  | [] => []
  | first :: rest => (coordinates profiles).map fun coordinate =>
      least (fun item => rank coordinate (summarize pattern (term item))) first rest

theorem retain_mem (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (items : List Item) (item : Item) (member : item ∈ retain pattern term items) : item ∈ items := by
  cases items with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest =>
    obtain ⟨coordinate, _, same⟩ := List.mem_map.mp member
    exact same ▸ (least_spec (fun other => rank coordinate (summarize pattern (term other))) first rest).1

theorem retain_length (pattern : S.Assignment → Bool) (term : Item → Term profiles) (items : List Item) :
    (retain pattern term items).length ≤ (profiles.length + 1) * S.assignmentEnumeration.length + 2 := by
  cases items with
  | nil => exact Nat.zero_le _
  | cons first rest =>
    rw [retain, List.length_map, length_coordinates]
    exact Nat.le_refl _

theorem retain_nonempty (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (items : List Item) (nonempty : items ≠ []) : retain pattern term items ≠ [] := by
  cases items with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest => exact List.cons_ne_nil _ _

private theorem product_eq_of_cover (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (source target : List Item) (matching : ∀ item ∈ source, (term item).demand = demand)
    (subset : ∀ item ∈ target, item ∈ source)
    (cover : ∀ coordinate : Coordinate profiles, ∀ item ∈ source,
      ∃ other ∈ target, rank coordinate (summarize pattern (term other)) ≤
        rank coordinate (summarize pattern (term item))) :
    productState pattern demand term target = productState pattern demand term source := by
  have targetMatching : ∀ item ∈ target, (term item).demand = demand :=
    fun item member => matching item (subset item member)
  cases source with
  | nil =>
    cases target with
    | nil => rfl
    | cons first rest => exact False.elim (List.not_mem_nil (subset first List.mem_cons_self))
  | cons first rest =>
    cases target with
    | nil =>
      obtain ⟨other, member, _⟩ := cover .coherent first List.mem_cons_self
      exact False.elim (List.not_mem_nil member)
    | cons head tail =>
      apply state_eq_of_ranks
      · exact (productDemand pattern term _ targetMatching).trans (productDemand pattern term _ matching).symm
      · intro coordinate
        obtain ⟨⟨original, originalMem, originalEq⟩, originalMin⟩ :=
          product_minimum pattern term coordinate first rest matching
        obtain ⟨⟨compact, compactMem, compactEq⟩, compactMin⟩ :=
          product_minimum pattern term coordinate head tail targetMatching
        obtain ⟨replacement, replacementMem, atMost⟩ := cover coordinate original originalMem
        apply Nat.le_antisymm
        · rw [originalEq]
          exact Nat.le_trans (compactMin replacement replacementMem) atMost
        · rw [compactEq]
          exact originalMin compact (subset compact compactMem)

theorem retain_covers (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (items : List Item) (coordinate : Coordinate profiles) (item : Item) (member : item ∈ items) :
    ∃ other ∈ retain pattern term items, rank coordinate (summarize pattern (term other)) ≤
      rank coordinate (summarize pattern (term item)) := by
  cases items with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons first rest =>
    exact ⟨_, List.mem_map_of_mem (mem_coordinates coordinate),
      (least_spec (fun other => rank coordinate (summarize pattern (term other))) first rest).2 item member⟩

theorem retain_summary (pattern : S.Assignment → Bool) (term : Item → Term profiles)
    (items : List Item) (matching : ∀ item ∈ items, (term item).demand = demand) :
    summarize pattern (Term.strictProduct demand ((retain pattern term items).map term)) =
      summarize pattern (Term.strictProduct demand (items.map term)) := by
  exact product_eq_of_cover pattern term items _ matching (retain_mem pattern term _) (retain_covers pattern term _)

private theorem factors_nonempty (term : Term profiles) : term.strictFactors ≠ [] := by
  induction term <;> try exact List.cons_ne_nil _ _
  case multiply demand left right leftNonempty rightNonempty =>
    cases shape : left.strictFactors with
    | nil => exact False.elim (leftNonempty shape)
    | cons first rest =>
      change left.strictFactors ++ right.strictFactors ≠ []
      rw [shape]
      exact List.cons_ne_nil _ _

private theorem summarize_append (pattern : S.Assignment → Bool) (first second : List (Term profiles))
    (firstNonempty : first ≠ []) (secondNonempty : second ≠ []) :
    summarize pattern (Term.strictProduct demand (first ++ second)) =
      State.multiply demand (summarize pattern (Term.strictProduct demand first))
        (summarize pattern (Term.strictProduct demand second)) := by
  induction first with
  | nil => exact False.elim (firstNonempty rfl)
  | cons head rest ih =>
    cases rest with
    | nil =>
      cases second with
      | nil => exact False.elim (secondNonempty rfl)
      | cons next tail => rfl
    | cons next tail =>
      change State.multiply demand (summarize pattern head)
        (summarize pattern (Term.strictProduct demand ((next :: tail) ++ second))) =
        State.multiply demand
          (State.multiply demand (summarize pattern head) (summarize pattern (Term.strictProduct demand (next :: tail))))
          (summarize pattern (Term.strictProduct demand second))
      rw [ih (List.cons_ne_nil _ _), State.multiply_assoc]

private theorem term_demand_of_check (term : Term profiles) (checked : term.checkAnnotations demand = true) :
    term.demand = demand := by
  have actual := (congrArg Term.demand ((Term.checkAnnotations_exact ..).mp checked)).symm
  rwa [Term.demand_encode] at actual

theorem summarize_flatten (pattern : S.Assignment → Bool) (term : Term profiles)
    (checked : term.checkAnnotations demand = true) :
    summarize pattern (Term.strictProduct demand term.strictFactors) = summarize pattern term := by
  induction term <;> try rfl
  case multiply requested left right leftIH rightIH =>
    have actual : requested = demand := term_demand_of_check (.multiply requested left right) checked
    have children := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2)
    change summarize pattern (Term.strictProduct demand (left.strictFactors ++ right.strictFactors)) =
      State.multiply requested (summarize pattern left) (summarize pattern right)
    rw [summarize_append pattern _ _ (factors_nonempty left) (factors_nonempty right),
      leftIH children.1, rightIH children.2, actual]

private theorem strictFactorDemand (term : Term profiles) (checked : term.checkAnnotations demand = true) :
    ∀ factor ∈ term.strictFactors, factor.demand = demand := by
  induction term <;> try
    (intro factor member
     rw [List.mem_singleton.mp member]
     exact term_demand_of_check _ checked)
  case multiply requested left right leftIH rightIH =>
    have children := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2)
    intro factor member
    change factor ∈ left.strictFactors ++ right.strictFactors at member
    exact (List.mem_append.mp member).elim (leftIH children.1 factor) (rightIH children.2 factor)

/-- Group all productive histories with a bounded list of actual
zero-outcome histories. Their original interleaving is immaterial to
complete support recognition, including within a weighted product. -/
theorem partitioned_histories_summary (pattern : S.Assignment → Bool)
    (term : Term profiles) (checked : term.checkAnnotations demand = true)
    (productive empty : List (FactorHistory demand))
    (positiveFactors : productive.map FactorHistory.current = term.strictFactors.filter Term.productive)
    (emptyFactors : empty.map FactorHistory.current = term.strictFactors.filter (fun t => !t.productive)) :
    summarize pattern (Term.strictProduct demand
      ((productive ++ retain pattern FactorHistory.current empty).map FactorHistory.current)) = summarize pattern term := by
  rw [← summarize_flatten pattern term checked]
  have withIdentity (terms : List (Term profiles)) :
      productState pattern demand id terms = summarize pattern (Term.strictProduct demand terms) := by
    rw [productState, List.map_id]
  rw [← withIdentity _, ← withIdentity term.strictFactors]
  apply product_eq_of_cover pattern id term.strictFactors
  · exact strictFactorDemand term checked
  · intro factor member
    rw [List.map_append] at member
    rcases List.mem_append.mp member with pos | zero
    · rw [positiveFactors] at pos
      exact (List.mem_filter.mp pos).1
    · obtain ⟨history, historyMem, shape⟩ := List.mem_map.mp zero
      have source := List.mem_map_of_mem (f := FactorHistory.current)
        (retain_mem pattern FactorHistory.current empty history historyMem)
      rw [emptyFactors, shape] at source
      exact (List.mem_filter.mp source).1
  · intro coordinate factor member
    cases positive : factor.productive
    · have kept : factor ∈ empty.map FactorHistory.current := by
        rw [emptyFactors]
        exact List.mem_filter.mpr ⟨member, by rw [positive]; rfl⟩
      obtain ⟨history, historyMem, shape⟩ := List.mem_map.mp kept
      obtain ⟨other, otherMem, noLarger⟩ := retain_covers pattern FactorHistory.current empty coordinate history historyMem
      exact ⟨other.current, List.mem_map_of_mem (List.mem_append_right _ otherMem), shape ▸ noLarger⟩
    · have kept : factor ∈ productive.map FactorHistory.current := by
        rw [positiveFactors]
        exact List.mem_filter.mpr ⟨member, positive⟩
      rw [List.map_append]
      exact ⟨factor, List.mem_append_left _ kept, Nat.le_refl _⟩

end Thesis.Causality.NativeDemandEncoding.TerminalSummaryCompression
