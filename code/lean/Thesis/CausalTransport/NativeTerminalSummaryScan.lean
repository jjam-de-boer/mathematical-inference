import Thesis.CausalTransport.NativeTerminalSummaryClosure

/-!
# Table-driven terminal summary saturation

A scan starts from stored literal witnesses and from summary keys that
already have proofs. Operator rows select keys in the primitive's
original child order. Product rows choose productive key sequences
only for stored literal products, and extend them by bounded zero-outcome
sequences. The complete finite key carrier is used in the termination
proof. The executable scan never enumerates the absent keys.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalSummaryScan

open Probability NativeDemandTyping FiniteRuleClosure TerminalSummaryKeys
open TerminalNonProductRules TerminalProductRules TerminalSummaryClosure

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

private abbrev LiteralTable (profiles : List (NativeTemplateInstance P)) :=
  Table (KernelReachKey.Witness (profiles := profiles))

private abbrev SummaryRow (pattern : S.Assignment → Bool) :=
  Rule (Witness (profiles := profiles) pattern)

private structure LiteralPrefix (profiles : List (NativeTemplateInstance P)) where
  demand : Demand profiles
  source : Kernel S
  carrier : Kernel S
  witness : KernelReachKey.Witness (.literal demand source carrier)

private def prefixes (table : LiteralTable profiles) : List (LiteralPrefix profiles) :=
  table.filterMap fun
    | ⟨.literal demand source carrier, witness⟩ => some ⟨demand, source, carrier, witness⟩
    | ⟨.product .., _⟩ => none

private theorem lookup_member {K : Type} [DecidableEq K] {W : K → Type} {key : K} {witness : W key}
    {table : Table W} (found : lookup key table = some witness) : (⟨key, witness⟩ : Sigma W) ∈ table := by
  induction table with
  | nil => cases found
  | cons entry rest ih =>
    obtain ⟨candidate, value⟩ := entry
    unfold lookup at found
    split at found
    · next same =>
      change candidate = key at same
      subst candidate
      cases Option.some.inj found
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

private theorem prefix_listed {table : LiteralTable profiles} (entry : LiteralPrefix profiles)
    (stored : lookup (.literal entry.demand entry.source entry.carrier) table = some entry.witness) :
    entry ∈ prefixes table :=
  List.mem_filterMap.mpr ⟨_, lookup_member stored, rfl⟩

private def matching (inventory : List (Key profiles)) (demand : Demand profiles) (source : Kernel S) :
    List (Key profiles) :=
  inventory.filter fun key => decide (key.terminal.demand = demand ∧ key.source = source)

private def childLists (inventory : List (Key profiles)) : List (Term profiles) → List (List (Key profiles))
  | [] => [[]]
  | child :: rest =>
    match child.literal? with
    | none => []
    | some view => (matching inventory view.demand view.current).flatMap fun key =>
        (childLists inventory rest).map (key :: ·)

private theorem childLists_cover (pattern : S.Assignment → Bool) (inventory : List (Key profiles))
    (terms : List (Term profiles)) (keys : List (Key profiles)) {plan : TerminalNonProductRules.ChildPlan pattern terms keys}
    (built : plan? pattern terms keys = some plan) (listed : ∀ key ∈ keys, key ∈ inventory) :
    keys ∈ childLists inventory terms := by
  induction terms generalizing keys with
  | nil =>
    cases keys with
    | nil => exact List.mem_cons_self
    | cons _ _ => cases built
  | cons child rest ih =>
    cases keys with
    | nil => cases built
    | cons key more =>
      cases opened : child.literal? with
      | none =>
        simp only [plan?, opened, Option.bind_eq_bind, Option.bind_none] at built
        cases built
      | some view =>
        by_cases same : key.terminal.demand = view.demand ∧ key.source = view.current
        · cases suffix : plan? pattern rest more with
          | none =>
            simp only [plan?, opened, Option.bind_eq_bind, Option.bind_some, dif_pos same, suffix,
              Option.bind_none] at built
            cases built
          | some tail =>
            have included := ih more suffix (fun item member => listed item (List.mem_cons_of_mem _ member))
            rw [childLists, opened]
            exact List.mem_flatMap.mpr ⟨key,
              List.mem_filter.mpr ⟨listed key List.mem_cons_self, decide_eq_true same⟩,
              List.mem_map_of_mem included⟩
        · simp only [plan?, opened, Option.bind_eq_bind, Option.bind_some, dif_neg same] at built
          cases built

private def operatorRows (pattern : S.Assignment → Bool) (primitives : List (CheckedPrimitiveRule profiles))
    (inventory : List (Key profiles)) (entry : LiteralPrefix profiles) : List (SummaryRow (profiles := profiles) pattern) :=
  primitives.flatMap fun primitive =>
    if matchingEntry : primitive.sourceView.demand = entry.demand ∧ primitive.sourceView.current = entry.carrier then
      let aligned := (congrArg (KernelReachKey.literal entry.demand entry.source) matchingEntry.2.symm) ▸ entry.witness
      (childLists inventory primitive.right.children).filterMap
        (boundaryRow? pattern entry.source primitive matchingEntry.1 aligned)
    else []

private theorem operator_mem (pattern : S.Assignment → Bool) (inventory : List (Key profiles))
    (requested : Demand profiles) (current : Kernel S) (primitive : CheckedPrimitiveRule profiles)
    (same : primitive.sourceView.demand = requested)
    (initial : KernelReachKey.Witness (.literal requested current primitive.sourceView.current))
    (keys : List (Key profiles)) {row : SummaryRow (profiles := profiles) pattern}
    (built : boundaryRow? pattern current primitive same initial keys = some row)
    (listed : ∀ key ∈ row.inputs, key ∈ inventory) :
    row ∈ operatorRows pattern (CheckedPrimitiveRule.catalogue profiles) inventory
      ⟨requested, current, primitive.sourceView.current, initial⟩ := by
  obtain ⟨inputs, plan, planned⟩ := boundaryRow?_info pattern current primitive same initial keys built
  have included := childLists_cover pattern inventory _ keys planned (fun key member => listed key (inputs.symm ▸ member))
  apply List.mem_flatMap.mpr
  refine ⟨primitive, primitive.mem_catalogue, ?_⟩
  have matchingEntry : primitive.sourceView.demand = requested ∧ True := ⟨same, True.intro⟩
  simp only [dif_pos matchingEntry]
  exact List.mem_filterMap.mpr ⟨keys, included, built⟩

private def shapes (table : LiteralTable profiles) (entry : LiteralPrefix profiles) : List (List (Kernel S)) :=
  [] :: table.filterMap fun
    | ⟨.product atDemand start origins, _⟩ =>
        if atDemand = entry.demand ∧ start = entry.carrier then some origins else none
    | ⟨.literal .., _⟩ => none

private theorem shape_listed (table : LiteralTable profiles) (entry : LiteralPrefix profiles) (origins : List (Kernel S))
    (known : present table (.product entry.demand entry.carrier origins) = true) :
    origins ∈ shapes table entry := by
  obtain ⟨⟨key, witness⟩, listed, same⟩ := entry_of_present known
  change key = KernelReachKey.product entry.demand entry.carrier origins at same
  subst key
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, listed, ?_⟩)
  change (if entry.demand = entry.demand ∧ entry.carrier = entry.carrier then some origins else none) = some origins
  exact if_pos ⟨rfl, rfl⟩

private def positiveLists (inventory : List (Key profiles)) (demand : Demand profiles) :
    List (Kernel S) → List (List (Key profiles))
  | [] => [[]]
  | first :: rest =>
    (matching inventory demand first).flatMap fun key => (positiveLists inventory demand rest).map (key :: ·)

private theorem positives_listed (inventory : List (Key profiles)) (demand : Demand profiles) (keys : List (Key profiles))
    (aligned : ∀ key ∈ keys, key.terminal.demand = demand) (listed : ∀ key ∈ keys, key ∈ inventory) :
    keys ∈ positiveLists inventory demand (keys.map Key.source) := by
  induction keys with
  | nil => exact List.mem_cons_self
  | cons first rest ih =>
    exact List.mem_flatMap.mpr ⟨first,
      List.mem_filter.mpr ⟨listed first List.mem_cons_self, decide_eq_true ⟨aligned first List.mem_cons_self, rfl⟩⟩,
      List.mem_map_of_mem (ih (fun key member => aligned key (List.mem_cons_of_mem _ member))
        (fun key member => listed key (List.mem_cons_of_mem _ member)))⟩

private def zeroKeys (inventory : List (Key profiles)) (demand : Demand profiles) : List (Key profiles) :=
  inventory.filter fun key => decide (key.terminal.demand = demand) &&
    (NodeSet.isEmpty key.source.outcome && NodeSet.disjointBool key.source.action key.source.condition)

private def listsUpTo {Item : Type} (values : List Item) : Nat → List (List Item)
  | 0 => [[]]
  | n + 1 => [] :: values.flatMap fun value => (listsUpTo values n).map (value :: ·)

private theorem listsUpTo_cover {Item : Type} {values : List Item} {bound : Nat} {items : List Item}
    (width : items.length ≤ bound) (listed : ∀ item ∈ items, item ∈ values) :
    items ∈ listsUpTo values bound := by
  induction bound generalizing items with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero width)
    subst items
    exact List.mem_cons_self
  | succ bound ih =>
    cases items with
    | nil => exact List.mem_cons_self
    | cons first rest =>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨first, listed first List.mem_cons_self,
        List.mem_map_of_mem (ih (Nat.le_of_succ_le_succ width)
          (fun item member => listed item (List.mem_cons_of_mem _ member)))⟩)

private def productRows (pattern : S.Assignment → Bool) (literalTable : LiteralTable profiles)
    (inventory : List (Key profiles)) (entry : LiteralPrefix profiles) : List (SummaryRow (profiles := profiles) pattern) :=
  let zeros := listsUpTo (zeroKeys inventory entry.demand) (zeroLimit profiles)
  (shapes literalTable entry).flatMap fun origins =>
    (positiveLists inventory entry.demand origins).flatMap fun positives =>
      zeros.filterMap (fun keys => productRow? pattern entry.source entry.carrier entry.witness positives keys literalTable)

private theorem product_mem (pattern : S.Assignment → Bool) (literalTable : LiteralTable profiles)
    (inventory : List (Key profiles)) (entry : LiteralPrefix profiles) (positives zeros : List (Key profiles))
    {row : SummaryRow (profiles := profiles) pattern}
    (built : productRow? pattern entry.source entry.carrier entry.witness positives zeros literalTable = some row)
    (listed : ∀ key ∈ row.inputs, key ∈ inventory) :
    row ∈ productRows pattern literalTable inventory entry := by
  obtain ⟨inputs, layout, _, width, basis⟩ :=
    productRow?_info pattern entry.source entry.carrier entry.witness positives zeros literalTable built
  have haveInput := fun key member => listed key (inputs.symm ▸ member)
  have shape : positives.map Key.source ∈ shapes literalTable entry := by
    rcases basis with empty | product
    · rw [empty, List.map_nil]
      exact List.mem_cons_self
    · exact shape_listed literalTable entry _ product
  have pos := positives_listed inventory entry.demand positives
    (fun key member => layout.aligned key (List.mem_append_left _ member))
    (fun key member => haveInput key (List.mem_append_left _ member))
  have zero : zeros ∈ listsUpTo (zeroKeys inventory entry.demand) (zeroLimit profiles) := by
    apply listsUpTo_cover width
    intro key member
    have fits := layout.aligned key (List.mem_append_right _ member)
    obtain ⟨empty, disjoint⟩ := layout.emptyOrigins key member
    exact List.mem_filter.mpr ⟨haveInput key (List.mem_append_right _ member),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true fits, Bool.and_eq_true_iff.mpr
        ⟨empty.symm ▸ NodeSet.isEmpty_empty, (NodeSet.disjointBool_eq_true_iff ..).mpr disjoint⟩⟩⟩
  exact List.mem_flatMap.mpr ⟨_, shape, List.mem_flatMap.mpr
    ⟨positives, pos, List.mem_filterMap.mpr ⟨zeros, zero, built⟩⟩⟩

private def rows (pattern : S.Assignment → Bool) (literalTable : LiteralTable profiles)
    (primitives : List (CheckedPrimitiveRule profiles)) (inventory : List (Key profiles)) :
    List (SummaryRow (profiles := profiles) pattern) :=
  literalRows pattern literalTable ++ (prefixes literalTable).flatMap fun entry =>
    operatorRows pattern primitives inventory entry ++ productRows pattern literalTable inventory entry

private theorem only_ready (pattern : S.Assignment → Bool) (literalTable : LiteralTable profiles)
    (primitives : List (CheckedPrimitiveRule profiles)) (full active : List (Key profiles))
    {row : SummaryRow (profiles := profiles) pattern}
    (member : row ∈ rows pattern literalTable primitives full) (listed : ∀ key ∈ row.inputs, key ∈ active) :
    row ∈ rows pattern literalTable primitives active := by
  rcases List.mem_append.mp member with literal | other
  · exact List.mem_append_left _ literal
  · obtain ⟨entry, presentEntry, part⟩ := List.mem_flatMap.mp other
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨entry, presentEntry, ?_⟩
    rcases List.mem_append.mp part with operator | product
    · apply List.mem_append_left
      obtain ⟨primitive, presentPrimitive, chosen⟩ := List.mem_flatMap.mp operator
      refine List.mem_flatMap.mpr ⟨primitive, presentPrimitive, ?_⟩
      by_cases matchingEntry : primitive.sourceView.demand = entry.demand ∧ primitive.sourceView.current = entry.carrier
      · simp only [dif_pos matchingEntry] at chosen ⊢
        obtain ⟨keys, _, built⟩ := List.mem_filterMap.mp chosen
        obtain ⟨inputs, plan, planned⟩ := boundaryRow?_info _ _ _ _ _ _ built
        exact List.mem_filterMap.mpr ⟨keys,
          childLists_cover pattern active _ keys planned (fun key fact => listed key (inputs.symm ▸ fact)), built⟩
      · simp only [dif_neg matchingEntry] at chosen
        exact False.elim (List.not_mem_nil chosen)
    · apply List.mem_append_right
      obtain ⟨_, _, inProduct⟩ := List.mem_flatMap.mp product
      obtain ⟨positive, _, selected⟩ := List.mem_flatMap.mp inProduct
      obtain ⟨zero, _, built⟩ := List.mem_filterMap.mp selected
      exact product_mem pattern literalTable active entry positive zero built listed

private theorem closed_rows (pattern : S.Assignment → Bool) (literalTable : LiteralTable profiles)
    (table : Table (Witness (profiles := profiles) pattern))
    (closed : Closed (rows pattern literalTable (CheckedPrimitiveRule.catalogue profiles) (catalogue profiles)) table) :
    ClosedRows pattern literalTable (fun key => present table key = true) := by
  constructor
  · intro row member
    apply closed row (List.mem_append_left _ member)
    -- Literal seeds carry their original kernel witnesses and have no premises.
    obtain ⟨entry, _, selected⟩ := List.mem_filterMap.mp member
    obtain ⟨key, witness⟩ := entry
    cases key with
    | literal demand first last =>
      change some (literalRow pattern demand first last witness) = some row at selected
      cases Option.some.inj selected
      intro key missing
      exact False.elim (List.not_mem_nil missing)
    | product demand first factors => cases selected
  · intro demand current primitive same initial keys row stored built ready
    apply closed row ?_ ready
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,
      prefix_listed ⟨demand, current, primitive.sourceView.current, initial⟩ stored,
      List.mem_append_left _ (operator_mem pattern (catalogue profiles) demand current primitive same initial keys built
        (fun key _ => mem_catalogue key))⟩)
  · intro demand current carrier initial positives zeros row stored built ready
    apply closed row ?_ ready
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,
      prefix_listed ⟨demand, current, carrier, initial⟩ stored,
      List.mem_append_right _ (product_mem pattern literalTable (catalogue profiles) _ positives zeros built
        (fun key _ => mem_catalogue key))⟩)

/-- Run constructive saturation by scanning only the current facts.
The supplied literal table may be reused across observational patterns. -/
def closeWithLiteralTable (pattern : S.Assignment → Bool) (literalTable : LiteralTable profiles) :
    {table : Table (Witness (profiles := profiles) pattern) //
      ClosedRows pattern literalTable (fun key => present table key = true)} :=
  let primitives := CheckedPrimitiveRule.catalogue profiles
  let specification := fun _ : Unit => rows pattern literalTable primitives (catalogue profiles)
  let saturated := saturateWith (fun _ => catalogue profiles) specification (fun table =>
    let active := table.map Sigma.fst
    let candidates := (rows pattern literalTable primitives active).map fun row => ⟨row, mem_catalogue row.output⟩
    scanCandidates table candidates (fun row member known _ => by
      rw [List.map_map]
      exact List.mem_map.mpr ⟨row, only_ready pattern literalTable primitives _ active member (fun key fact => by
        obtain ⟨entry, stored, same⟩ := entry_of_present (known key fact)
        exact List.mem_map.mpr ⟨entry, stored, same⟩), rfl⟩)) []
  ⟨saturated.val, closed_rows pattern literalTable saturated.val saturated.property⟩

/-- A terminating exact summary table for the checked rewrite language.
Each positive entry contains a trace. A missing key precludes a checked
trace from its source to any term with its exact terminal state. -/
def close (profiles : List (NativeTemplateInstance P)) (pattern : S.Assignment → Bool) :
    {table : Table (Witness (profiles := profiles) pattern) //
      ∀ key, present table key = true ↔ Nonempty (Witness pattern key)} :=
  let literal := kernelClosure profiles
  let result := closeWithLiteralTable pattern literal.val
  ⟨result.val, exact_table pattern literal.property result.val result.property⟩

end Thesis.Causality.NativeDemandEncoding.TerminalSummaryScan
