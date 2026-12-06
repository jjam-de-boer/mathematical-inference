import Thesis.CausalTransport.NativeKernelReachabilityCatalogue

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping KernelReachKey FiniteRuleClosure KernelReachRules KernelReachCatalogue

/-!
# Table-driven kernel rules

The exhaustive catalogue specifies closure. The executable scan considers
joins and local product moves from facts that already have witnesses.
It recomputes enabled moves after each insertion, so a replacement can
use a literal fact discovered after its product fact. Rule constructors
still replay the original checked traces at their exact routed demands.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

namespace KernelRuleScan

abbrev Key := KernelReachKey profiles
abbrev Facts := Table (Witness (profiles := profiles))

private def keys (table : Facts (profiles := profiles)) : List (Key (profiles := profiles)) :=
  table.map Sigma.fst

private theorem mem_keys {table : Facts (profiles := profiles)} {key : Key (profiles := profiles)}
    (known : present table key = true) : key ∈ keys table := by
  obtain ⟨entry, member, same⟩ := entry_of_present known
  exact List.mem_map.mpr ⟨entry, member, same⟩

/-- Every cut retains the literal prefix and suffix, including the final
empty suffix. No factor labels are guessed. -/
private def cuts {α : Type} : List α → List (List α × List α)
  | [] => [([], [])]
  | entry :: rest => ([], entry :: rest) :: (cuts rest).map fun (before, after) => (entry :: before, after)

private theorem cut_mem {α : Type} (before after : List α) : (before, after) ∈ cuts (before ++ after) := by
  induction before with
  | nil => cases after <;> exact List.mem_cons_self
  | cons entry rest ih =>
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun cut => (entry :: cut.1, cut.2)) ih)

private def literalJoins (known : List (Key (profiles := profiles))) (demand : Demand profiles)
    (first middle : Kernel S) : List (ListedKernelRule profiles) :=
  (if first = middle then initialProduct demand first else []) ++ known.filterMap fun
    | .literal request start last =>
      if request = demand ∧ start = middle then some (concatenate demand first middle last) else none
    | .product .. => none

private def replacements (known : List (Key (profiles := profiles))) (demand : Demand profiles)
    (start : Kernel S) (before : List (Kernel S)) (first : Kernel S) (after : List (Kernel S)) :
    List (ListedKernelRule profiles) :=
  known.filterMap fun
    | .literal request source target =>
      if request = demand ∧ source = first then replace? demand start (before, after) first target else none
    | .product .. => none

private abbrev Chains := List (Sigma (ChainView (profiles := profiles)))

private def chains (profiles : List (NativeTemplateInstance P)) : Chains (profiles := profiles) :=
  (CheckedPrimitiveRule.catalogue profiles).filterMap fun rule =>
    (chainView? rule).map fun view => ⟨rule, view⟩

private theorem mem_chains (rule : CheckedPrimitiveRule profiles) (view : ChainView rule) :
    Sigma.mk rule view ∈ chains profiles := by
  exact List.mem_filterMap.mpr ⟨rule, rule.mem_catalogue, by rw [chainView?_exact]; rfl⟩

/-- Try checked chain laws at the current demand. The original rule's
literal input key still checks the exact factors before it can fire. -/
private def chainAt (chain : Chains (profiles := profiles)) (demand : Demand profiles)
    (start : Kernel S) (before after : List (Kernel S)) : List (ListedKernelRule profiles) :=
  chain.flatMap fun entry =>
    if entry.1.sourceView.demand = demand then splitRows entry.1 entry.2 start (before, after) else []

private def movesAt (chain : Chains (profiles := profiles)) (known : List (Key (profiles := profiles)))
    (demand : Demand profiles) (start : Kernel S) (cut : List (Kernel S) × List (Kernel S)) :
    List (ListedKernelRule profiles) :=
  match cut with
  | (_, []) => []
  | (before, first :: after) =>
    replacements known demand start before first after ++ chainAt chain demand start before after ++
      match after with
      | [] => []
      | second :: rest =>
        (swap? demand start (before, rest) first second).toList ++ chainAt chain demand start before rest

private def activeRows (chain : Chains (profiles := profiles)) (known : List (Key (profiles := profiles))) :
    List (ListedKernelRule profiles) :=
  known.flatMap fun
    | .literal demand first middle => literalJoins known demand first middle
    | .product demand start factors =>
      (match factors with | [last] => [finishProduct demand start last] | _ => []) ++
        (cuts factors).flatMap (movesAt chain known demand start)

private abbrev Requested (known : List (Key (profiles := profiles))) (row : ListedKernelRule profiles) :=
  ∀ key ∈ row.val.inputs, key ∈ known

private theorem joins_active (chain : Chains (profiles := profiles)) (known : List (Key (profiles := profiles)))
    (row : ListedKernelRule profiles) (member : row ∈ joins profiles) (ready : Requested known row) :
    row ∈ activeRows chain known := by
  obtain ⟨demand, _, withinDemand⟩ := List.mem_flatMap.mp member
  obtain ⟨first, _, withinSource⟩ := List.mem_flatMap.mp withinDemand
  rcases List.mem_append.mp withinSource with initial | outgoing
  · have width : 1 ≤ S.count := by
      by_cases h : 1 ≤ S.count
      · exact h
      · simp only [initialProduct, dif_neg h, List.not_mem_nil] at initial
    have same := List.mem_singleton.mp (show row ∈ [startProduct demand first width] by
      simpa only [initialProduct, dif_pos width] using initial)
    subst row
    refine List.mem_flatMap.mpr ⟨.literal demand first first, ready _ List.mem_cons_self, ?_⟩
    apply List.mem_append_left
    rw [if_pos rfl, initialProduct, dif_pos width]
    exact List.mem_cons_self
  · obtain ⟨last, _, edge⟩ := List.mem_flatMap.mp outgoing
    rcases List.mem_cons.mp edge with h | composition
    · subst row
      exact List.mem_flatMap.mpr ⟨.product demand first [last], ready _ List.mem_cons_self,
        List.mem_append_left _ List.mem_cons_self⟩
    · obtain ⟨middle, _, rfl⟩ := List.mem_map.mp composition
      refine List.mem_flatMap.mpr ⟨.literal demand first middle, ready _ List.mem_cons_self, ?_⟩
      apply List.mem_append_right
      exact List.mem_filterMap.mpr ⟨.literal demand middle last,
        ready _ (List.mem_cons_of_mem _ List.mem_cons_self), if_pos ⟨rfl, rfl⟩⟩

private theorem replace_active (chain : Chains (profiles := profiles)) (known : List (Key (profiles := profiles)))
    (demand : Demand profiles) (start first last : Kernel S) (before after : List (Kernel S))
    (row : ListedKernelRule profiles) (made : replace? demand start (before, after) first last = some row)
    (ready : Requested known row) : row ∈ activeRows chain known := by
  unfold replace? at made
  split at made
  · next width =>
    cases Option.some.inj made
    have source := ready (.product demand start (before ++ [first] ++ after)) List.mem_cons_self
    rw [List.append_assoc] at source
    refine List.mem_flatMap.mpr ⟨.product demand start (before ++ first :: after), source, ?_⟩
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(before, first :: after), cut_mem .., ?_⟩
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_filterMap.mpr ⟨.literal demand first last,
      ready _ (List.mem_cons_of_mem _ List.mem_cons_self), by
        change (if demand = demand ∧ first = first then replace? demand start (before, after) first last
          else none) = _
        rw [if_pos ⟨rfl, rfl⟩, replace?, dif_pos width]⟩
  · cases made

private theorem swap_active (chain : Chains (profiles := profiles)) (known : List (Key (profiles := profiles)))
    (demand : Demand profiles) (start first second : Kernel S) (before after : List (Kernel S))
    (row : ListedKernelRule profiles) (made : swap? demand start (before, after) first second = some row)
    (ready : Requested known row) : row ∈ activeRows chain known := by
  have built := made
  unfold swap? at made
  split at made
  · cases Option.some.inj made
    have source := ready (.product demand start (before ++ [first, second] ++ after)) List.mem_cons_self
    rw [List.append_assoc] at source
    refine List.mem_flatMap.mpr ⟨.product demand start (before ++ first :: second :: after),
      source, ?_⟩
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(before, first :: second :: after), cut_mem .., ?_⟩
    apply List.mem_append_right
    apply List.mem_append_left
    rw [built]
    exact List.mem_cons_self
  · cases made

private theorem local_active (chain : Chains (profiles := profiles)) (known : List (Key (profiles := profiles)))
    (row : ListedKernelRule profiles) (member : row ∈ localProducts profiles) (ready : Requested known row) :
    row ∈ activeRows chain known := by
  obtain ⟨demand, _, atDemand⟩ := List.mem_flatMap.mp member
  obtain ⟨start, _, atStart⟩ := List.mem_flatMap.mp atDemand
  obtain ⟨⟨before, after⟩, _, atContext⟩ := List.mem_flatMap.mp atStart
  obtain ⟨first, _, atFactor⟩ := List.mem_flatMap.mp atContext
  rcases List.mem_append.mp atFactor with replaced | swapped
  · obtain ⟨last, _, made⟩ := List.mem_filterMap.mp replaced
    exact replace_active chain known demand start first last before after row made ready
  · obtain ⟨second, _, made⟩ := List.mem_filterMap.mp swapped
    exact swap_active chain known demand start first second before after row made ready

private theorem chainAt_mem {rule : CheckedPrimitiveRule profiles} {view : ChainView rule}
    (start : Kernel S) (before after : List (Kernel S)) {row : ListedKernelRule profiles}
    (member : row ∈ splitRows rule view start (before, after)) :
    row ∈ chainAt (chains profiles) rule.sourceView.demand start before after := by
  exact List.mem_flatMap.mpr ⟨⟨rule, view⟩, mem_chains rule view, by simpa only [if_pos rfl] using member⟩

private theorem chain_active (known : List (Key (profiles := profiles))) (row : ListedKernelRule profiles)
    (member : row ∈ chainProducts profiles) (ready : Requested known row) :
    row ∈ activeRows (chains profiles) known := by
  obtain ⟨rule, _, built⟩ := List.mem_flatMap.mp member
  cases checked : chainView? rule with
  | none => simp only [checked, List.not_mem_nil] at built
  | some view =>
    rw [checked] at built
    obtain ⟨start, _, atStart⟩ := List.mem_flatMap.mp built
    obtain ⟨⟨before, after⟩, _, atCut⟩ := List.mem_flatMap.mp atStart
    have available := chainAt_mem start before after atCut
    unfold splitRows at atCut
    rcases List.mem_append.mp atCut with split | merge
    · split at split
      · next width =>
        have same := List.mem_singleton.mp split
        subst row
        have source := ready (.product rule.sourceView.demand start
          (before ++ [rule.sourceView.current] ++ after)) List.mem_cons_self
        rw [List.append_assoc] at source
        refine List.mem_flatMap.mpr ⟨.product rule.sourceView.demand start
          (before ++ rule.sourceView.current :: after), source, ?_⟩
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(before, rule.sourceView.current :: after), cut_mem .., ?_⟩
        exact List.mem_append_left _ (List.mem_append_right _ available)
      · exact False.elim (List.not_mem_nil split)
    · split at merge
      · next width =>
        have same := List.mem_singleton.mp merge
        subst row
        have source := ready (.product rule.sourceView.demand start
          (before ++ [view.first, view.second] ++ after)) List.mem_cons_self
        rw [List.append_assoc] at source
        refine List.mem_flatMap.mpr ⟨.product rule.sourceView.demand start
          (before ++ view.first :: view.second :: after), source, ?_⟩
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨(before, view.first :: view.second :: after), cut_mem .., ?_⟩
        exact List.mem_append_right _ (List.mem_append_right _ available)
      · exact False.elim (List.not_mem_nil merge)

private def fixedRows (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  seeds profiles ++ ground profiles

private theorem includes (table : Facts (profiles := profiles)) (rule : KernelReachKey.Rule profiles)
    (member : rule ∈ rules profiles) (ready : ∀ key ∈ rule.inputs, present table key = true) :
    rule ∈ (fixedRows profiles ++ activeRows (chains profiles) (keys table)).map Subtype.val := by
  obtain ⟨row, listed, rfl⟩ := List.mem_map.mp member
  apply List.mem_map_of_mem
  have known : Requested (keys table) row := fun key needed => mem_keys (ready key needed)
  rcases List.mem_append.mp listed with earlier | chain
  · rcases List.mem_append.mp earlier with earlier | contextual
    · rcases List.mem_append.mp earlier with trivial | ground
      · rcases List.mem_append.mp trivial with seed | join
        · exact List.mem_append_left _ (List.mem_append_left _ seed)
        · exact List.mem_append_right _ (joins_active _ _ row join known)
      · exact List.mem_append_left _ (List.mem_append_right _ ground)
    · exact List.mem_append_right _ (local_active _ _ row contextual known)
  · exact List.mem_append_right _ (chain_active _ row chain known)

/-- Saturation uses the finite carrier only in its termination proof.
The static primitive rows and checked chain views are reused between
scans; contextual rows are instantiated from the current facts. -/
def close (profiles : List (NativeTemplateInstance P)) :
    {table : Facts (profiles := profiles) // Closed (rules profiles) table} :=
  let fixed := fixedRows profiles
  let chain := chains profiles
  saturateWith (fun _ => catalogue profiles) (fun _ => rules profiles) (fun table =>
    scanCandidates table (fixed ++ activeRows chain (keys table))
      (fun rule member ready _ => includes table rule member ready)) []

end KernelRuleScan
end Thesis.Causality.NativeDemandEncoding
