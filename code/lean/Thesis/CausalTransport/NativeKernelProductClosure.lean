import Thesis.CausalTransport.NativeKernelReachabilityCatalogue
import Thesis.CausalTransport.NativeFactorHistories

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping KernelReachKey FiniteRuleClosure KernelReachRules KernelReachCatalogue

/-!
# Product paths in the finite closure

A closed table contains every bounded literal product path whose local
kernel transitions are already present. The history proof supplies this
path from a checked trace following a root chain. The first root split
is outside the history budget, so every local premise uses fewer
occurrences than the original literal-to-literal trace.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}
variable {table : Table (Witness (profiles := profiles))}

theorem closeZero (closed : Closed (rules profiles) table)
    {row : KernelReachKey.Rule profiles} (listed : row ∈ rules profiles)
    (inputs : row.inputs = []) : present table row.output = true :=
  closed row listed (fun _ member => False.elim (List.not_mem_nil (inputs ▸ member)))

theorem closeOne (closed : Closed (rules profiles) table)
    {row : KernelReachKey.Rule profiles} {key : KernelReachKey profiles}
    (listed : row ∈ rules profiles) (inputs : row.inputs = [key])
    (first : present table key = true) : present table row.output = true :=
  closed row listed (fun _ member => (List.mem_singleton.mp (inputs ▸ member)).symm ▸ first)

theorem closeTwo (closed : Closed (rules profiles) table)
    {row : KernelReachKey.Rule profiles} {a b : KernelReachKey profiles}
    (listed : row ∈ rules profiles) (inputs : row.inputs = [a, b])
    (first : present table a = true) (second : present table b = true) : present table row.output = true :=
  closed row listed (fun key member => by
    have inPair : key ∈ [a, b] := inputs ▸ member
    rcases List.mem_cons.mp inPair with same | tail
    · rw [same]
      exact first
    · rw [List.mem_singleton.mp tail]
      exact second)

theorem productive_has_width {current : Kernel S}
    (productive : (Term.kernel demand current).productive = true) : 1 ≤ S.count := by
  rw [Term.productive_kernel, Bool.not_eq_true'] at productive
  obtain ⟨index, _⟩ := (NodeSet.isEmpty_eq_false_iff _).mp productive
  exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le index.val) index.isLt)

private theorem closed_perm (closed : Closed (rules profiles) table)
    (start : Kernel S) {source target : List (Kernel S)} (order : source.Perm target)
    (before after : List (Kernel S))
    (width : (before ++ target ++ after).length ≤ S.count)
    (known : present table (.product demand start (before ++ source ++ after)) = true) :
    present table (.product demand start (before ++ target ++ after)) = true := by
  induction order generalizing before with
  | nil => exact known
  | cons first order ih =>
    have result := ih (before ++ [first])
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using width)
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using known)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using result
  | swap first second rest =>
    let width' : (before ++ [first, second] ++ (rest ++ after)).length ≤ S.count := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using width
    have result : present table (.product demand start (before ++ [first, second] ++ (rest ++ after))) = true :=
      closeOne closed (swap_mem demand start before (rest ++ after) second first width') rfl
      (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using known)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using result
  | @trans _ middle _ first second ih₁ ih₂ =>
    have midWidth : (before ++ middle ++ after).length ≤ S.count := by
      simp only [List.length_append] at width ⊢
      rw [second.length_eq]
      exact width
    exact ih₂ before width (ih₁ before midWidth known)

theorem StrictChain.view_facts (chain : StrictChain profiles demand) :
    chain.rule.sourceView.demand = demand ∧ chain.rule.sourceView.current = chain.sourceKernel :=
  Term.kernel.inj (chain.rule.sourceView.literal.symm.trans chain.source_eq)

private theorem closed_split (closed : Closed (rules profiles) table) (start : Kernel S)
    (before after : List (Kernel S)) (chain : StrictChain profiles demand)
    (width : (before ++ [chain.firstKernel, chain.secondKernel] ++ after).length ≤ S.count)
    (known : present table (.product demand start (before ++ [chain.sourceKernel] ++ after)) = true) :
    present table (.product demand start (before ++ [chain.firstKernel, chain.secondKernel] ++ after)) = true := by
  obtain ⟨dEq, kEq⟩ := chain.view_facts
  let view : ChainView chain.rule := ⟨chain.firstKernel, chain.secondKernel, by
    rw [dEq]; exact chain.target_eq⟩
  have found := closeOne closed (split_mem chain.rule view start before after width) rfl
    (by simpa only [dEq, kEq, splitFactor, changeBlock, productRow] using known)
  simpa only [splitFactor, changeBlock, productRow, view, dEq] using found

private theorem closed_merge (closed : Closed (rules profiles) table) (start : Kernel S)
    (before after : List (Kernel S)) (chain : StrictChain profiles demand)
    (width : (before ++ [chain.sourceKernel] ++ after).length ≤ S.count)
    (known : present table (.product demand start (before ++ [chain.firstKernel, chain.secondKernel] ++ after)) = true) :
    present table (.product demand start (before ++ [chain.sourceKernel] ++ after)) = true := by
  obtain ⟨dEq, kEq⟩ := chain.view_facts
  let view : ChainView chain.rule := ⟨chain.firstKernel, chain.secondKernel, by
    rw [dEq]; exact chain.target_eq⟩
  have width' : (before ++ [chain.rule.sourceView.current] ++ after).length ≤ S.count := by
    rw [kEq]
    exact width
  have found := closeOne closed (merge_mem chain.rule view start before after width') rfl
    (by simpa only [mergeFactors, changeBlock, productRow, view, dEq] using known)
  simpa only [mergeFactors, changeBlock, productRow, kEq, dEq] using found

namespace KernelProductRun

private theorem start_width {relation : Kernel S → Kernel S → Prop} {first last : List (Kernel S)}
    (run : KernelProductRun demand relation first last) : first.length ≤ S.count := by
  cases run
  · assumption
  · assumption

theorem closed (rulesClosed : Closed (rules profiles) table) (start : Kernel S)
    {first last : List (Kernel S)}
    (run : KernelProductRun demand (fun a b => present table (.literal demand a b) = true) first last)
    (known : present table (.product demand start first) = true) :
    present table (.product demand start last) = true := by
  induction run with
  | nil => exact known
  | cons width move rest ih =>
    apply ih
    have nextWidth := rest.start_width
    cases move with
    | perm order =>
      simpa only [List.nil_append, List.append_nil] using
        (closed_perm rulesClosed start order [] [] (by simpa only [List.nil_append, List.append_nil] using nextWidth)
          (by simpa only [List.nil_append, List.append_nil] using known))
    | replace before after first last available =>
      exact closeTwo rulesClosed (replace_mem demand start before after first last nextWidth) rfl known available
    | split before after chain => exact closed_split rulesClosed start before after chain nextWidth known
    | merge before after chain => exact closed_merge rulesClosed start before after chain nextWidth known

end KernelProductRun

theorem StrictChain.compressTail (chain : StrictChain profiles demand) (last : Kernel S)
    (tail : RewriteTrace profiles (.multiply demand chain.first chain.second) (.kernel demand last))
    (accepted : tail.check demand = true)
    (productiveSource : chain.source.productive = true)
    (productiveTarget : (Term.kernel demand last).productive = true)
    {relation : Kernel S → Kernel S → Prop} (covers : FactorHistory.Covers demand relation tail.length) :
    KernelProductRun demand relation [chain.sourceKernel] [last] := by
  let a := FactorHistory.start chain.firstKernel chain.supported.2.1
  let b := FactorHistory.start chain.secondKernel chain.supported.2.2
  have firstOrigin := HasKernelOrigin.ofKernel chain.firstKernel chain.supported.2.1
  have secondOrigin := HasKernelOrigin.ofKernel chain.secondKernel chain.supported.2.2
  have origins : ∀ term ∈ [chain.first, chain.second], HasKernelOrigin demand term := by
    intro term member
    rcases List.mem_cons.mp member with same | rest
    · exact same.symm ▸ firstOrigin
    · exact (List.mem_singleton.mp rest).symm ▸ secondOrigin
  have weight : ([chain.first, chain.second].map Term.outcomeWeight).sum ≤ (S.count : Int) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, ← chain.weight_split]
    exact (Term.outcomeWeight_kernel_bounds demand chain.sourceKernel).2
  have counted := tail.countedProductProjection accepted origins weight
  change CountedProductRun demand tail.length ([chain.first, chain.second].filter Term.productive)
    ([.kernel demand last].filter Term.productive) at counted
  rw [List.filter_cons_of_pos productiveTarget, List.filter_nil] at counted
  have startWidth : 1 ≤ S.count := productive_has_width (current := chain.sourceKernel) productiveSource
  cases left : chain.first.productive <;> cases right : chain.second.productive
  · exact False.elim (Bool.noConfusion (productiveSource.symm.trans
      ((congrArg Term.productive (chain.source_eq_second_of_empty_first left)).trans right)))
  · have same : chain.sourceKernel = chain.secondKernel := (Term.kernel.inj (chain.source_eq_second_of_empty_first left)).2
    rw [same]
    simp only [List.filter_cons, List.filter_nil, left, right, Bool.false_eq_true, if_false, if_true] at counted
    exact counted.compress 0 [b] [last] rfl rfl (fun h member => by
      rw [List.mem_singleton.mp member]; exact Nat.le_refl _) (by rwa [Nat.zero_add])
  · have same : chain.sourceKernel = chain.firstKernel := (Term.kernel.inj (chain.source_eq_first_of_empty_second right)).2
    rw [same]
    simp only [List.filter_cons, List.filter_nil, left, right, Bool.false_eq_true, if_false, if_true] at counted
    exact counted.compress 0 [a] [last] rfl rfl (fun h member => by
      rw [List.mem_singleton.mp member]; exact Nat.le_refl _) (by rwa [Nat.zero_add])
  · simp only [List.filter_cons, List.filter_nil, left, right, if_true] at counted
    refine .cons startWidth (.split [] [] chain) ?_
    exact counted.compress 0 [a, b] [last] rfl rfl (fun h member => by
      rcases List.mem_cons.mp member with same | rest
      · rw [same]
        exact Nat.le_refl _
      · rw [List.mem_singleton.mp rest]
        exact Nat.le_refl _) (by rwa [Nat.zero_add])

end Thesis.Causality.NativeDemandEncoding
