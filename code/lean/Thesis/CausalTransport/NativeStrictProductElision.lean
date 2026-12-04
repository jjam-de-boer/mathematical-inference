import Thesis.CausalTransport.NativeOutcomeGrade
import Thesis.CausalTransport.NativeStrictProductReplay

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping ProbabilityTerm

/-!
# Compress strict-product runs from a literal kernel

A factor is productive if it has a positive signed outcome coordinate.
For runs from a literal kernel, every factor carries a checked origin
trace to a literal kernel at the same demand. This invariant is needed
for interpreting the grade: a zero grade for an arbitrary expression
does not justify removing that expression.

The productive projection of a run skips steps inside empty factors.
A degenerate chain with one empty outcome also projects to identity:
its other literal kernel is exactly the original kernel. The width
bound counts only productive factors, preserving repetitions in the
underlying list and charging each productive factor at least one node.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

namespace Term

def productive (term : Term profiles) : Bool :=
  (List.finRange S.count).any (fun node => decide (0 < term.erase.outcomeGrade node))

theorem productive_eq_of_grade {first last : Term profiles}
    (same : ∀ node, first.erase.outcomeGrade node = last.erase.outcomeGrade node) :
    first.productive = last.productive := by
  unfold productive
  exact congrArg (List.any (List.finRange S.count)) (funext fun node => by rw [same node])

theorem productive_kernel (demand : Demand profiles) (current : Kernel S) :
    (Term.kernel demand current).productive = !current.outcome.isEmpty := by
  have bit (node : Fin S.count) :
      decide (0 < (Term.kernel demand current).erase.outcomeGrade node) = current.outcome node := by
    change decide (0 < outcomeIndicator current.outcome node) = current.outcome node
    cases selected : current.outcome node <;> simp only [outcomeIndicator, selected, Bool.false_eq_true,
      if_false, if_true] <;> rfl
  unfold productive
  simp only [bit]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, Bool.not_eq_true', NodeSet.isEmpty_eq_false_iff]
  exact ⟨fun ⟨node, _, chosen⟩ => ⟨node, chosen⟩,
    fun ⟨node, chosen⟩ => ⟨node, List.mem_finRange node, chosen⟩⟩


theorem empty_outcome_of_not_productive (demand : Demand profiles) (current : Kernel S)
    (empty : (Term.kernel demand current).productive = false) : current.outcome = NodeSet.empty := by
  have mask := congrArg Bool.not ((productive_kernel demand current).symm.trans empty)
  rw [Bool.not_not] at mask
  exact NodeSet.eq_empty_of_isEmpty mask

def outcomeWeight (term : Term profiles) : Int :=
  ((List.finRange S.count).map (fun node => term.erase.outcomeGrade node)).sum

theorem outcomeWeight_eq_of_grade {first last : Term profiles}
    (same : ∀ node, first.erase.outcomeGrade node = last.erase.outcomeGrade node) :
    first.outcomeWeight = last.outcomeWeight := by
  unfold outcomeWeight
  exact congrArg (fun grade => ((List.finRange S.count).map grade).sum) (funext same)

private theorem indicator_sum_bounds (nodes : NodeSet S) (indices : List (Fin S.count)) :
    (if indices.any nodes then 1 else 0 : Int) ≤ (indices.map (outcomeIndicator nodes)).sum ∧
      (indices.map (outcomeIndicator nodes)).sum ≤ (indices.length : Int) := by
  induction indices with
  | nil => exact ⟨Int.le_refl _, Int.le_refl _⟩
  | cons node rest ih =>
    have headUpper : outcomeIndicator nodes node ≤ 1 := by
      cases bit : nodes node <;> simp only [outcomeIndicator, bit, Bool.false_eq_true, if_false, if_true]
      · exact Int.le_of_lt (by decide)
      · exact Int.le_refl _
    constructor
    · cases bit : nodes node
      · simpa only [List.any_cons, List.map_cons, List.sum_cons, outcomeIndicator,
          bit, Bool.false_or, Bool.false_eq_true, if_false, Int.zero_add] using ih.1
      · have restLower : (0 : Int) ≤ (rest.map (outcomeIndicator nodes)).sum := by
          apply Int.le_trans _ ih.1
          cases rest.any nodes
          · exact Int.le_refl _
          · exact Int.le_of_lt (by decide)
        have lower := Int.add_le_add_left restLower 1
        simpa only [List.any_cons, List.map_cons, List.sum_cons, outcomeIndicator,
          bit, Bool.true_or, if_true, Int.add_zero] using lower
    · rw [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ]
      rw [Int.add_comm (rest.length : Int) 1]
      exact Int.add_le_add headUpper ih.2

theorem outcomeWeight_kernel_bounds (demand : Demand profiles) (current : Kernel S) :
    (if (Term.kernel demand current).productive then 1 else 0 : Int) ≤
        (Term.kernel demand current).outcomeWeight ∧
      (Term.kernel demand current).outcomeWeight ≤ (S.count : Int) := by
  rw [productive_kernel]
  have anyEq : (List.finRange S.count).any current.outcome = !current.outcome.isEmpty := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, Bool.not_eq_true', NodeSet.isEmpty_eq_false_iff]
    exact ⟨fun ⟨node, _, chosen⟩ => ⟨node, chosen⟩,
      fun ⟨node, chosen⟩ => ⟨node, List.mem_finRange node, chosen⟩⟩
  simpa only [outcomeWeight, Term.erase, ProbabilityTerm.outcomeGrade, anyEq, List.length_finRange]
    using indicator_sum_bounds current.outcome (List.finRange S.count)

end Term

/-- An installed factor is still related to the actual literal kernel
that installed it. The potentially long origin proof is local to this
factor, and is never used to infer support from a zero grade. -/
def HasKernelOrigin (demand : Demand profiles) (term : Term profiles) : Prop :=
  ∃ current : Kernel S, ∃ trace : RewriteTrace profiles (.kernel demand current) term,
    trace.check demand = true

namespace HasKernelOrigin

theorem ofKernel (current : Kernel S)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    HasKernelOrigin demand (.kernel demand current) :=
  ⟨current, .nil _, Bool.and_eq_true_iff.mpr ⟨Term.checkAnnotations_encode profiles (.kernel current) demand, supported⟩⟩

theorem follow {first last : Term profiles} (origin : HasKernelOrigin demand first)
    (next : RewriteTrace profiles first last) : HasKernelOrigin demand last := by
  obtain ⟨current, trace, checked⟩ := origin
  exact ⟨current, trace.append next, (trace.check_append next demand).trans checked⟩

theorem weight_lower {term : Term profiles} (origin : HasKernelOrigin demand term) :
    (if term.productive then 1 else 0 : Int) ≤ term.outcomeWeight := by
  obtain ⟨current, trace, _⟩ := origin
  rw [← Term.productive_eq_of_grade trace.outcomeGrade_eq, ← Term.outcomeWeight_eq_of_grade trace.outcomeGrade_eq]
  exact (Term.outcomeWeight_kernel_bounds demand current).1

/-- An omitted factor can actually be brought back to a checked literal
empty-outcome kernel. This is stronger than merely having grade zero. -/
theorem emptyExit {term : Term profiles} (origin : HasKernelOrigin demand term)
    (empty : term.productive = false) :
    ∃ current : Kernel S, current.outcome = NodeSet.empty ∧
      ∃ trace : RewriteTrace profiles term (.kernel demand current), trace.check demand = true := by
  obtain ⟨current, trace, checked⟩ := origin
  have noOutcome := Term.empty_outcome_of_not_productive demand current
    ((Term.productive_eq_of_grade trace.outcomeGrade_eq).trans empty)
  exact ⟨current, noOutcome, trace.reverse,
    (trace.reverse.check_iff_first demand).mpr (trace.target_checks_of_check demand checked)⟩

end HasKernelOrigin

namespace StrictChain

theorem supported (chain : StrictChain profiles demand) :
    NativeDemandTyping.check profiles chain.source.erase demand = true ∧
    NativeDemandTyping.check profiles chain.first.erase demand = true ∧
    NativeDemandTyping.check profiles chain.second.erase demand = true := by
  have label : chain.rule.entry.demand = demand := by
    simpa only [CheckedPrimitiveRule.left, Term.demand_encode] using congrArg Term.demand chain.source_eq
  have supported := chain.rule.entry.endpoints_checked
  rw [← Term.erase_encode profiles chain.rule.entry.checked.left chain.rule.entry.demand,
      ← Term.erase_encode profiles chain.rule.entry.checked.right chain.rule.entry.demand] at supported
  change (NativeDemandTyping.check profiles chain.rule.left.erase chain.rule.entry.demand &&
    NativeDemandTyping.check profiles chain.rule.right.erase chain.rule.entry.demand) = true at supported
  rw [chain.source_eq, chain.target_eq, label] at supported
  obtain ⟨source, product⟩ := Bool.and_eq_true_iff.mp supported
  exact ⟨source, (Bool.and_eq_true_iff.mp product).1, (Bool.and_eq_true_iff.mp product).2⟩

theorem source_eq_second_of_empty_first (chain : StrictChain profiles demand)
    (empty : chain.first.productive = false) : chain.source = chain.second := by
  have yEmpty : chain.y = NodeSet.empty :=
    Term.empty_outcome_of_not_productive _ _ empty
  simp only [source, second, yEmpty, NodeSet.union_empty_left]

theorem source_eq_first_of_empty_second (chain : StrictChain profiles demand)
    (empty : chain.second.productive = false) : chain.source = chain.first := by
  have zEmpty : chain.z = NodeSet.empty :=
    Term.empty_outcome_of_not_productive _ _ empty
  simp only [source, first, zEmpty, NodeSet.union_empty_left, NodeSet.union_empty_right]

theorem source_productive_of_first (chain : StrictChain profiles demand)
    (productive : chain.first.productive = true) : chain.source.productive = true := by
  unfold StrictChain.first at productive
  unfold StrictChain.source
  rw [Term.productive_kernel, Bool.not_eq_true'] at productive ⊢
  obtain ⟨node, chosen⟩ := (NodeSet.isEmpty_eq_false_iff chain.y).mp productive
  exact (NodeSet.isEmpty_eq_false_iff _).mpr
    ⟨node, NodeSet.subset_union_left chain.y chain.z node chosen⟩

theorem weight_split (chain : StrictChain profiles demand) :
    chain.source.outcomeWeight = chain.first.outcomeWeight + chain.second.outcomeWeight := by
  unfold Term.outcomeWeight StrictChain.source StrictChain.first StrictChain.second
  have sumSplit (nodes : List (Fin S.count)) :
      (nodes.map (outcomeIndicator (NodeSet.union chain.y chain.z))).sum =
        (nodes.map (outcomeIndicator chain.y)).sum + (nodes.map (outcomeIndicator chain.z)).sum := by
    induction nodes with
    | nil => rfl
    | cons node rest ih =>
      simp only [List.map_cons, List.sum_cons, outcomeIndicator_union chain.disjoint.yz node, ih]
      omega
  exact sumSplit _

end StrictChain

private theorem preserve_block {before after source target : List (Term profiles)}
    (origins : ∀ term ∈ before ++ source ++ after, HasKernelOrigin demand term)
    (changed : ∀ term ∈ target, HasKernelOrigin demand term) :
    ∀ term ∈ before ++ target ++ after, HasKernelOrigin demand term := by
  intro term member
  rcases List.mem_append.mp member with leftBlock | suffix
  · rcases List.mem_append.mp leftBlock with beforeMem | targetMem
    · exact origins term (List.mem_append_left _ (List.mem_append_left _ beforeMem))
    · exact changed term targetMem
  · exact origins term (List.mem_append_right _ suffix)

namespace StrictProductMove

theorem origins {source target : List (Term profiles)} (move : StrictProductMove demand source target)
    (before : ∀ term ∈ source, HasKernelOrigin demand term) :
    ∀ term ∈ target, HasKernelOrigin demand term := by
  cases move with
  | perm order => exact fun term member => before term (order.mem_iff.mpr member)
  | focus beforeBlock afterBlock occurrence _ _ _ =>
    apply preserve_block before
    intro term member
    have same := List.mem_singleton.mp member
    subst term
    exact (before _ (by simp only [List.mem_append, List.mem_singleton, or_true, true_or])).follow
      (.single occurrence)
  | split beforeBlock afterBlock chain =>
    apply preserve_block before
    intro term member
    rcases List.mem_cons.mp member with same | second
    · subst term
      exact HasKernelOrigin.ofKernel _ chain.supported.2.1
    · have same := List.mem_singleton.mp second
      subst term
      exact HasKernelOrigin.ofKernel _ chain.supported.2.2
  | merge beforeBlock afterBlock chain =>
    apply preserve_block before
    intro term member
    have same := List.mem_singleton.mp member
    subst term
    exact HasKernelOrigin.ofKernel _ chain.supported.1

theorem weight_eq {source target : List (Term profiles)} (move : StrictProductMove demand source target) :
    (source.map Term.outcomeWeight).sum = (target.map Term.outcomeWeight).sum := by
  cases move with
  | perm order =>
    induction order with
    | nil => rfl
    | cons first _ ih => simp only [List.map_cons, List.sum_cons, ih]
    | swap first second rest => simp only [List.map_cons, List.sum_cons, Int.add_left_comm]
    | trans _ _ leftIH rightIH => exact leftIH.trans rightIH
  | focus before after occurrence _ _ _ =>
    simp only [List.map_append, List.sum_append_int, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, Term.outcomeWeight_eq_of_grade occurrence.outcomeGrade_eq]
  | split before after chain | merge before after chain =>
    simp only [List.map_append, List.sum_append_int, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, chain.weight_split]

private theorem filter_split (chain : StrictChain profiles demand) (before after : List (Term profiles)) :
    let source := (before ++ [chain.source] ++ after).filter Term.productive
    let target := (before ++ [chain.first, chain.second] ++ after).filter Term.productive
    source = target ∨ StrictProductMove demand source target := by
  dsimp only
  cases first : chain.first.productive <;> cases second : chain.second.productive
  · rw [chain.source_eq_second_of_empty_first first]
    simp only [List.filter_append, List.filter_cons, List.filter_nil, first, second, Bool.false_eq_true, if_false]
    exact .inl trivial
  · rw [chain.source_eq_second_of_empty_first first]
    simp only [List.filter_append, List.filter_cons, List.filter_nil, first, second, Bool.false_eq_true, if_false, if_true]
    exact .inl trivial
  · rw [chain.source_eq_first_of_empty_second second]
    simp only [List.filter_append, List.filter_cons, List.filter_nil, first, second, Bool.false_eq_true, if_false, if_true]
    exact .inl trivial
  · simp only [List.filter_append, List.filter_cons, List.filter_nil,
      chain.source_productive_of_first first, first, second, if_true]
    exact .inr (.split _ _ chain)

/-- One uncompressed move becomes either literal identity or one
productive move. In particular, elision does not create any new rule. -/
theorem productiveProjection {source target : List (Term profiles)} (move : StrictProductMove demand source target) :
    source.filter Term.productive = target.filter Term.productive ∨
      StrictProductMove demand (source.filter Term.productive) (target.filter Term.productive) := by
  cases move with
  | perm order => exact .inr (.perm (order.filter _))
  | focus before after occurrence sourceFactor targetFactor accepted =>
    have same := Term.productive_eq_of_grade occurrence.outcomeGrade_eq
    cases productive : occurrence.right.productive
    · simp only [List.filter_append, List.filter_cons, List.filter_nil, same, productive, Bool.false_eq_true, if_false]
      exact .inl trivial
    · simp only [List.filter_append, List.filter_cons, List.filter_nil, same, productive, if_true]
      exact .inr (.focus _ _ occurrence sourceFactor targetFactor accepted)
  | split before after chain => exact filter_split chain before after
  | merge before after chain =>
    exact (filter_split chain before after).elim (fun same => .inl same.symm) (fun other => .inr other.symm)

end StrictProductMove

namespace StrictProductRun

theorem origins {first last : List (Term profiles)} (run : StrictProductRun demand first last)
    (initial : ∀ term ∈ first, HasKernelOrigin demand term) :
    ∀ term ∈ last, HasKernelOrigin demand term := by
  induction run with
  | nil => exact initial
  | cons move _ ih => exact ih (move.origins initial)

theorem weight_eq {first last : List (Term profiles)} (run : StrictProductRun demand first last) :
    (first.map Term.outcomeWeight).sum = (last.map Term.outcomeWeight).sum := by
  induction run with
  | nil => rfl
  | cons move _ ih => exact move.weight_eq.trans ih

theorem productive_length_bound (factors : List (Term profiles))
    (origins : ∀ term ∈ factors, HasKernelOrigin demand term) :
    ((factors.filter Term.productive).length : Int) ≤ (factors.map Term.outcomeWeight).sum := by
  induction factors with
  | nil => exact Int.le_refl _
  | cons first rest ih =>
    have head := (origins first (.head _)).weight_lower
    have tail := ih (fun term member => origins term (.tail _ member))
    cases productive : first.productive <;>
      simp only [List.filter_cons, productive, Bool.false_eq_true, if_false, if_true,
        List.map_cons, List.sum_cons, List.length_cons, Int.natCast_succ] at head ⊢ <;> omega

/-- Every prefix from a checked literal source has at most one productive
factor per observed vertex. The same bound applies at its endpoint, even
if the actual checked tree has arbitrarily many empty branches. -/
theorem width_bound {current : Kernel S} {last : List (Term profiles)}
    (run : StrictProductRun demand [.kernel demand current] last)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    (last.filter Term.productive).length ≤ S.count := by
  have origins := run.origins (fun term member => by
    rw [List.mem_singleton.mp member]
    exact HasKernelOrigin.ofKernel current supported)
  have length := productive_length_bound last origins
  have weight := run.weight_eq
  change (Term.kernel demand current).outcomeWeight + 0 = _ at weight
  rw [Int.add_zero] at weight
  have initial := (Term.outcomeWeight_kernel_bounds demand current).2
  omega

end StrictProductRun


/-- The state invariant is stored at every vertex of the compressed run.
The list is a representative of the multiset. Its order can change only
via an explicit permutation move. -/
inductive BoundedStrictProductRun (demand : Demand profiles) :
    List (Term profiles) → List (Term profiles) → Prop where
  | nil {factors : List (Term profiles)} (width : factors.length ≤ S.count)
      (productive : ∀ term ∈ factors, term.productive = true) :
      BoundedStrictProductRun demand factors factors
  | cons {first next last : List (Term profiles)} (width : first.length ≤ S.count)
      (productive : ∀ term ∈ first, term.productive = true)
      (step : StrictProductMove demand first next) (rest : BoundedStrictProductRun demand next last) :
      BoundedStrictProductRun demand first last

namespace BoundedStrictProductRun

theorem toRun {first last : List (Term profiles)} (run : BoundedStrictProductRun demand first last) :
    StrictProductRun demand first last := by
  induction run with
  | nil => exact .nil _
  | cons _ _ step _ ih => exact .cons step ih

end BoundedStrictProductRun

namespace StrictProductRun

private theorem project_of_weight_bound {first last : List (Term profiles)}
    (run : StrictProductRun demand first last)
    (origins : ∀ term ∈ first, HasKernelOrigin demand term)
    (weight : (first.map Term.outcomeWeight).sum ≤ (S.count : Int)) :
    BoundedStrictProductRun demand (first.filter Term.productive) (last.filter Term.productive) := by
  induction run with
  | nil =>
    have width := productive_length_bound _ origins
    exact .nil (by omega) (fun term member => (List.mem_filter.mp member).2)
  | cons move _ ih =>
    have rest := ih (move.origins origins) (move.weight_eq ▸ weight)
    rcases move.productiveProjection with same | projected
    · exact same ▸ rest
    · have width := productive_length_bound _ origins
      exact .cons (by omega) (fun term member => (List.mem_filter.mp member).2) projected rest

/-- The productive projection has the uniform width bound at every
intermediate state, starting from the actual checked source kernel. -/
theorem boundedProjection (current : Kernel S) {last : List (Term profiles)}
    (run : StrictProductRun demand [.kernel demand current] last)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    BoundedStrictProductRun demand (([.kernel demand current] : List (Term profiles)).filter Term.productive)
      (last.filter Term.productive) := by
  apply run.project_of_weight_bound
  · intro term member
    rw [List.mem_singleton.mp member]
    exact HasKernelOrigin.ofKernel current supported
  · simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] using
      (Term.outcomeWeight_kernel_bounds demand current).2

end StrictProductRun


/-- Every factor suppressed at a vertex of a checked trace from a literal
kernel has an explicit supported exit to a literal empty-outcome kernel.
Applying this theorem to a prefix certifies the omissions at that prefix. -/
theorem RewriteTrace.omittedFactorExit {current : Kernel S} {last factor : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last)
    (accepted : trace.check demand = true) (member : factor ∈ last.strictFactors)
    (omitted : factor.productive = false) :
    ∃ origin : Kernel S, origin.outcome = NodeSet.empty ∧
      ∃ exit : RewriteTrace profiles factor (.kernel demand origin), exit.check demand = true := by
  have supported := ((trace.check_iff_first demand).mp accepted).2
  have origin := (trace.strictProductRun demand accepted).origins (fun term atSource => by
    change term ∈ [Term.kernel demand current] at atSource
    rw [List.mem_singleton.mp atSource]
    exact HasKernelOrigin.ofKernel current supported) factor member
  exact origin.emptyExit omitted

end Thesis.Causality.NativeDemandEncoding
