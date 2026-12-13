import Thesis.CausalTransport.NativeTerminalFactorization

/-!
# Short terminal factor histories

Cut at the first literal split and charge the rest of the derivation to
its factor histories. The productive origins stay in the literal product
closure. Every zero-outcome factor retains a checked origin of its own.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalProductHistories

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding
  KernelReachKey FiniteRuleClosure KernelReachRules KernelReachCatalogue

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

/-- Track the cost of each factor's history separately. A list of two or
more factors has spent at least one step outside each such history. -/
def OriginsWithin (demand : Demand profiles) (spent : Nat) (factors : List (Term profiles)) : Prop :=
  ∀ term ∈ factors, ∃ current : Kernel S, NodeSet.Disjoint current.action current.condition ∧
    ∃ trace : RewriteTrace profiles (.kernel demand current) term,
      trace.check demand = true ∧ trace.length ≤ spent ∧
      (1 < factors.length → trace.length < spent)

private theorem retain {spent : Nat} {factors target : List (Term profiles)}
    (known : OriginsWithin demand spent factors) (term : Term profiles) (member : term ∈ factors) :
    ∃ current : Kernel S, NodeSet.Disjoint current.action current.condition ∧
      ∃ trace : RewriteTrace profiles (.kernel demand current) term,
        trace.check demand = true ∧ trace.length ≤ spent + 1 ∧
        (1 < target.length → trace.length < spent + 1) := by
  obtain ⟨current, disjoint, trace, checked, bound, _⟩ := known term member
  have strict := Nat.lt_succ_of_le bound
  exact ⟨current, disjoint, trace, checked, Nat.le_of_lt strict, fun _ => strict⟩

private theorem replaceBlock {spent : Nat} {before after source target : List (Term profiles)}
    (known : OriginsWithin demand spent (before ++ source ++ after))
    (changed : ∀ term ∈ target,
      ∃ current : Kernel S, NodeSet.Disjoint current.action current.condition ∧
        ∃ trace : RewriteTrace profiles (.kernel demand current) term,
          trace.check demand = true ∧ trace.length ≤ spent + 1 ∧
          (1 < (before ++ target ++ after).length → trace.length < spent + 1)) :
    OriginsWithin demand (spent + 1) (before ++ target ++ after) := by
  intro term member
  rcases List.mem_append.mp member with inPrefix | inSuffix
  · rcases List.mem_append.mp inPrefix with inBefore | inTarget
    · exact retain known term (List.mem_append_left _ (List.mem_append_left _ inBefore))
    · exact changed term inTarget
  · exact retain known term (List.mem_append_right _ inSuffix)

private theorem reset {spent : Nat} {target : List (Term profiles)} (current : Kernel S)
    (disjoint : NodeSet.Disjoint current.action current.condition)
    (supported : check profiles (.kernel current) demand = true) :
    ∃ origin : Kernel S, NodeSet.Disjoint origin.action origin.condition ∧
      ∃ trace : RewriteTrace profiles (.kernel demand origin) (.kernel demand current),
        trace.check demand = true ∧ trace.length ≤ spent + 1 ∧
        (1 < target.length → trace.length < spent + 1) := by
  let history := FactorHistory.start current supported
  exact ⟨current, disjoint, history.trace, history.checked, Nat.zero_le _, fun _ => Nat.zero_lt_succ _⟩

theorem advance {spent : Nat} {first last : List (Term profiles)}
    (step : StrictProductMove demand first last) (known : OriginsWithin demand spent first) :
    OriginsWithin demand (spent + 1) last := by
  cases step with
  | perm order => exact fun term member => retain known term (order.mem_iff.mpr member)
  | focus before after occurrence _ _ _ =>
    apply replaceBlock known
    intro term member
    rw [List.mem_singleton.mp member]
    have touched : occurrence.left ∈ before ++ [occurrence.left] ++ after :=
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨current, disjoint, history, checked, bound, short⟩ := known _ touched
    let updated := history.append (.single occurrence)
    have cost : updated.length = history.length + 1 := history.length_append _
    have widths : (before ++ [occurrence.left] ++ after).length =
        (before ++ [occurrence.right] ++ after).length := by
      simp only [List.length_append, List.length_cons, List.length_nil]
    refine ⟨current, disjoint, updated, (history.check_append _ _).trans checked, ?_, ?_⟩
    · rw [cost]
      exact Nat.succ_le_succ bound
    · intro many
      rw [cost]
      exact Nat.succ_lt_succ (short (widths.symm ▸ many))
  | split before after chain =>
    apply replaceBlock known
    intro term member
    rcases List.mem_cons.mp member with first | second
    · rw [first]
      exact reset chain.firstKernel (NodeSet.disjoint_union_of chain.disjoint.xz chain.disjoint.xw)
        chain.supported.2.1
    · rw [List.mem_singleton.mp second]
      exact reset chain.secondKernel chain.disjoint.xw chain.supported.2.2
  | merge before after chain =>
    apply replaceBlock known
    intro term member
    rw [List.mem_singleton.mp member]
    exact reset chain.sourceKernel chain.disjoint.xw chain.supported.1

theorem traceOrigins {first last : Term profiles} (trace : RewriteTrace profiles first last)
    (checked : trace.check demand = true) (spent : Nat) (known : OriginsWithin demand spent first.strictFactors) :
    OriginsWithin demand (spent + trace.length) last.strictFactors := by
  induction trace generalizing spent with
  | nil => exact known
  | cons occurrence rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    rw [show spent + (RewriteTrace.cons occurrence rest).length = spent + 1 + rest.length by
      change spent + (rest.length + 1) = spent + 1 + rest.length
      omega]
    exact ih tail (spent + 1) (advance (StrictProductMove.ofOccurrence occurrence head) known)

theorem factorsPositive (term : Term profiles) : 0 < term.strictFactors.length := by
  induction term <;> try exact Nat.zero_lt_succ 0
  case multiply _ _ _ first second =>
    simp only [Term.strictFactors, List.length_append]
    omega

private theorem singleFactor {term factor : Term profiles} (literal : term.strictFactors = [factor]) :
    term = factor := by
  cases term <;> try exact (List.cons.inj literal).1
  case multiply requested left right =>
    have leftPositive := factorsPositive left
    have rightPositive := factorsPositive right
    have size := congrArg List.length literal
    simp only [Term.strictFactors, List.length_append, List.length_cons, List.length_nil] at size
    exfalso
    omega

private theorem twoFactors {term : Term profiles} {a b : Term profiles}
    (factors : term.strictFactors = [a, b]) :
    term = .multiply term.demand a b := by
  cases term <;> try cases factors
  case multiply requested left right =>
    change left.strictFactors ++ right.strictFactors = [a, b] at factors
    have leftPositive := factorsPositive left
    have rightPositive := factorsPositive right
    have size := congrArg List.length factors
    simp only [List.length_append, List.length_cons, List.length_nil] at size
    have one : left.strictFactors.length = 1 := by omega
    have firstList : ∃ factor, left.strictFactors = [factor] := by
      cases shape : left.strictFactors with
      | nil =>
        rw [shape] at one
        exact False.elim (Nat.succ_ne_zero 0 one.symm)
      | cons factor tail =>
        cases tail with
        | nil => exact ⟨factor, rfl⟩
        | cons next rest =>
          rw [shape, List.length_cons, List.length_cons] at one
          exfalso
          omega
    obtain ⟨factor, shape⟩ := firstList
    rw [shape] at factors
    obtain ⟨equal, tail⟩ := List.cons.inj factors
    rw [singleFactor (shape.trans (congrArg (· :: []) equal)), singleFactor tail]
    rfl

private theorem stepFromOne {first last : List (Term profiles)}
    (step : StrictProductMove demand first last) (one : first.length = 1) :
    last.length = 1 ∨ ∃ chain : StrictChain profiles demand,
      first = [chain.source] ∧ last = [chain.first, chain.second] := by
  cases step with
  | perm order => exact Or.inl (order.length_eq.symm.trans one)
  | focus before after occurrence _ _ _ =>
    exact Or.inl (by simpa only [List.length_append, List.length_cons, List.length_nil] using one)
  | split before after chain =>
    simp only [List.length_append, List.length_cons, List.length_nil] at one
    have beforeNil : before = [] := by
      cases before with
      | nil => rfl
      | cons head rest => simp only [List.length_cons] at one; omega
    have afterNil : after = [] := by
      cases after with
      | nil => rfl
      | cons head rest => simp only [List.length_cons] at one; omega
    exact Or.inr ⟨chain, by rw [beforeNil, afterNil]; rfl, by rw [beforeNil, afterNil]; rfl⟩
  | merge before after chain =>
    simp only [List.length_append, List.length_cons, List.length_nil] at one
    exfalso
    omega

/-- Cut at the first increase from one factor. The actual literal prefix
is discharged by the existing kernel closure. Every factor history
extracted from the tail then has a strictly smaller budget. -/
theorem firstSplit {first last : Term profiles} (trace : RewriteTrace profiles first last)
    (checked : trace.check demand = true) (one : first.strictFactors.length = 1)
    (many : 1 < last.strictFactors.length) :
    ∃ chain : StrictChain profiles demand,
      ∃ prefixTrace : RewriteTrace profiles first chain.source,
      ∃ suffixTrace : RewriteTrace profiles (.multiply demand chain.first chain.second) last,
        prefixTrace.check demand = true ∧ suffixTrace.check demand = true ∧
        prefixTrace.length + 1 + suffixTrace.length = trace.length := by
  induction trace with
  | nil => exact False.elim (Nat.lt_irrefl _ (one ▸ many))
  | cons occurrence rest ih =>
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp checked
    rcases stepFromOne (StrictProductMove.ofOccurrence occurrence head) one with stays | split
    · obtain ⟨chain, prefixTrace, suffixTrace, prefixChecked, suffixChecked, size⟩ := ih tail stays many
      refine ⟨chain, .cons occurrence prefixTrace, suffixTrace, ?_, suffixChecked, ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨head, prefixChecked⟩
      · change prefixTrace.length + 1 + 1 + suffixTrace.length = rest.length + 1
        omega
    · obtain ⟨chain, source, target⟩ := split
      have sourceShape := singleFactor source
      have targetShape := twoFactors target
      have actual := (congrArg Term.demand ((Term.checkAnnotations_exact ..).mp
        (occurrence.target_checks_of_check demand head).1)).symm
      rw [Term.demand_encode] at actual
      rw [actual] at targetShape
      let suffixTrace := rest.reindex targetShape rfl
      refine ⟨chain, (RewriteTrace.nil occurrence.left).reindex rfl sourceShape, suffixTrace, ?_, ?_, ?_⟩
      · rw [RewriteTrace.check_reindex]
        exact (RewriteTrace.check_iff_first ..).mpr (Bool.and_eq_true_iff.mp head)
      · exact (rest.check_reindex ..).trans tail
      · simp only [suffixTrace, RewriteTrace.length_reindex, RewriteTrace.length, Nat.zero_add]
        omega

private theorem chainKnown {current : Kernel S} (chain : StrictChain profiles demand)
    {table : Table (Witness (profiles := profiles))} (closed : Closed (rules profiles) table)
    (source : chain.source.productive = true)
    (entered : present table (.product demand current [chain.sourceKernel]) = true) :
    present table (.product demand current
      (([FactorHistory.start chain.firstKernel chain.supported.2.1,
        FactorHistory.start chain.secondKernel chain.supported.2.2]).filter
          (fun history => history.current.productive) |>.map FactorHistory.origin)) = true := by
  have size : ([chain.first, chain.second].filter Term.productive).length ≤ S.count := by
    have known : ∀ term ∈ [chain.first, chain.second], HasKernelOrigin demand term := by
      intro term member
      rcases List.mem_cons.mp member with left | right
      · exact left.symm ▸ HasKernelOrigin.ofKernel chain.firstKernel chain.supported.2.1
      · exact (List.mem_singleton.mp right).symm ▸
          HasKernelOrigin.ofKernel chain.secondKernel chain.supported.2.2
    have charge := StrictProductRun.productive_length_bound _ known
    have weight := (Term.outcomeWeight_kernel_bounds demand chain.sourceKernel).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
      ← chain.weight_split] at charge
    exact Int.ofNat_le.mp (Int.le_trans charge weight)
  have widthOne := productive_has_width (current := chain.sourceKernel) source
  have finishLeft : (FactorHistory.start chain.firstKernel chain.supported.2.1).current = chain.first := rfl
  have finishRight : (FactorHistory.start chain.secondKernel chain.supported.2.2).current = chain.second := rfl
  simp only [List.filter_cons, List.filter_nil, finishLeft, finishRight] at size ⊢
  cases a : chain.first.productive <;> cases b : chain.second.productive <;>
    simp only [a, b, Bool.false_eq_true, if_false, if_true, List.map_cons, List.map_nil, FactorHistory.start] at size ⊢
  · have same := congrArg Term.productive (chain.source_eq_second_of_empty_first a)
    exact False.elim (Bool.noConfusion (source.symm.trans (same.trans b)))
  · have same : chain.sourceKernel = chain.secondKernel :=
      (Term.kernel.inj (chain.source_eq_second_of_empty_first a)).2
    rw [← same]
    exact entered
  · have same : chain.sourceKernel = chain.firstKernel :=
      (Term.kernel.inj (chain.source_eq_first_of_empty_second b)).2
    rw [← same]
    exact entered
  · have run : KernelProductRun demand (fun a b => present table (.literal demand a b) = true)
        [chain.sourceKernel] [chain.firstKernel, chain.secondKernel] :=
      .cons widthOne (.split [] [] chain) (.nil size)
    exact run.closed closed current entered

/-- The first split exposes a literal from which both terminal lists can
be replayed. Its disjointness comes from the actual checked chain, rather
than an added hypothesis on the incoming literal. -/
theorem firstSplitCarrier (chain : StrictChain profiles demand) :
    FourWayDisjoint chain.sourceKernel.action chain.sourceKernel.outcome
      NodeSet.empty chain.sourceKernel.condition := by
  refine ⟨NodeSet.disjoint_union_of chain.disjoint.xy chain.disjoint.xz,
    ?_, chain.disjoint.xw, ?_, NodeSet.disjoint_union_left_of chain.disjoint.yw chain.disjoint.zw, ?_⟩
  · intro node _
    rfl
  · intro node _
    rfl
  · intro node absent
    change false = true at absent
    cases absent

/-- In a product exit from a productive literal, the first split yields a
carrier and productive histories with a witnessed literal product
prefix. Their maximum length is strictly below the full trace length. -/
theorem shorterProductiveHistories {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (many : 1 < last.strictFactors.length) (productive : (Term.kernel demand current).productive = true)
    {table : Table (Witness (profiles := profiles))} (closed : Closed (rules profiles) table) :
    ∃ chain : StrictChain profiles demand,
      ∃ prefixTrace : RewriteTrace profiles (.kernel demand current) chain.source,
        prefixTrace.check demand = true ∧
        ∃ histories : List (FactorHistory demand),
          histories.map FactorHistory.current = last.strictFactors.filter Term.productive ∧
          (∀ history ∈ histories, history.trace.length < trace.length) ∧
          present table (.product demand chain.sourceKernel (histories.map FactorHistory.origin)) = true := by
  obtain ⟨chain, prefixTrace, suffixTrace, prefixChecked, suffixChecked, size⟩ :=
    firstSplit trace checked rfl many
  have source : chain.source.productive = true :=
    (Term.productive_eq_of_grade prefixTrace.outcomeGrade_eq).symm.trans productive
  have width := productive_has_width (current := chain.sourceKernel) source
  have self := closeZero closed (reflexive_mem demand chain.sourceKernel chain.supported.1) rfl
  have entered := closeOne closed (startProduct_mem demand chain.sourceKernel width) rfl self
  let seeds := [FactorHistory.start chain.firstKernel chain.supported.2.1,
    FactorHistory.start chain.secondKernel chain.supported.2.2].filter (fun history => history.current.productive)
  have installed : present table (.product demand chain.sourceKernel (seeds.map FactorHistory.origin)) = true :=
    chainKnown chain closed source entered
  have matched : seeds.map FactorHistory.current =
      (.multiply demand chain.first chain.second : Term profiles).strictFactors.filter Term.productive := by
    change seeds.map FactorHistory.current = [chain.first, chain.second].filter Term.productive
    unfold seeds
    have finishLeft : (FactorHistory.start chain.firstKernel chain.supported.2.1).current = chain.first := rfl
    have finishRight : (FactorHistory.start chain.secondKernel chain.supported.2.2).current = chain.second := rfl
    cases a : chain.first.productive <;> cases b : chain.second.productive <;>
      simp only [List.filter_cons, List.filter_nil, finishLeft, finishRight, a, b,
        Bool.false_eq_true, if_false, if_true, List.map_cons, List.map_nil]
  have seedLengths : ∀ history ∈ seeds, history.trace.length ≤ 0 := by
    intro history member
    rcases List.mem_cons.mp (List.mem_filter.mp member).1 with same | tail
    · rw [same]
      exact Nat.le_refl 0
    · rw [List.mem_singleton.mp tail]
      exact Nat.le_refl 0
  have origins : ∀ term ∈ [chain.first, chain.second], HasKernelOrigin demand term := by
    intro term member
    rcases List.mem_cons.mp member with left | right
    · exact left.symm ▸ HasKernelOrigin.ofKernel chain.firstKernel chain.supported.2.1
    · exact (List.mem_singleton.mp right).symm ▸
        HasKernelOrigin.ofKernel chain.secondKernel chain.supported.2.2
  have weight : ([chain.first, chain.second].map Term.outcomeWeight).sum ≤ (S.count : Int) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, ← chain.weight_split]
    exact (Term.outcomeWeight_kernel_bounds demand chain.sourceKernel).2
  have projected := suffixTrace.countedProductProjection suffixChecked origins weight
  obtain ⟨histories, lastEq, bounded, prefixRun⟩ :=
    projected.factorize (relation := fun a b => present table (.literal demand a b) = true)
      0 seeds matched seedLengths (fun a b proof accepted _ => closed_of_trace closed a b proof accepted)
  refine ⟨chain, prefixTrace, prefixChecked, histories, lastEq, ?_,
    prefixRun.closed closed chain.sourceKernel installed⟩
  intro history member
  have length := bounded history member
  omega

private theorem collectEmptyHistories (terms : List (Term profiles)) (budget : Nat)
    (known : ∀ term ∈ terms, term.productive = false →
      ∃ origin : Kernel S, origin.outcome = NodeSet.empty ∧
        NodeSet.Disjoint origin.action origin.condition ∧
        ∃ trace : RewriteTrace profiles (.kernel demand origin) term,
          trace.check demand = true ∧ trace.length < budget) :
    ∃ histories : List (FactorHistory demand),
      histories.map FactorHistory.current = terms.filter (fun term => !term.productive) ∧
      ∀ history ∈ histories, history.origin.outcome = NodeSet.empty ∧
        NodeSet.Disjoint history.origin.action history.origin.condition ∧ history.trace.length < budget := by
  induction terms with
  | nil => exact ⟨[], rfl, fun _ absent => False.elim (List.not_mem_nil absent)⟩
  | cons term rest ih =>
    obtain ⟨suffix, exactSuffix, suffixKnown⟩ := ih
      (fun term member => known term (List.mem_cons_of_mem _ member))
    cases productive : term.productive
    · obtain ⟨origin, empty, disjoint, trace, checked, shorter⟩ := known term List.mem_cons_self productive
      let head : FactorHistory demand := ⟨origin, term, trace, checked⟩
      refine ⟨head :: suffix, ?_, ?_⟩
      · simp only [List.map_cons, head, exactSuffix, List.filter_cons, productive, Bool.not_false, if_true]
      · intro history member
        rcases List.mem_cons.mp member with same | tail
        · rw [same]
          exact ⟨empty, disjoint, shorter⟩
        · exact suffixKnown history tail
    · exact ⟨suffix, by
        simp only [List.filter_cons, productive, Bool.not_true, Bool.false_eq_true, if_false]
        exact exactSuffix, suffixKnown⟩

private theorem originsAtSplit (chain : StrictChain profiles demand) :
    OriginsWithin demand 1 (Term.multiply demand chain.first chain.second).strictFactors := by
  intro term member
  change term ∈ [chain.first, chain.second] at member
  rcases List.mem_cons.mp member with first | second
  · rw [first]
    exact reset chain.firstKernel (NodeSet.disjoint_union_of chain.disjoint.xz chain.disjoint.xw)
      chain.supported.2.1
  · rw [List.mem_singleton.mp second]
    exact reset chain.secondKernel chain.disjoint.xw chain.supported.2.2

private theorem emptyHistoriesFromSplit (chain : StrictChain profiles demand) {last : Term profiles}
    (tail : RewriteTrace profiles (.multiply demand chain.first chain.second) last)
    (checked : tail.check demand = true) (many : 1 < last.strictFactors.length)
    (budget : Nat) (room : 1 + tail.length ≤ budget) :
    ∃ histories : List (FactorHistory demand),
      histories.map FactorHistory.current = last.strictFactors.filter (fun term => !term.productive) ∧
      ∀ history ∈ histories, history.origin.outcome = NodeSet.empty ∧
        NodeSet.Disjoint history.origin.action history.origin.condition ∧ history.trace.length < budget := by
  have available := traceOrigins tail checked 1 (originsAtSplit chain)
  apply collectEmptyHistories
  intro term member isEmpty
  obtain ⟨origin, disjoint, localTrace, localChecked, _, short⟩ := available term member
  have originEmpty := Term.empty_outcome_of_not_productive _ _
    ((Term.productive_eq_of_grade localTrace.outcomeGrade_eq).trans isEmpty)
  exact ⟨origin, originEmpty, disjoint, localTrace, localChecked, Nat.lt_of_lt_of_le (short many) room⟩

/-- Every omitted zero-outcome factor can be recovered in its original
order. Starting at the first split supplies disjoint literal origins
and a strict cost bound even if the original literal overlaps. -/
theorem shorterEmptyHistories {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last)
    (checked : trace.check demand = true) (many : 1 < last.strictFactors.length) :
    ∃ histories : List (FactorHistory demand),
      histories.map FactorHistory.current = last.strictFactors.filter (fun term => !term.productive) ∧
      ∀ history ∈ histories, history.origin.outcome = NodeSet.empty ∧
        NodeSet.Disjoint history.origin.action history.origin.condition ∧ history.trace.length < trace.length := by
  obtain ⟨chain, prefixTrace, suffixTrace, prefixChecked, suffixChecked, size⟩ :=
    firstSplit trace checked rfl many
  exact emptyHistoriesFromSplit chain suffixTrace suffixChecked many _ (by omega)

/-- In the all-empty case, reconstruct the entire nonempty terminal
list, with a checked carrier reached by an actual prefix. Discarding the
whole list and using the canonical unit would lose support information. -/
theorem emptySourceProductExit {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (many : 1 < last.strictFactors.length) (empty : (Term.kernel demand current).productive = false) :
    ∃ chain : StrictChain profiles demand,
      ∃ prefixTrace : RewriteTrace profiles (.kernel demand current) chain.source,
        prefixTrace.check demand = true ∧
        ∃ histories : List (FactorHistory demand), histories ≠ [] ∧
          histories.map FactorHistory.current = last.strictFactors ∧
          ∀ history ∈ histories, history.origin.outcome = NodeSet.empty ∧
            NodeSet.Disjoint history.origin.action history.origin.condition ∧ history.trace.length < trace.length := by
  have zeroWeight : (Term.kernel demand current).outcomeWeight = 0 := by
    change ((List.finRange S.count).map (fun i => ProbabilityTerm.outcomeIndicator current.outcome i)).sum = 0
    rw [Term.empty_outcome_of_not_productive _ _ empty]
    generalize List.finRange S.count = indices
    change (indices.map (fun _ => (0 : Int))).sum = 0
    induction indices with
    | nil => rfl
    | cons first rest ih =>
      simp only [List.map_cons, List.sum_cons, Int.zero_add, ih]
  have sourceSupported := (trace.check_iff_first demand |>.mp checked).2
  have rawRun := trace.strictProductRun demand checked
  have rawOrigins := rawRun.origins (fun term member => by
    change term ∈ [Term.kernel demand current] at member
    rw [List.mem_singleton.mp member]
    exact HasKernelOrigin.ofKernel current sourceSupported)
  have finalWeight := rawRun.weight_eq
  change (Term.kernel demand current).outcomeWeight + 0 = _ at finalWeight
  rw [Int.add_zero, zeroWeight] at finalWeight
  have count := StrictProductRun.productive_length_bound _ rawOrigins
  rw [← finalWeight] at count
  have eachEmpty : ∀ term ∈ last.strictFactors, term.productive = false := by
    intro term member
    cases productive : term.productive
    · rfl
    · have kept : term ∈ last.strictFactors.filter Term.productive := List.mem_filter.mpr ⟨member, productive⟩
      have lower := List.length_pos_of_mem kept
      exfalso
      omega
  have full : last.strictFactors.filter (fun term => !term.productive) = last.strictFactors :=
    List.filter_eq_self.mpr (fun term member => by rw [eachEmpty term member]; rfl)
  obtain ⟨chain, prefixTrace, suffixTrace, prefixChecked, suffixChecked, size⟩ :=
    firstSplit trace checked rfl many
  obtain ⟨histories, shape, info⟩ :=
    emptyHistoriesFromSplit chain suffixTrace suffixChecked many trace.length (by omega)
  rw [full] at shape
  refine ⟨chain, prefixTrace, prefixChecked, histories, ?_, shape, info⟩
  intro absent
  rw [absent] at shape
  have length := congrArg List.length shape
  change 0 = last.strictFactors.length at length
  omega

end Thesis.Causality.NativeDemandEncoding.TerminalProductHistories
