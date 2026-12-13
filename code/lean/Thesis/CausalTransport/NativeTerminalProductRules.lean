import Thesis.CausalTransport.NativeTerminalProductHistories
import Thesis.CausalTransport.NativeTerminalProductReplay
import Thesis.CausalTransport.NativeTerminalSummaryCompression
import Thesis.CausalTransport.NativeTerminalSummaryKeys

/-!
# Strict-product terminal inference rules

Every row reconstructs a checked trace from the supplied child
witnesses. The literal product prefix accounts for productive factors.
Zero-outcome factors use the checked unit construction. Their number is
bounded by the number of coordinates in the complete support state.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalProductRules

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding FiniteRuleClosure NativeTargetRecognition
  TerminalSummaryKeys TerminalProductHistories TerminalSummaryCompression
  TerminalProductReplay

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

def productState (pattern : S.Assignment → Bool) (demand : Demand profiles) : List (State profiles) → State profiles
  | [] => summarize pattern (Term.strictProduct demand [])
  | [first] => first
  | first :: second :: rest => State.multiply demand first (productState pattern demand (second :: rest))

theorem productState_exact (pattern : S.Assignment → Bool) (demand : Demand profiles)
    (terms : List (Term profiles)) :
    productState pattern demand (terms.map (summarize pattern)) = summarize pattern (Term.strictProduct demand terms) := by
  induction terms with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => rfl
    | cons second tail =>
      change State.multiply demand (summarize pattern first) (productState pattern demand ((second :: tail).map (summarize pattern))) =
        State.multiply demand (summarize pattern first) (summarize pattern (Term.strictProduct demand (second :: tail)))
      rw [ih]

private def takePremises (pattern : S.Assignment → Bool) (first second : List (Key profiles)) :
    Premises (Witness pattern) (first ++ second) → Premises (Witness pattern) first × Premises (Witness pattern) second :=
  match first with
  | [] => fun witnesses => ⟨.nil, witnesses⟩
  | _ :: keys => fun
    | .cons witness others =>
      let parts := takePremises pattern keys second others
      ⟨.cons witness parts.1, parts.2⟩

private structure Histories (pattern : S.Assignment → Bool) (demand : Demand profiles) (keys : List (Key profiles)) where
  values : List (FactorHistory demand)
  origins : values.map FactorHistory.origin = keys.map Key.source
  states : values.map (fun history => summarize pattern history.current) = keys.map Key.terminal

private def readHistories (pattern : S.Assignment → Bool) (demand : Demand profiles)
    {keys : List (Key profiles)} (witnesses : Premises (Witness pattern) keys)
    (aligned : ∀ key ∈ keys, key.terminal.demand = demand) : Histories pattern demand keys :=
  match witnesses with
  | .nil => ⟨[], rfl, rfl⟩
  | .cons (key := key) first rest =>
    let tail := readHistories pattern demand rest (fun key member => aligned key (List.mem_cons_of_mem _ member))
    have same := aligned key List.mem_cons_self
    let trace := first.trace.reindex (congrArg (fun requested => Term.kernel requested key.source) same) rfl
    have checked : trace.check demand = true := by
      simp only [trace, RewriteTrace.check_reindex]
      exact (congrArg first.trace.check same).symm.trans first.checked
    let head : FactorHistory demand := ⟨key.source, first.term, trace, checked⟩
    ⟨head :: tail.values, by simp only [List.map_cons, head, tail.origins],
      by simp only [List.map_cons, head, first.terminal_exact, tail.states]⟩

private theorem origins_nonempty (pattern : S.Assignment → Bool) (bundle : Histories pattern demand keys)
    (nonempty : keys ≠ []) : bundle.values.map FactorHistory.current ≠ [] := by
  intro absent
  have zero := congrArg List.length absent
  have length := congrArg List.length bundle.origins
  simp only [List.length_map, List.length_nil] at zero length
  exact nonempty (List.eq_nil_of_length_eq_zero (length.symm.trans zero))

private theorem emptyHistoryFacts (pattern : S.Assignment → Bool) (bundle : Histories pattern demand keys)
    (originsEmpty : ∀ key ∈ keys, key.source.outcome = NodeSet.empty ∧
      NodeSet.Disjoint key.source.action key.source.condition) :
    ∀ history ∈ bundle.values, history.origin.outcome = NodeSet.empty ∧
      NodeSet.Disjoint history.origin.action history.origin.condition := by
  intro history member
  have origin := List.mem_map_of_mem (f := FactorHistory.origin) member
  rw [bundle.origins] at origin
  obtain ⟨key, listed, same⟩ := List.mem_map.mp origin
  exact same ▸ originsEmpty key listed

structure Layout (demand : Demand profiles) (positives zeros : List (Key profiles)) : Prop where
  aligned : ∀ key ∈ positives ++ zeros, key.terminal.demand = demand
  emptyOrigins : ∀ key ∈ zeros, key.source.outcome = NodeSet.empty ∧
    NodeSet.Disjoint key.source.action key.source.condition

inductive ProductBasis (demand : Demand profiles) (carrier : Kernel S) (zeros : List (Key profiles)) :
    List (Key profiles) → Type where
  | productive {positive : List (Key profiles)} (nonempty : positive ≠ [])
      (witness : KernelReachKey.Witness (.product demand carrier (positive.map Key.source))) :
      ProductBasis demand carrier zeros positive
  | empty (sourceEmpty : carrier.outcome = NodeSet.empty) (nonempty : zeros ≠ []) :
      ProductBasis demand carrier zeros []

private def rebuildProduct (pattern : S.Assignment → Bool) (current carrier : Kernel S)
    (apart : FourWayDisjoint carrier.action carrier.outcome NodeSet.empty carrier.condition)
    (initial : KernelReachKey.Witness (.literal demand current carrier)) (positives zeros : List (Key profiles))
    (layout : Layout demand positives zeros) (basis : ProductBasis demand carrier zeros positives)
    (premises : Premises (Witness pattern) (positives ++ zeros)) :
    Witness pattern ⟨current, productState pattern demand ((positives ++ zeros).map Key.terminal)⟩ := by
  let parts := takePremises pattern positives zeros premises
  let pos := readHistories pattern demand parts.1 (fun key member => layout.aligned key (List.mem_append_left _ member))
  let neg := readHistories pattern demand parts.2 (fun key member => layout.aligned key (List.mem_append_right _ member))
  let terms := (pos.values ++ neg.values).map FactorHistory.current
  have supported := (initial.trace.target_checks_of_check demand initial.checked).2
  have emptyFacts := emptyHistoryFacts pattern neg layout.emptyOrigins
  have sameStates : terms.map (summarize pattern) = (positives ++ zeros).map Key.terminal := by
    unfold terms
    simp only [List.map_append, List.map_map, Function.comp_def, pos.states, neg.states]
  have stateEq : summarize pattern (Term.strictProduct demand terms) =
      productState pattern demand ((positives ++ zeros).map Key.terminal) := by
    rw [← sameStates, productState_exact]
  let joined : RewriteTrace profiles (.kernel demand carrier) (Term.strictProduct demand terms) := by
    cases basis with
    | productive nonempty witness =>
      let left := FactorHistory.finish pos.values (pos.origins.symm ▸ witness)
      exact (replayLists carrier apart supported (pos.values.map FactorHistory.current)
        (origins_nonempty pattern pos nonempty) left neg.values emptyFacts).reindex rfl
        (by simp only [terms, List.map_append])
    | empty sourceEmpty nonempty =>
      have noPos : pos.values = [] := by
        apply List.eq_nil_of_length_eq_zero
        simpa only [List.length_map, List.map_nil, List.length_nil] using congrArg List.length pos.origins
      cases shape : neg.values with
      | nil =>
        have absent : neg.values.map FactorHistory.current = [] := by rw [shape, List.map_nil]
        exact False.elim (origins_nonempty pattern neg nonempty absent)
      | cons first rest =>
        have facts := emptyFacts first (shape.symm ▸ List.mem_cons_self)
        let enter := reachEmptyUnit carrier sourceEmpty apart.xw supported
        let exit := reachEmptyUnit first.origin facts.1 facts.2 ((first.trace.check_iff_first demand).mp first.checked).2
        let left := (enter.append exit.reverse).append first.trace
        exact (replayLists carrier apart supported [first.current] (List.cons_ne_nil _ _) left rest
          (fun history member => emptyFacts history (shape.symm ▸ List.mem_cons_of_mem _ member))).reindex rfl
          (by simp only [terms, noPos, shape, List.nil_append, List.map_cons, List.cons_append])
  let finished := initial.trace.append joined
  have checked : finished.check demand = true := (initial.trace.check_append ..).trans initial.checked
  exact congrArg (Key.mk current) stateEq ▸ witnessOfTrace pattern finished checked

/-- Every premise is a summary key plus an actual witness. Application
works for any witnesses at those keys, including replacement formulas of
different syntax, and uses no summary equality as a causal rewrite. -/
def productRow (pattern : S.Assignment → Bool) (current carrier : Kernel S)
    (apart : FourWayDisjoint carrier.action carrier.outcome NodeSet.empty carrier.condition)
    (initial : KernelReachKey.Witness (.literal demand current carrier)) (positives zeros : List (Key profiles))
    (layout : Layout demand positives zeros) (basis : ProductBasis demand carrier zeros positives) :
    FiniteRuleClosure.Rule (Witness (profiles := profiles) pattern) where
  inputs := positives ++ zeros
  output := ⟨current, productState pattern demand ((positives ++ zeros).map Key.terminal)⟩
  apply := rebuildProduct pattern current carrier apart initial positives zeros layout basis

def zeroLimit (profiles : List (NativeTemplateInstance P)) : Nat :=
  (profiles.length + 1) * S.assignmentEnumeration.length + 2

def carrierCheck (carrier : Kernel S) : Bool :=
  NodeSet.disjointBool carrier.action carrier.outcome &&
    (NodeSet.disjointBool carrier.action carrier.condition && NodeSet.disjointBool carrier.outcome carrier.condition)

theorem carrierCheck_exact (carrier : Kernel S) :
    carrierCheck carrier = true ↔ FourWayDisjoint carrier.action carrier.outcome NodeSet.empty carrier.condition := by
  simp only [carrierCheck, Bool.and_eq_true_iff, NodeSet.disjointBool_eq_true_iff]
  constructor
  · intro ⟨xy, xw, yw⟩
    refine ⟨xy, fun _ _ => rfl, xw, fun _ _ => rfl, yw, ?_⟩
    intro node absent
    change false = true at absent
    cases absent
  · intro apart
    exact ⟨apart.xy, apart.xw, apart.yw⟩

private def layoutCheck (demand : Demand profiles) (positives zeros : List (Key profiles)) : Bool :=
  (positives ++ zeros).all (fun key => decide (key.terminal.demand = demand)) &&
    zeros.all (fun key => NodeSet.isEmpty key.source.outcome &&
      NodeSet.disjointBool key.source.action key.source.condition)

private theorem layoutCheck_exact (demand : Demand profiles) (positives zeros : List (Key profiles)) :
    layoutCheck demand positives zeros = true ↔ Layout demand positives zeros := by
  simp only [layoutCheck, Bool.and_eq_true_iff, List.all_eq_true, decide_eq_true_eq,
    NodeSet.disjointBool_eq_true_iff]
  constructor
  · intro ⟨aligned, empty⟩
    exact ⟨aligned, fun key member =>
      let facts := empty key member
      ⟨NodeSet.eq_empty_of_isEmpty facts.1, facts.2⟩⟩
  · intro layout
    exact ⟨layout.aligned, fun key member =>
      let facts := layout.emptyOrigins key member
      ⟨facts.1.symm ▸ NodeSet.isEmpty_empty, facts.2⟩⟩

/-- Generate a row from a stored literal prefix and bounded, ordered
summary inputs. The populated branch looks up the literal product
prefix. The all-empty branch must retain a real zero-outcome witness. -/
def productRow? (pattern : S.Assignment → Bool) (current carrier : Kernel S)
    (initial : KernelReachKey.Witness (.literal demand current carrier)) (positives zeros : List (Key profiles))
    (literalTable : Table (KernelReachKey.Witness (profiles := profiles))) :
    Option (FiniteRuleClosure.Rule (Witness (profiles := profiles) pattern)) :=
  if apart : carrierCheck carrier = true then
    if aligned : layoutCheck demand positives zeros = true then
      if positives.length ≤ S.count ∧ zeros.length ≤ zeroLimit profiles then
        let carrierOK := (carrierCheck_exact carrier).mp apart
        let layout := (layoutCheck_exact demand positives zeros).mp aligned
        if absent : positives = [] then
          if empty : NodeSet.isEmpty carrier.outcome = true ∧ zeros ≠ [] then
            some (productRow pattern current carrier carrierOK initial positives zeros layout
              (absent.symm ▸ ProductBasis.empty (NodeSet.eq_empty_of_isEmpty empty.1) empty.2))
          else none
        else
          (lookup (.product demand carrier (positives.map Key.source)) literalTable).map fun witness =>
            productRow pattern current carrier carrierOK initial positives zeros layout (.productive absent witness)
      else none
    else none
  else none

/-- Successful rows expose exactly the keys and literal product basis
that a scan needs to reproduce them from stored facts. -/
theorem productRow?_info (pattern : S.Assignment → Bool) (current carrier : Kernel S)
    (initial : KernelReachKey.Witness (.literal demand current carrier)) (positives zeros : List (Key profiles))
    (literalTable : Table (KernelReachKey.Witness (profiles := profiles))) {row}
    (built : productRow? pattern current carrier initial positives zeros literalTable = some row) :
    row.inputs = positives ++ zeros ∧ Layout demand positives zeros ∧
      positives.length ≤ S.count ∧ zeros.length ≤ zeroLimit profiles ∧
      (positives = [] ∨ present literalTable (.product demand carrier (positives.map Key.source)) = true) := by
  unfold productRow? at built
  split at built
  next carrierOK =>
    split at built
    next aligned =>
      have layout := (layoutCheck_exact demand positives zeros).mp aligned
      split at built
      next widths =>
        split at built
        next absent =>
          split at built
          · cases built
            exact ⟨rfl, layout, widths.1, widths.2, Or.inl absent⟩
          · cases built
        next nonempty =>
          cases stored : lookup (.product demand carrier (positives.map Key.source)) literalTable with
          | none =>
            simp only [stored, Option.map_none] at built
            cases built
          | some witness =>
            simp only [stored, Option.map_some, Option.some.injEq] at built
            subst row
            exact ⟨rfl, layout, widths.1, widths.2, Or.inr (by rw [present, stored]; rfl)⟩
      · cases built
    · cases built
  · cases built

private theorem productRow?_build (pattern : S.Assignment → Bool) (current carrier : Kernel S)
    (initial : KernelReachKey.Witness (.literal demand current carrier)) (positives zeros : List (Key profiles))
    (literalTable : Table (KernelReachKey.Witness (profiles := profiles)))
    (apart : FourWayDisjoint carrier.action carrier.outcome NodeSet.empty carrier.condition)
    (layout : Layout demand positives zeros) (fits : positives.length ≤ S.count ∧ zeros.length ≤ zeroLimit profiles)
    (basis : (positives ≠ [] ∧ present literalTable (.product demand carrier (positives.map Key.source)) = true) ∨
      (positives = [] ∧ carrier.outcome = NodeSet.empty ∧ zeros ≠ [])) :
    ∃ row, productRow? pattern current carrier initial positives zeros literalTable = some row ∧
      row.inputs = positives ++ zeros ∧
      row.output = ⟨current, productState pattern demand ((positives ++ zeros).map Key.terminal)⟩ := by
  have carrierOK := (carrierCheck_exact carrier).mpr apart
  have aligned := (layoutCheck_exact demand positives zeros).mpr layout
  rcases basis with ⟨nonempty, ready⟩ | ⟨absent, empty, zeroNonempty⟩
  · cases stored : lookup (.product demand carrier (positives.map Key.source)) literalTable with
    | none =>
      rw [present, stored] at ready
      cases ready
    | some witness =>
      refine ⟨productRow pattern current carrier apart initial positives zeros layout (.productive nonempty witness),
        ?_, rfl, rfl⟩
      simp only [productRow?, dif_pos carrierOK, dif_pos aligned, if_pos fits, dif_neg nonempty, stored, Option.map_some]
  · subst positives
    have allEmpty : NodeSet.isEmpty carrier.outcome = true ∧ zeros ≠ [] :=
      ⟨empty.symm ▸ NodeSet.isEmpty_empty, zeroNonempty⟩
    refine ⟨productRow pattern current carrier apart initial [] zeros layout (.empty empty zeroNonempty), ?_, rfl, rfl⟩
    simp only [productRow?, dif_pos carrierOK, dif_pos aligned, if_pos fits, dif_pos True.intro, dif_pos allEmpty]

private def historyKey (pattern : S.Assignment → Bool) (history : FactorHistory demand) : Key profiles :=
  ⟨history.origin, summarize pattern history.current⟩

private theorem historyKey_demand (pattern : S.Assignment → Bool) (history : FactorHistory demand) :
    (historyKey pattern history).terminal.demand = demand :=
  (demand_summarize pattern history.current).trans (history.trace.demand_eq_of_check demand history.checked).symm

private theorem historyKeys_nonempty (pattern : S.Assignment → Bool) (histories : List (FactorHistory demand))
    (nonempty : histories ≠ []) : histories.map (historyKey pattern) ≠ [] := by
  cases histories with
  | nil => exact False.elim (nonempty rfl)
  | cons first tail => exact List.cons_ne_nil _ _

private theorem rowFromHistories {current carrier : Kernel S} {last : Term profiles}
    (pattern : S.Assignment → Bool) (before : RewriteTrace profiles (.kernel demand current) (.kernel demand carrier))
    (beforeChecked : before.check demand = true)
    (apart : FourWayDisjoint carrier.action carrier.outcome NodeSet.empty carrier.condition)
    (positive empty : List (FactorHistory demand))
    (fits : positive.length ≤ S.count ∧ empty.length ≤ zeroLimit profiles)
    (zeroFacts : ∀ history ∈ empty, history.origin.outcome = NodeSet.empty ∧
      NodeSet.Disjoint history.origin.action history.origin.condition)
    (same : summarize pattern (Term.strictProduct demand ((positive ++ empty).map FactorHistory.current)) = summarize pattern last)
    {literalTable : Table (KernelReachKey.Witness (profiles := profiles))}
    (closed : Closed (KernelReachCatalogue.rules profiles) literalTable)
    (basis : (positive ≠ [] ∧ present literalTable (.product demand carrier (positive.map FactorHistory.origin)) = true) ∨
      (positive = [] ∧ carrier.outcome = NodeSet.empty ∧ empty ≠ []))
    (has : Key profiles → Prop) (ready : ∀ history ∈ positive ++ empty, has (historyKey pattern history)) :
    ∃ initial : KernelReachKey.Witness (.literal demand current carrier),
      ∃ positives zeros row, lookup (.literal demand current carrier) literalTable = some initial ∧
        productRow? pattern current carrier initial positives zeros literalTable = some row ∧
        row.output = ⟨current, summarize pattern last⟩ ∧ ∀ key ∈ row.inputs, has key := by
  let positives := positive.map (historyKey pattern)
  let zeros := empty.map (historyKey pattern)
  have both : positives ++ zeros = (positive ++ empty).map (historyKey pattern) := (List.map_append ..).symm
  have layout : Layout demand positives zeros := by
    constructor
    · intro key member
      rw [both] at member
      obtain ⟨history, _, exactKey⟩ := List.mem_map.mp member
      exact exactKey ▸ historyKey_demand pattern history
    · intro key member
      obtain ⟨history, listed, exactKey⟩ := List.mem_map.mp member
      exact exactKey ▸ zeroFacts history listed
  have lengths : positives.length ≤ S.count ∧ zeros.length ≤ zeroLimit profiles := by
    simpa only [positives, zeros, List.length_map] using fits
  have legal : (positives ≠ [] ∧ present literalTable (.product demand carrier (positives.map Key.source)) = true) ∨
      (positives = [] ∧ carrier.outcome = NodeSet.empty ∧ zeros ≠ []) := by
    rcases basis with ⟨nonempty, entered⟩ | ⟨absent, carrierEmpty, nonempty⟩
    · refine Or.inl ⟨historyKeys_nonempty pattern positive nonempty, ?_⟩
      simpa only [positives, List.map_map, Function.comp_def, historyKey] using entered
    · refine Or.inr ⟨?_, carrierEmpty, historyKeys_nonempty pattern empty nonempty⟩
      change positive.map (historyKey pattern) = []
      rw [absent, List.map_nil]
  have resolved := closed_of_trace closed current carrier before beforeChecked
  cases stored : lookup (.literal demand current carrier) literalTable with
  | none =>
    rw [present, stored] at resolved
    cases resolved
  | some initial =>
    obtain ⟨row, built, inputs, output⟩ :=
      productRow?_build pattern current carrier initial positives zeros literalTable apart layout lengths legal
    refine ⟨initial, positives, zeros, row, rfl, built, ?_, ?_⟩
    · rw [output, both]
      have states : (((positive ++ empty).map (historyKey pattern)).map Key.terminal) =
          ((positive ++ empty).map FactorHistory.current).map (summarize pattern) := by
        simp only [List.map_map, Function.comp_def, historyKey]
      rw [states, productState_exact, same]
    · intro key member
      rw [inputs, both] at member
      obtain ⟨history, listed, exactKey⟩ := List.mem_map.mp member
      exact exactKey ▸ ready history listed

/-- Every checked strict product has a bounded enabled row. All its
summary premises arise from strictly shorter original histories, so the
finite saturation induction is on the original trace length. -/
theorem productRow_complete {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (many : 1 < last.strictFactors.length) (pattern : S.Assignment → Bool)
    {literalTable : Table (KernelReachKey.Witness (profiles := profiles))}
    (closed : Closed (KernelReachCatalogue.rules profiles) literalTable)
    (has : Key profiles → Prop)
    (known : ∀ requested source target (child : RewriteTrace profiles (.kernel requested source) target),
      child.check requested = true → child.length < trace.length →
        has ⟨source, summarize pattern target⟩) :
    ∃ carrier : Kernel S, ∃ initial : KernelReachKey.Witness (.literal demand current carrier),
      ∃ positives zeros row, lookup (.literal demand current carrier) literalTable = some initial ∧
        productRow? pattern current carrier initial positives zeros literalTable = some row ∧
        row.output = ⟨current, summarize pattern last⟩ ∧ ∀ key ∈ row.inputs, has key := by
  have annotations := (trace.target_checks_of_check demand checked).1
  cases source : (Term.kernel demand current).productive with
  | true =>
    obtain ⟨chain, before, beforeChecked, positive, positiveEq, shorter, entered⟩ :=
      shorterProductiveHistories trace checked many source closed
    obtain ⟨empty, emptyEq, emptyFacts⟩ := shorterEmptyHistories trace checked many
    let remaining := retain pattern FactorHistory.current empty
    have kept : ∀ h ∈ remaining, h.origin.outcome = NodeSet.empty ∧
        NodeSet.Disjoint h.origin.action h.origin.condition ∧ h.trace.length < trace.length :=
      fun h member => emptyFacts h (retain_mem pattern FactorHistory.current empty h member)
    have width := (trace.strictProductRun demand checked).width_bound ((trace.check_iff_first demand).mp checked).2
    have positiveWidth : positive.length ≤ S.count := by
      rw [← List.length_map (f := FactorHistory.current) (as := positive), positiveEq]
      exact width
    have nonempty : positive ≠ [] := by
      intro absent
      apply productive_nonempty trace checked source
      rw [← positiveEq, absent, List.map_nil]
    have same := partitioned_histories_summary pattern last annotations positive empty positiveEq emptyEq
    refine ⟨chain.sourceKernel, rowFromHistories pattern before beforeChecked (firstSplitCarrier chain) positive remaining
      ⟨positiveWidth, retain_length pattern FactorHistory.current empty⟩
      (fun h member => ⟨(kept h member).1, (kept h member).2.1⟩) same closed (Or.inl ⟨nonempty, entered⟩) has ?_⟩
    intro history member
    have lesser := (List.mem_append.mp member).elim (shorter history) (fun inRemaining => (kept history inRemaining).2.2)
    exact known demand history.origin history.current history.trace history.checked lesser
  | false =>
    obtain ⟨chain, before, beforeChecked, empty, nonempty, emptyEq, emptyFacts⟩ :=
      emptySourceProductExit trace checked many source
    let remaining := retain pattern FactorHistory.current empty
    have kept : ∀ h ∈ remaining, h.origin.outcome = NodeSet.empty ∧
        NodeSet.Disjoint h.origin.action h.origin.condition ∧ h.trace.length < trace.length :=
      fun h member => emptyFacts h (retain_mem pattern FactorHistory.current empty h member)
    have carrierEmpty := Term.empty_outcome_of_not_productive _ _
      ((Term.productive_eq_of_grade before.outcomeGrade_eq).symm.trans source)
    have same : summarize pattern (Term.strictProduct demand (remaining.map FactorHistory.current)) = summarize pattern last :=
      (retain_summary pattern FactorHistory.current empty (fun history _ =>
        (demand_summarize pattern history.current).symm.trans (historyKey_demand pattern history))).trans
        (by rw [emptyEq]; exact summarize_flatten pattern last annotations)
    refine ⟨chain.sourceKernel, rowFromHistories pattern before beforeChecked (firstSplitCarrier chain) [] remaining
      ⟨Nat.zero_le _, retain_length pattern FactorHistory.current empty⟩
      (fun h member => ⟨(kept h member).1, (kept h member).2.1⟩) same closed
      (Or.inr ⟨rfl, carrierEmpty, retain_nonempty pattern FactorHistory.current empty nonempty⟩) has ?_⟩
    intro history member
    exact known demand history.origin history.current history.trace history.checked ((kept history member).2.2)

end Thesis.Causality.NativeDemandEncoding.TerminalProductRules
