import Thesis.CausalTransport.NativeTerminalSummaryScan
import Thesis.CausalTransport.NativeTraceCertificates

/-!
# Exact selection at a fixed observable cell

The summary scan witnesses the derivation branch. The top-level action-one
leaf has its own existing native guard, so it is checked directly against
the same cell. The returned certificate remains subject to the original
source-support and profile-coverage premises of native soundness.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalFormulaSelection

open Probability ProbabilityCode NativeDemandTyping NativeTargetRecognition FiniteRuleClosure TerminalSummaryKeys

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

structure RecognizedTrace (pattern : S.Assignment → Bool) (source : Kernel S)
    (demand : Demand profiles) (reference : S.Assignment) where
  target : Term profiles
  trace : RewriteTrace profiles (.kernel demand source) target
  checked : trace.check demand = true
  recognized : recognize pattern demand reference target = true

private def acceptEntry (pattern : S.Assignment → Bool) (source : Kernel S)
    (demand : Demand profiles) (reference : S.Assignment) (entry : Sigma (Witness (profiles := profiles) pattern)) :
    Option (RecognizedTrace pattern source demand reference) :=
  if same : entry.1.source = source ∧ entry.1.terminal.demand = demand then
    if accepted : entry.1.terminal.accepts demand reference = true then
      let trace := entry.2.trace.reindex (by rw [same.1, same.2]) rfl
      have checked : trace.check demand = true := by
        rw [RewriteTrace.check_reindex]
        exact (congrArg entry.2.trace.check same.2).symm.trans entry.2.checked
      have recognized : recognize pattern demand reference entry.2.term = true := by
        unfold recognize
        rw [entry.2.terminal_exact]
        exact accepted
      some ⟨entry.2.term, trace, checked, recognized⟩
    else none
  else none

/-- Inspect the stored witnesses rather than enumerating expressions,
proofs or states that are absent from the closed table. -/
def selectTrace (pattern : S.Assignment → Bool) (source : Kernel S) (demand : Demand profiles)
    (reference : S.Assignment) (table : Table (Witness (profiles := profiles) pattern)) :
    Option (RecognizedTrace pattern source demand reference) :=
  table.findSome? (acceptEntry pattern source demand reference)

theorem selectTrace_none_iff (pattern : S.Assignment → Bool) (source : Kernel S) (demand : Demand profiles)
    (reference : S.Assignment) (table : Table (Witness (profiles := profiles) pattern))
    (exactTable : ∀ key, present table key = true ↔ Nonempty (Witness pattern key)) :
    selectTrace pattern source demand reference table = none ↔
      ¬ Nonempty (RecognizedTrace pattern source demand reference) := by
  constructor
  · intro absent ⟨witnessed⟩
    let key : Key profiles := ⟨source, summarize pattern witnessed.target⟩
    have known : present table key = true :=
      (exactTable key).mpr ⟨witnessOfTrace pattern witnessed.trace witnessed.checked⟩
    obtain ⟨entry, member, sameKey⟩ := entry_of_present known
    have requested : key.terminal.demand = demand :=
      (demand_summarize pattern witnessed.target).trans (witnessed.trace.demand_eq_of_check demand witnessed.checked).symm
    have same : entry.1.source = source ∧ entry.1.terminal.demand = demand :=
      ⟨congrArg Key.source sameKey, (congrArg (fun key => key.terminal.demand) sameKey).trans requested⟩
    have accepted : entry.1.terminal.accepts demand reference = true :=
      (congrArg (fun key => key.terminal.accepts demand reference) sameKey).trans witnessed.recognized
    have rejected := List.findSome?_eq_none_iff.mp absent entry member
    simp only [acceptEntry, dif_pos same, dif_pos accepted] at rejected
    cases rejected
  · intro noWitness
    cases found : selectTrace pattern source demand reference table with
    | none => rfl
    | some witnessed => exact False.elim (noWitness ⟨witnessed⟩)

structure Available (profiles : List (NativeTemplateInstance P)) (source : Kernel S)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) where
  certificate : CheckedNativeFormula P.observedGraph profiles
  source_exact : certificate.source = .kernel source
  available : certificate.available record reference = true

private abbrev queryMask (profiles : List (NativeTemplateInstance P)) (source : Kernel S)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) :=
  NativeQueryDemand.mask profiles (.kernel source) (NativeSupportGuard.pattern S record) reference

private def ofRecognized (source : Kernel S) (record : FiniteProbRecord S.Assignment) (reference : S.Assignment)
    (witnessed : RecognizedTrace record.support source (queryMask profiles source record reference) reference) :
    Available profiles source record reference :=
  let certificate := CheckedNativeFormula.ofQueryTrace (.kernel source) record reference
    witnessed.trace witnessed.checked witnessed.recognized
  ⟨certificate, rfl, CheckedNativeFormula.ofQueryTrace_available _ _ _ _ _ _⟩

private def actionOneAt (profiles : List (NativeTemplateInstance P)) (source : Kernel S)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) : Option (Available profiles source record reference) :=
  let proof : CheckedNativeProof P.observedGraph := .actionOne source
  let guard := NativeSupportGuard.point (NativeSupportGuard.pattern S record) reference
  if checked : NativeSupportGuard.check profiles proof.demand guard = true then
    let certificate : CheckedNativeFormula P.observedGraph profiles :=
      ⟨.kernel source, proof, rfl, fun _ => rfl, guard, checked⟩
    if available : certificate.available record reference = true then some ⟨certificate, rfl, available⟩ else none
  else none

/-- Restrict any available certificate's original guard to this cell.
The row used by the original certificate checks all matching profiles. -/
private theorem point_checked (selected : Available profiles source record reference) :
    NativeSupportGuard.check profiles selected.certificate.proof.demand
      (NativeSupportGuard.point (NativeSupportGuard.pattern S record) reference) = true := by
  obtain ⟨cell, member, accepted⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp selected.available).1
  have checked := List.all_eq_true.mp selected.certificate.guardChecked cell member
  apply (NativeSupportGuard.point_checked_iff ..).mpr
  intro entry listed matched
  cases decoded : assignment S cell.reference with
  | none =>
    simp only [NativeSupportGuard.Cell.accepts, decoded, Bool.and_false] at accepted
    cases accepted
  | some value =>
    have cellMatch : cell.observed = NativeSupportGuard.pattern S record ∧ value = reference := by
      simpa only [NativeSupportGuard.Cell.accepts, decoded, Bool.and_eq_true_iff, decide_eq_true_eq] using accepted
    have applicable := cellMatch.1.trans matched
    have every : profiles.all (fun candidate =>
        if cell.observed = NativeSupportGuard.pattern S candidate.model.observationalDist then
          selected.certificate.proof.demand P candidate.model value else true) = true := by
      simpa only [NativeSupportGuard.checkCell, decoded] using checked
    have atEntry := List.all_eq_true.mp every entry listed
    simpa only [if_pos applicable, cellMatch.2] using atEntry

private theorem actionOneAt_ne_none (selected : Available profiles source record reference)
    (branch : selected.certificate.proof = .actionOne source) : actionOneAt profiles source record reference ≠ none := by
  have checked := point_checked selected
  rw [branch] at checked
  have printed : ((CheckedNativeProof.actionOne (graph := P.observedGraph) source).right.observationalDenote record reference).isSome =
      true := by
    have old := (Bool.and_eq_true_iff.mp selected.available).2
    simpa only [CheckedNativeFormula.formula, branch] using old
  have accepted := NativeSupportGuard.point_accepts_self record reference
  unfold actionOneAt
  rw [dif_pos checked]
  dsimp only
  split
  · exact Option.some_ne_none _
  · next rejected => exact False.elim (rejected (Bool.and_eq_true_iff.mpr ⟨accepted, printed⟩))

/-- The cheap leaf is tried first. Saturation is used only when it is
unavailable, and returns a certified derivation at the requested cell. -/
def select (profiles : List (NativeTemplateInstance P)) (source : Kernel S)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) : Option (Available profiles source record reference) :=
  match actionOneAt profiles source record reference with
  | some selected => some selected
  | none =>
    let closed := TerminalSummaryScan.close profiles record.support
    (selectTrace record.support source (queryMask profiles source record reference) reference closed.val).map
      (ofRecognized source record reference)

/-- Failure excludes every available native certificate for this literal
kernel and cell, across both native proof constructors. -/
theorem select_none_iff (profiles : List (NativeTemplateInstance P)) (source : Kernel S)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment) :
    select profiles source record reference = none ↔ ¬ Nonempty (Available profiles source record reference) := by
  constructor
  · intro absent ⟨candidate⟩
    cases direct : actionOneAt profiles source record reference with
    | some found =>
      simp only [select, direct] at absent
      cases absent
    | none =>
      cases branch : candidate.certificate.proof with
      | actionOne current =>
        have same := candidate.certificate.source_eq.trans candidate.source_exact
        rw [branch] at same
        have exactSource := ProbabilityTerm.kernel.inj same
        exact actionOneAt_ne_none candidate (exactSource ▸ branch) direct
      | derivation derivation =>
        let closed := TerminalSummaryScan.close profiles record.support
        have missing : selectTrace record.support source (queryMask profiles source record reference) reference closed.val = none := by
          simp only [select, direct] at absent
          cases found : selectTrace record.support source (queryMask profiles source record reference) reference closed.val with
          | none => rfl
          | some selected =>
            change (selectTrace record.support source (queryMask profiles source record reference) reference closed.val).map _ = none at absent
            rw [found, Option.map_some] at absent
            cases absent
        have noTrace := (selectTrace_none_iff _ _ _ _ _ closed.property).mp missing
        obtain ⟨trace, checked, recognized⟩ :=
          (query_certificate_iff_trace (.kernel source) candidate.certificate.formula record reference).mp
            ⟨candidate.certificate, candidate.source_exact, rfl, derivation, branch, candidate.available⟩
        exact noTrace ⟨⟨_, trace, checked, recognized⟩⟩
  · intro noCandidate
    cases found : select profiles source record reference with
    | none => rfl
    | some selected => exact False.elim (noCandidate ⟨selected⟩)

private theorem actionOneAt_guard (selected : Available profiles source record reference)
    (found : actionOneAt profiles source record reference = some selected) :
    selected.certificate.guard = NativeSupportGuard.point (NativeSupportGuard.pattern S record) reference := by
  unfold actionOneAt at found
  dsimp only at found
  split at found
  · split at found
    · cases Option.some.inj found
      rfl
    · cases found
  · cases found

/-- Numerical reweighting within the selected observable cell preserves
availability. The certificate identifies its precise cell separately
from the causal source's own support condition. -/
theorem selected_available_iff (profiles : List (NativeTemplateInstance P)) (source : Kernel S)
    (record : FiniteProbRecord S.Assignment) (reference : S.Assignment)
    (selected : Available profiles source record reference)
    (found : select profiles source record reference = some selected)
    (other : FiniteProbRecord S.Assignment) (fixed : S.Assignment) :
    selected.certificate.available other fixed = true ↔
      NativeSupportGuard.pattern S other = NativeSupportGuard.pattern S record ∧ fixed = reference := by
  have guard : selected.certificate.guard =
      NativeSupportGuard.point (NativeSupportGuard.pattern S record) reference := by
    unfold select at found
    cases direct : actionOneAt profiles source record reference with
    | some candidate =>
      rw [direct] at found
      exact Option.some.inj found ▸ actionOneAt_guard candidate direct
    | none =>
      rw [direct] at found
      dsimp only at found
      cases trace : selectTrace record.support source (queryMask profiles source record reference) reference
          (TerminalSummaryScan.close profiles record.support).val with
      | none =>
        rw [trace, Option.map_none] at found
        cases found
      | some witnessed =>
        rw [trace, Option.map_some] at found
        cases Option.some.inj found
        rfl
  constructor
  · intro available
    have accepted := (Bool.and_eq_true_iff.mp available).1
    rw [guard] at accepted
    obtain ⟨pattern, same⟩ := (NativeSupportGuard.point_accepts_iff ..).mp accepted
    exact ⟨pattern.symm, same.symm⟩
  · rintro ⟨pattern, same⟩
    subst fixed
    exact (selected.certificate.available_eq_of_pattern_eq pattern reference).trans selected.available

end Thesis.Causality.NativeDemandEncoding.TerminalFormulaSelection
