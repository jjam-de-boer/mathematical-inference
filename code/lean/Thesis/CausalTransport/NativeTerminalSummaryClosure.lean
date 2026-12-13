import Thesis.CausalTransport.NativeTerminalNonProductRules
import Thesis.CausalTransport.NativeTerminalProductRules

/-!
# Exactness of terminal summary closure

The literal, non-product and product rules cover every checked trace
from a kernel. Completeness decreases the length of the original trace
when asking for child facts, independently of the size of the witness
stored for any such fact.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalSummaryClosure

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding FiniteRuleClosure NativeTargetRecognition
  TerminalSummaryKeys

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

/-- The exact obligation of a finite scan: seed witnessed literal
facts and close under the two executable operator constructors. The
rule premises are summary keys; the constructors replay witnesses. -/
structure ClosedRows (pattern : S.Assignment → Bool)
    (literalTable : Table (KernelReachKey.Witness (profiles := profiles))) (has : Key profiles → Prop) : Prop where
  literals : ∀ row ∈ TerminalNonProductRules.literalRows pattern literalTable, has row.output
  nonProducts : ∀ (requested : Demand profiles) (current : Kernel S) (primitive : CheckedPrimitiveRule profiles)
    (same : primitive.sourceView.demand = requested)
    (initial : KernelReachKey.Witness (.literal requested current primitive.sourceView.current)) (keys : List (Key profiles))
    (row : FiniteRuleClosure.Rule (Witness pattern)),
    lookup (.literal requested current primitive.sourceView.current) literalTable = some initial →
    TerminalNonProductRules.boundaryRow? pattern current primitive same initial keys = some row →
    (∀ key ∈ row.inputs, has key) → has row.output
  products : ∀ (requested : Demand profiles) (current carrier : Kernel S)
    (initial : KernelReachKey.Witness (.literal requested current carrier))
    (positives zeros : List (Key profiles)) (row : FiniteRuleClosure.Rule (Witness pattern)),
    lookup (.literal requested current carrier) literalTable = some initial →
    TerminalProductRules.productRow? pattern current carrier initial positives zeros literalTable = some row →
    (∀ key ∈ row.inputs, has key) → has row.output

private theorem productWidth (term : Term profiles) (strict : term.label.strictBoundary = true) :
    1 < term.strictFactors.length := by
  cases term <;> try cases strict
  case multiply requested left right =>
    change 1 < (left.strictFactors ++ right.strictFactors).length
    rw [List.length_append]
    have a := TerminalProductHistories.factorsPositive left
    have b := TerminalProductHistories.factorsPositive right
    omega

/-- Any set of facts closed under the literal, non-product and product
rules contains the exact state of every checked derivation from a
literal kernel, with no bound on the derivation length. -/
theorem complete (pattern : S.Assignment → Bool)
    {literalTable : Table (KernelReachKey.Witness (profiles := profiles))}
    (literalClosed : Closed (KernelReachCatalogue.rules profiles) literalTable)
    (has : Key profiles → Prop) (closed : ClosedRows pattern literalTable has)
    {source : Kernel S} {target : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand source) target) (checked : trace.check demand = true) :
    has ⟨source, summarize pattern target⟩ := by
  suffices proof : ∀ length, ∀ (requested : Demand profiles) (source : Kernel S) (target : Term profiles)
      (trace : RewriteTrace profiles (.kernel requested source) target),
      trace.length = length → trace.check requested = true → has ⟨source, summarize pattern target⟩ by
    exact proof trace.length demand source target trace rfl checked
  intro length
  induction length using Nat.strongRecOn with
  | ind length ih =>
    intro requested source target trace measured accepted
    have smaller (requested : Demand profiles) (source : Kernel S) (target : Term profiles)
        (child : RewriteTrace profiles (.kernel requested source) target)
        (checked : child.check requested = true) (bound : child.length < trace.length) :
        has ⟨source, summarize pattern target⟩ :=
      ih child.length (measured ▸ bound) requested source target child rfl checked
    have kind := TerminalNonProduct.terminalKind trace accepted
    cases literal : target.isKernel with
    | true =>
      obtain ⟨row, member, _, output⟩ :=
        TerminalNonProductRules.literalRows_complete trace accepted literal pattern literalClosed
      exact output ▸ closed.literals row member
    | false =>
      cases strict : target.label.strictBoundary with
      | true =>
        obtain ⟨carrier, initial, positives, zeros, row, stored, built, output, ready⟩ :=
          TerminalProductRules.productRow_complete trace accepted (productWidth target strict) pattern
            literalClosed has smaller
        exact output ▸ closed.products requested source carrier initial positives zeros row stored built ready
      | false =>
        have nonProduct : target.label.nonProductBoundary = true := by
          simpa only [literal, strict, Bool.false_or] using kind
        obtain ⟨primitive, same, initial, keys, row, stored, built, output, ready⟩ :=
          TerminalNonProductRules.boundaryRow_complete trace accepted nonProduct pattern
            literalClosed has smaller
        exact output ▸ closed.nonProducts requested source primitive same initial keys row stored built ready

/-- In a closed witness table, every stored state has an actual checked
trace, and absence refutes every checked trace with that source and state. -/
theorem exact_table (pattern : S.Assignment → Bool)
    {literalTable : Table (KernelReachKey.Witness (profiles := profiles))}
    (literalClosed : Closed (KernelReachCatalogue.rules profiles) literalTable)
    (table : Table (Witness (profiles := profiles) pattern))
    (closed : ClosedRows pattern literalTable (fun key => present table key = true))
    (key : Key profiles) :
    present table key = true ↔ Nonempty (Witness pattern key) := by
  constructor
  · intro known
    cases stored : lookup key table with
    | none =>
      rw [present, stored] at known
      cases known
    | some witness => exact ⟨witness⟩
  · rintro ⟨witness⟩
    have known := complete pattern literalClosed (fun key => present table key = true) closed witness.trace witness.checked
    rw [witness.terminal_exact] at known
    cases key
    exact known

end Thesis.Causality.NativeDemandEncoding.TerminalSummaryClosure
