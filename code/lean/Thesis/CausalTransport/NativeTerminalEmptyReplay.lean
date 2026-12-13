import Thesis.CausalTransport.NativeTerminalFactorization
import Thesis.CausalTransport.NativeDerivationPaths

/-!
# Replay empty-outcome factors

Insert supported empty-outcome histories beside a literal carrier. Each
insertion uses an actual degenerate chain and a checked passage through
the unit kernel. Keeping the original proof matters at unused references.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalEmptyReplay

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding NativeTargetRecognition

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

private theorem empty_checked (outcome action condition : NodeSet S)
    (supported : check profiles (.kernel ⟨outcome, action, condition⟩) demand = true) :
    check profiles (.kernel ⟨NodeSet.empty, action, condition⟩) demand = true := by
  rw [check_exact] at supported ⊢
  apply (allNeeded_exact ..).mpr
  intro index reference needed
  have cell := (allNeeded_exact ..).mp supported index reference needed
  let law := (profiles.get index).model.kernelDistribution ⟨outcome, action, condition⟩ reference
  let denominator := law.probVal (Kernel.conditionEvent ⟨outcome, action, condition⟩ reference)
  let empty := (⟨NodeSet.empty, action, condition⟩ : Kernel S)
  change (ProbabilityResult.divide (some (law.probVal (empty.numeratorEvent reference)))
    (some denominator)).isSome = true
  change (ProbabilityResult.divide (some (law.probVal (Kernel.numeratorEvent ⟨outcome, action, condition⟩ reference)))
    (some denominator)).isSome = true at cell
  by_cases positive : 0 < denominator.num
  · simp only [ProbabilityResult.divide, dif_pos positive, Option.isSome_some]
  · simp only [ProbabilityResult.divide, dif_neg positive, Option.isSome_none, Bool.false_eq_true] at cell

private def insertUnit (outcome action condition : NodeSet S)
    (disjoint : FourWayDisjoint action outcome NodeSet.empty condition)
    (supported : check profiles (.kernel ⟨outcome, action, condition⟩) demand = true) :
    RewriteTrace profiles (.kernel demand ⟨outcome, action, condition⟩)
      (.multiply demand (.kernel demand ⟨outcome, action, condition⟩) (Term.strictProduct demand [])) := by
  let emptySupport := empty_checked outcome action condition supported
  let derivation : DoCalculusDerivation P.observedGraph
      (.kernel ⟨outcome, action, condition⟩)
      (.multiply (.kernel ⟨outcome, action, condition⟩) (.kernel ⟨NodeSet.empty, action, condition⟩)) :=
    .eqCongr (by rw [NodeSet.union_empty_right]) (by rw [NodeSet.union_empty_left])
      (.chain action outcome NodeSet.empty condition disjoint)
  have pair : check profiles (.multiply (.kernel ⟨outcome, action, condition⟩)
      (.kernel ⟨NodeSet.empty, action, condition⟩)) demand = true :=
    Bool.and_eq_true_iff.mpr ⟨supported, emptySupport⟩
  have accepted : checkDerivation profiles demand derivation = true := by
    simp only [derivation, checkDerivation, NodeSet.union_empty_right, NodeSet.union_empty_left,
      supported, pair, Bool.true_and]
  let split := RewriteTrace.ofPath (Path.ofDerivation profiles demand derivation accepted)
  let unit := emptyKernelToUnit action condition disjoint.xw emptySupport
  exact split.append (unit.under (.multiplyRight demand (.kernel demand ⟨outcome, action, condition⟩)))

/-- Restore a supplied zero-outcome history beside a supported literal
factor. The history supplies its original expression and its proof. -/
def insertHistory (outcome action condition : NodeSet S)
    (disjoint : FourWayDisjoint action outcome NodeSet.empty condition)
    (supported : check profiles (.kernel ⟨outcome, action, condition⟩) demand = true)
    (history : FactorHistory demand) (empty : history.origin.outcome = NodeSet.empty)
    (emptyDisjoint : NodeSet.Disjoint history.origin.action history.origin.condition) :
    RewriteTrace profiles (.kernel demand ⟨outcome, action, condition⟩)
      (.multiply demand (.kernel demand ⟨outcome, action, condition⟩) history.current) := by
  have same : history.origin = ⟨NodeSet.empty, history.origin.action, history.origin.condition⟩ := by
    cases shape : history.origin with
    | mk selected act cond =>
      rw [shape] at empty
      exact congrArg (fun nodes => (⟨nodes, act, cond⟩ : Kernel S)) empty
  have originSupported := (history.trace.check_iff_first demand |>.mp history.checked).2
  have emptySupported : check profiles
      (.kernel ⟨NodeSet.empty, history.origin.action, history.origin.condition⟩) demand = true := by
    rw [← same]
    exact originSupported
  let enter := emptyKernelToUnit history.origin.action history.origin.condition emptyDisjoint emptySupported
  let endpoint := congrArg (Term.kernel demand) same
  let restored := (enter.reverse.reindex rfl endpoint.symm).append history.trace
  exact (insertUnit outcome action condition disjoint supported).append
    (restored.under (.multiplyRight demand (.kernel demand ⟨outcome, action, condition⟩)))

structure EmptyHistory (demand : Demand profiles) where
  history : FactorHistory demand
  empty : history.origin.outcome = NodeSet.empty
  disjoint : NodeSet.Disjoint history.origin.action history.origin.condition

def insertHistories (outcome action condition : NodeSet S)
    (disjoint : FourWayDisjoint action outcome NodeSet.empty condition)
    (supported : check profiles (.kernel ⟨outcome, action, condition⟩) demand = true) :
    (histories : List (EmptyHistory demand)) →
      RewriteTrace profiles (.kernel demand ⟨outcome, action, condition⟩)
        (Term.strictProduct demand
          (.kernel demand ⟨outcome, action, condition⟩ :: histories.map (fun entry => entry.history.current)))
  | [] => .nil _
  | first :: rest =>
    let restored := insertHistories outcome action condition disjoint supported rest
    let carrier := Term.kernel demand ⟨outcome, action, condition⟩
    let after := rest.map fun entry => entry.history.current
    let insertFirst := Term.replayBlock demand [] after
      (source := [carrier]) (target := [carrier, first.history.current])
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (insertHistory outcome action condition disjoint supported first.history first.empty first.disjoint)
    restored.append (insertFirst.reindex
      (by simp only [carrier, after, List.nil_append, List.cons_append])
      (by simp only [carrier, after, List.nil_append, List.cons_append, List.map_cons]))

end Thesis.Causality.NativeDemandEncoding.TerminalEmptyReplay
