import Thesis.CausalTransport.NativeTerminalEmptyReplay

/-!
# Witness replay for terminal products

Insert the empty factors with their actual derivations, then replay
a whole nonempty block in the remaining literal carrier position.
-/

namespace Thesis.Causality.NativeDemandEncoding.TerminalProductReplay

open Thesis Probability Causality NativeDemandTyping NativeDemandEncoding KernelReachKey FiniteRuleClosure
  TerminalEmptyReplay

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

private def emptyEntries (histories : List (FactorHistory demand))
    (known : ∀ history ∈ histories, history.origin.outcome = NodeSet.empty ∧
      NodeSet.Disjoint history.origin.action history.origin.condition) : List (EmptyHistory demand) :=
  histories.attach.map fun history =>
    ⟨history.val, (known history.val history.property).1, (known history.val history.property).2⟩

private theorem emptyEntries_terms (histories : List (FactorHistory demand)) (known) :
    (emptyEntries histories known).map (fun item => item.history.current) = histories.map FactorHistory.current := by
  unfold emptyEntries
  rw [List.map_map]
  exact List.attach_map_val

/-- Keep a literal carrier while inserting the selected zero histories.
Then replace it by the nonempty list of productive expressions, witnessed
by the left block's actual trace. No summary equality is used as a rewrite. -/
def replayLists (carrier : Kernel S)
    (disjoint : FourWayDisjoint carrier.action carrier.outcome NodeSet.empty carrier.condition)
    (supported : check profiles (.kernel carrier) demand = true) (positive : List (Term profiles))
    (nonempty : positive ≠ [])
    (left : RewriteTrace profiles (.kernel demand carrier) (Term.strictProduct demand positive))
    (zeros : List (FactorHistory demand))
    (known : ∀ history ∈ zeros, history.origin.outcome = NodeSet.empty ∧
      NodeSet.Disjoint history.origin.action history.origin.condition) :
    RewriteTrace profiles (.kernel demand carrier) (Term.strictProduct demand (positive ++ zeros.map FactorHistory.current)) := by
  let inserted := insertHistories carrier.outcome carrier.action carrier.condition disjoint supported (emptyEntries zeros known)
  let replayed := Term.replayBlock demand [] (zeros.map FactorHistory.current)
    (source := [.kernel demand carrier]) (target := positive) (List.cons_ne_nil _ _) nonempty left
  let entered := inserted.reindex rfl (by rw [emptyEntries_terms])
  exact entered.append (replayed.reindex rfl (by rw [List.nil_append]))

def reachEmptyUnit (carrier : Kernel S) (empty : carrier.outcome = NodeSet.empty)
    (disjoint : NodeSet.Disjoint carrier.action carrier.condition)
    (supported : check profiles (.kernel carrier) demand = true) :
    RewriteTrace profiles (.kernel demand carrier) (Term.strictProduct demand []) := by
  cases carrier with
  | mk outcome action condition =>
    change outcome = NodeSet.empty at empty
    subst outcome
    exact emptyKernelToUnit action condition disjoint supported

private theorem counted_nonempty {first last : List (Term profiles)} {count : Nat}
    (run : CountedProductRun demand count first last) (nonempty : first ≠ []) : last ≠ [] := by
  induction run with
  | nil => exact nonempty
  | cons width move rest ih =>
    apply ih
    cases move with
    | perm order => exact fun absent => nonempty ((order.trans (absent.symm ▸ List.Perm.refl [])).eq_nil)
    | focus before after occurrence _ _ _ =>
      cases before <;> exact List.cons_ne_nil _ _
    | split before after chain =>
      cases before <;> exact List.cons_ne_nil _ _
    | merge before after chain =>
      cases before <;> exact List.cons_ne_nil _ _

theorem productive_nonempty {current : Kernel S} {last : Term profiles}
    (trace : RewriteTrace profiles (.kernel demand current) last) (checked : trace.check demand = true)
    (productive : (Term.kernel demand current).productive = true) :
    last.strictFactors.filter Term.productive ≠ [] := by
  have supported := (trace.check_iff_first demand |>.mp checked).2
  have origins : ∀ term ∈ (Term.kernel demand current).strictFactors, HasKernelOrigin demand term := by
    intro term member
    change term ∈ [Term.kernel demand current] at member
    rw [List.mem_singleton.mp member]
    exact HasKernelOrigin.ofKernel current supported
  have weight : ((Term.kernel demand current).strictFactors.map Term.outcomeWeight).sum ≤ (S.count : Int) := by
    simpa only [Term.strictFactors, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
      using (Term.outcomeWeight_kernel_bounds demand current).2
  have path := trace.countedProductProjection checked origins weight
  change CountedProductRun demand trace.length ([.kernel demand current].filter Term.productive) _ at path
  rw [List.filter_cons_of_pos productive, List.filter_nil] at path
  exact counted_nonempty path (List.cons_ne_nil _ _)

end Thesis.Causality.NativeDemandEncoding.TerminalProductReplay
