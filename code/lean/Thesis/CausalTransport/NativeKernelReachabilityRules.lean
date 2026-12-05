import Thesis.CausalTransport.NativeKernelBoundaryRules
import Thesis.CausalTransport.NativeStrictProductUnits

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping KernelReachKey FiniteRuleClosure

/-!
# Finite rules for literal kernel reachability

All rows construct witnesses in the original rewrite grammar. Kernel
facts use primitive roots, fixed-operator child paths, concatenation
and bounded product runs. A product step preserves the literal context
around its changed block. Finite source and target catalogues do not
depend on an expression or trace depth limit.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

abbrev ListedKernelRule (profiles : List (NativeTemplateInstance P)) :=
  {row : KernelReachKey.Rule profiles // row.output ∈ catalogue profiles}

namespace KernelReachRules

def literalRow (demand : Demand profiles) (first last : Kernel S)
    (inputs : List (KernelReachKey profiles))
    (replay : Premises Witness inputs → Witness (.literal demand first last)) : ListedKernelRule profiles :=
  ⟨⟨inputs, .literal demand first last, replay⟩, mem_literal ..⟩

def productRow (demand : Demand profiles) (first : Kernel S) (factors : List (Kernel S))
    (width : factors.length ≤ S.count) (inputs : List (KernelReachKey profiles))
    (replay : Premises Witness inputs → Witness (.product demand first factors)) : ListedKernelRule profiles :=
  ⟨⟨inputs, .product demand first factors, replay⟩, mem_product demand first factors width⟩

def reflexive (demand : Demand profiles) (current : Kernel S)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) : ListedKernelRule profiles :=
  literalRow demand current current [] (fun _ =>
    ⟨.nil _, Bool.and_eq_true_iff.mpr ⟨Term.checkAnnotations_encode profiles (.kernel current) demand, supported⟩⟩)


/-- Every supported empty-outcome kernel with disjoint action and
conditioning sets has a checked path to the common unit. -/
def emptyJoin (demand : Demand profiles) (first last : Kernel S)
    (firstEmpty : first.outcome = NodeSet.empty) (lastEmpty : last.outcome = NodeSet.empty)
    (firstDisjoint : NodeSet.Disjoint first.action first.condition)
    (lastDisjoint : NodeSet.Disjoint last.action last.condition)
    (firstSupported : NativeDemandTyping.check profiles (.kernel first) demand = true)
    (lastSupported : NativeDemandTyping.check profiles (.kernel last) demand = true) : ListedKernelRule profiles :=
  literalRow demand first last [] fun _ => by
    cases first with
    | mk outcome action condition =>
      change outcome = NodeSet.empty at firstEmpty
      subst outcome
      cases last with
      | mk outcome afterAction afterCondition =>
        change outcome = NodeSet.empty at lastEmpty
        subst outcome
        let enter := emptyKernelToUnit action condition firstDisjoint firstSupported
        let exit := (emptyKernelToUnit afterAction afterCondition lastDisjoint lastSupported).reverse
        exact ⟨enter.append exit, (enter.append exit).check_iff_first demand |>.mpr
          ⟨Term.checkAnnotations_encode profiles (.kernel ⟨NodeSet.empty, action, condition⟩) demand, firstSupported⟩⟩

def emptyJoin? (demand : Demand profiles) (first last : Kernel S) : Option (ListedKernelRule profiles) := do
  if e₁ : NodeSet.isEmpty first.outcome = true then
    if e₂ : NodeSet.isEmpty last.outcome = true then
      if d₁ : NodeSet.disjointBool first.action first.condition = true then
        if d₂ : NodeSet.disjointBool last.action last.condition = true then
          if s₁ : NativeDemandTyping.check profiles (.kernel first) demand = true then
            if s₂ : NativeDemandTyping.check profiles (.kernel last) demand = true then
              some (emptyJoin demand first last (NodeSet.eq_empty_of_isEmpty e₁) (NodeSet.eq_empty_of_isEmpty e₂)
                ((NodeSet.disjointBool_eq_true_iff ..).mp d₁) ((NodeSet.disjointBool_eq_true_iff ..).mp d₂) s₁ s₂)
            else none
          else none
        else none
      else none
    else none
  else none

def concatenate (demand : Demand profiles) (first middle last : Kernel S) : ListedKernelRule profiles :=
  literalRow demand first last [.literal demand first middle, .literal demand middle last] (fun
    | .cons left (.cons right .nil) =>
      ⟨left.trace.append right.trace, (left.trace.check_append right.trace demand).trans left.checked⟩)

def startProduct (demand : Demand profiles) (current : Kernel S) (width : 1 ≤ S.count) : ListedKernelRule profiles :=
  productRow demand current [current] width [.literal demand current current] (fun
    | .cons initial .nil => ⟨initial.trace, initial.checked⟩)

def finishProduct (demand : Demand profiles) (first last : Kernel S) : ListedKernelRule profiles :=
  literalRow demand first last [.product demand first [last]] (fun
    | .cons reached .nil => ⟨reached.trace, reached.checked⟩)

/-- The input product carries support of the whole starting expression.
The block witness lives at the very same strict demand. -/
def changeBlock (demand : Demand profiles) (start : Kernel S) (before after block target : List (Kernel S))
    (blockNonempty : block ≠ []) (targetNonempty : target ≠ [])
    (width : (before ++ target ++ after).length ≤ S.count)
    (inputs : List (KernelReachKey profiles))
    (localTrace : Premises Witness inputs →
      RewriteTrace profiles (literalTerms demand block) (literalTerms demand target)) : ListedKernelRule profiles :=
  productRow demand start (before ++ target ++ after) width (.product demand start (before ++ block ++ after) :: inputs)
    (fun
      | .cons initial localWitness =>
        let next := Term.replayBlock demand (before.map (Term.kernel demand)) (after.map (Term.kernel demand))
          (source := block.map (Term.kernel demand)) (target := target.map (Term.kernel demand))
          (fun empty => blockNonempty (by cases block <;> first | rfl | cases empty))
          (fun empty => targetNonempty (by cases target <;> first | rfl | cases empty))
          (localTrace localWitness)
        let ends : RewriteTrace profiles (literalTerms demand (before ++ block ++ after))
            (literalTerms demand (before ++ target ++ after)) := next.reindex
          (by simp only [literalTerms, List.map_append])
          (by simp only [literalTerms, List.map_append])
        ⟨initial.trace.append ends, (initial.trace.check_append ends demand).trans initial.checked⟩)

def replaceFactor (demand : Demand profiles) (start : Kernel S) (before after : List (Kernel S))
    (first last : Kernel S) (width : (before ++ [last] ++ after).length ≤ S.count) : ListedKernelRule profiles :=
  changeBlock demand start before after [first] [last] (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) width
    [.literal demand first last] (fun | .cons proof .nil => proof.trace)

def swapFactors (demand : Demand profiles) (start : Kernel S) (before after : List (Kernel S))
    (first second : Kernel S) (width : (before ++ [second, first] ++ after).length ≤ S.count) :
    ListedKernelRule profiles :=
  changeBlock demand start before after [first, second] [second, first] (List.cons_ne_nil _ _)
    (List.cons_ne_nil _ _) width [] (fun _ =>
      .single ⟨.multiplyComm demand (.kernel demand first) (.kernel demand second), false, []⟩)

structure ChainView (rule : CheckedPrimitiveRule profiles) where
  first : Kernel S
  second : Kernel S
  shape : rule.right = literalTerms rule.sourceView.demand [first, second]

def chainView? (rule : CheckedPrimitiveRule profiles) : Option (ChainView rule) :=
  match shape : rule.right with
  | .multiply demand (.kernel left first) (.kernel right second) =>
    if root : demand = rule.sourceView.demand then
      if l : left = rule.sourceView.demand then
        if r : right = rule.sourceView.demand then
          some ⟨first, second, by rw [shape, root, l, r]; rfl⟩
        else none
      else none
    else none
  | _ => none

theorem chainView?_exact (rule : CheckedPrimitiveRule profiles) (view : ChainView rule) :
    chainView? rule = some view := by
  cases view with
  | mk first second shape =>
    change rule.right = .multiply rule.sourceView.demand (.kernel rule.sourceView.demand first)
      (.kernel rule.sourceView.demand second) at shape
    unfold chainView?
    split
    · next root left a right b matched =>
      obtain ⟨rootEq, firstEq, secondEq⟩ := Term.multiply.inj (matched.symm.trans shape)
      obtain ⟨leftEq, aEq⟩ := Term.kernel.inj firstEq
      obtain ⟨rightEq, bEq⟩ := Term.kernel.inj secondEq
      subst root
      subst left
      subst right
      subst a
      subst b
      simp only [dite_true]
    · next missing => exact False.elim (missing _ _ _ _ _ shape)

def splitFactor (rule : CheckedPrimitiveRule profiles) (view : ChainView rule)
    (start : Kernel S) (before after : List (Kernel S))
    (width : (before ++ [view.first, view.second] ++ after).length ≤ S.count) : ListedKernelRule profiles :=
  changeBlock rule.sourceView.demand start before after [rule.sourceView.current] [view.first, view.second]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) width [] (fun _ => rule.forward.reindex rfl view.shape)

def mergeFactors (rule : CheckedPrimitiveRule profiles) (view : ChainView rule)
    (start : Kernel S) (before after : List (Kernel S))
    (width : (before ++ [rule.sourceView.current] ++ after).length ≤ S.count) : ListedKernelRule profiles :=
  changeBlock rule.sourceView.demand start before after [view.first, view.second] [rule.sourceView.current]
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) width [] (fun _ => (rule.forward.reindex rfl view.shape).reverse)

/-- Both directions of a primitive between literal kernels. -/
def direct (rule : CheckedPrimitiveRule profiles) (last : LiteralView rule.right)
    (same : last.demand = rule.sourceView.demand) (reverse : Bool) : ListedKernelRule profiles :=
  let step := rule.forward.reindex rfl (last.literal.trans (congrArg (fun d => Term.kernel d last.current) same))
  if reverse then
    literalRow rule.sourceView.demand last.current rule.sourceView.current [] (fun _ =>
      ⟨step.reverse, (step.reverse.check_iff_first _).mpr
        (step.target_checks_of_check _ ((rule.forward.check_reindex ..).trans rule.forward_checked))⟩)
  else
    literalRow rule.sourceView.demand rule.sourceView.current last.current [] (fun _ =>
      ⟨step, (rule.forward.check_reindex ..).trans rule.forward_checked⟩)

def direct? (rule : CheckedPrimitiveRule profiles) (reverse : Bool) : Option (ListedKernelRule profiles) := do
  let last ← rule.right.literal?
  if same : last.demand = rule.sourceView.demand then some (direct rule last same reverse) else none

/-- Compose two checked ground boundaries using the supplied child plans.
The second primitive is replayed backwards after the children reach its
exact literal syntax. -/
def bridge (first last : CheckedPrimitiveRule profiles) (same : first.right.label = last.right.label)
    (requested : last.sourceView.demand = first.sourceView.demand) (plan : ChildPlan first.right.children last.right.children) :
    ListedKernelRule profiles :=
  literalRow first.sourceView.demand first.sourceView.current last.sourceView.current plan.premises (fun premises =>
    let middle := RewriteTrace.fromChildren first.right last.right same (plan.replay premises)
    let exit := last.forward.reverse.reindex rfl (congrArg (fun d => Term.kernel d last.sourceView.current) requested)
    ⟨first.forward.append (middle.append exit), (first.forward.check_append ..).trans first.forward_checked⟩)

def labelMatch? (first last : Symbol profiles) : Option (PLift (first = last)) :=
  match first, last with
  | .marginalize d x, .marginalize e y =>
    if root : d = e then
      if nodes : maskEqual x y = true then some ⟨by cases root; rw [(maskEqual_exact ..).mp nodes]⟩ else none
    else none
  | .divide d, .divide e =>
    if root : d = e then some ⟨congrArg Symbol.divide root⟩ else none
  | .weightedMultiply d, .weightedMultiply e =>
    if root : d = e then some ⟨congrArg Symbol.weightedMultiply root⟩ else none
  | _, _ => none

theorem labelMatch?_success (symbol : Symbol profiles)
    (nonProduct : symbol.nonProductBoundary = true) :
    labelMatch? symbol symbol = some ⟨rfl⟩ := by
  cases symbol <;> try cases nonProduct
  case marginalize demand nodes =>
    simp only [labelMatch?, dite_true, dif_pos ((maskEqual_exact nodes nodes).mpr rfl)]
  case divide | weightedMultiply => simp only [labelMatch?, dite_true]

def bridge? (first last : CheckedPrimitiveRule profiles) : Option (ListedKernelRule profiles) := do
  let same ← labelMatch? first.right.label last.right.label
  let plan ← childPlan? first.right.children last.right.children
  if requested : last.sourceView.demand = first.sourceView.demand then
    some (bridge first last same.down requested plan)
  else none

end KernelReachRules
end Thesis.Causality.NativeDemandEncoding
