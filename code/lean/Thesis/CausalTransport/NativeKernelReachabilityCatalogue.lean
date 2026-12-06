import Thesis.CausalTransport.NativeKernelReachabilityRules

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping KernelReachKey FiniteRuleClosure KernelReachRules

/-!
# Enumerate the finite kernel rule system

The catalogue is explicit so that saturation can terminate by missing
facts. It enumerates masks and fixed-width lists of literal kernels.
It never enumerates arbitrary term trees or traces.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

namespace KernelReachCatalogue

private def supportedRefl (demand : Demand profiles) (current : Kernel S) : List (ListedKernelRule profiles) :=
  if supported : NativeDemandTyping.check profiles (.kernel current) demand = true then [reflexive demand current supported]
  else []

def initialProduct (demand : Demand profiles) (current : Kernel S) : List (ListedKernelRule profiles) :=
  if width : 1 ≤ S.count then [startProduct demand current width] else []

/-- These rules require no facts from the table. Empty-outcome joins can
be considered at initialization alongside supported reflexivity. -/
def seeds (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  (demandCatalogue profiles).flatMap fun demand =>
    (Symbol.kernels S).flatMap fun first =>
      supportedRefl demand first ++
        (Symbol.kernels S).flatMap fun last => (emptyJoin? demand first last).toList

def joins (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  (demandCatalogue profiles).flatMap fun demand =>
    (Symbol.kernels S).flatMap fun first =>
      initialProduct demand first ++
        (Symbol.kernels S).flatMap fun last =>
          finishProduct demand first last ::
            (Symbol.kernels S).map fun middle => concatenate demand first middle last

def trivial (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  seeds profiles ++ joins profiles

def ground (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  let primitives := CheckedPrimitiveRule.catalogue profiles
  primitives.flatMap fun first =>
    ([false, true].filterMap (direct? first)) ++ (primitives.filterMap (bridge? first))

/-- Reserve at least one slot for the changed block. Enumerating
contexts separately at the full width would create a much larger
Cartesian product of pairs that can never be used by a rule. -/
def contexts (signature : ObservedSignature) : List (List (Kernel signature) × List (Kernel signature)) :=
  let kernels := Symbol.kernels signature
  (listsUpTo kernels (signature.count - 1)).flatMap fun before =>
    (listsUpTo kernels (signature.count - 1 - before.length)).map fun after => (before, after)

theorem mem_contexts {before after : List (Kernel S)} {block : List (Kernel S)}
    (nonempty : block ≠ []) (width : (before ++ block ++ after).length ≤ S.count) :
    (before, after) ∈ contexts S := by
  have positive := List.length_pos_iff.mpr nonempty
  simp only [List.length_append] at width
  refine List.mem_flatMap.mpr ⟨before, mem_listsUpTo (by omega) (fun k _ => Symbol.mem_kernels _ k), ?_⟩
  exact List.mem_map_of_mem (mem_listsUpTo (by omega) (fun k _ => Symbol.mem_kernels _ k))

def replace? (demand : Demand profiles) (start : Kernel S) (context : List (Kernel S) × List (Kernel S))
    (first last : Kernel S) : Option (ListedKernelRule profiles) :=
  if width : (context.1 ++ [last] ++ context.2).length ≤ S.count then
    some (replaceFactor demand start context.1 context.2 first last width)
  else none

def swap? (demand : Demand profiles) (start : Kernel S) (context : List (Kernel S) × List (Kernel S))
    (first second : Kernel S) : Option (ListedKernelRule profiles) :=
  if width : (context.1 ++ [second, first] ++ context.2).length ≤ S.count then
    some (swapFactors demand start context.1 context.2 first second width)
  else none

def localProducts (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  let kernels := Symbol.kernels S
  (demandCatalogue profiles).flatMap fun demand =>
    kernels.flatMap fun start =>
      (contexts S).flatMap fun context =>
        kernels.flatMap fun first =>
          (kernels.filterMap (replace? demand start context first)) ++
            (kernels.filterMap (swap? demand start context first))

def splitRows (rule : CheckedPrimitiveRule profiles) (view : ChainView rule)
    (start : Kernel S) (context : List (Kernel S) × List (Kernel S)) : List (ListedKernelRule profiles) :=
  let split := if width : (context.1 ++ [view.first, view.second] ++ context.2).length ≤ S.count then
    [splitFactor rule view start context.1 context.2 width] else []
  let merge := if width : (context.1 ++ [rule.sourceView.current] ++ context.2).length ≤ S.count then
    [mergeFactors rule view start context.1 context.2 width] else []
  split ++ merge

def chainProducts (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  (CheckedPrimitiveRule.catalogue profiles).flatMap fun rule =>
    match chainView? rule with
    | none => []
    | some view =>
      (Symbol.kernels S).flatMap fun start =>
        (contexts S).flatMap fun context => splitRows rule view start context

def rows (profiles : List (NativeTemplateInstance P)) : List (ListedKernelRule profiles) :=
  trivial profiles ++ ground profiles ++ localProducts profiles ++ chainProducts profiles

def rules (profiles : List (NativeTemplateInstance P)) : List (KernelReachKey.Rule profiles) :=
  (rows profiles).map Subtype.val

theorem covered (row : KernelReachKey.Rule profiles) (member : row ∈ rules profiles) :
    row.output ∈ catalogue profiles := by
  obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
  exact entry.property

theorem trivial_mem {entry : ListedKernelRule profiles} (member : entry ∈ trivial profiles) :
    entry.val ∈ rules profiles :=
  List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member)))

theorem ground_mem {entry : ListedKernelRule profiles} (member : entry ∈ ground profiles) :
    entry.val ∈ rules profiles :=
  List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member)))

theorem local_mem {entry : ListedKernelRule profiles} (member : entry ∈ localProducts profiles) :
    entry.val ∈ rules profiles :=
  List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ member))

theorem chain_mem {entry : ListedKernelRule profiles} (member : entry ∈ chainProducts profiles) :
    entry.val ∈ rules profiles :=
  List.mem_map_of_mem (List.mem_append_right _ member)

theorem reflexive_mem (demand : Demand profiles) (current : Kernel S)
    (supported : NativeDemandTyping.check profiles (.kernel current) demand = true) :
    (reflexive demand current supported).val ∈ rules profiles := by
  apply trivial_mem
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨current, Symbol.mem_kernels _ _, List.mem_append_left _ ?_⟩⟩
  simp only [supportedRefl, dif_pos supported, List.mem_cons, true_or]

theorem startProduct_mem (demand : Demand profiles) (current : Kernel S) (width : 1 ≤ S.count) :
    (startProduct demand current width).val ∈ rules profiles := by
  apply trivial_mem
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨current, Symbol.mem_kernels _ _, List.mem_append_left _ ?_⟩⟩
  simp only [initialProduct, dif_pos width, List.mem_cons, true_or]

theorem finishProduct_mem (demand : Demand profiles) (first last : Kernel S) :
    (finishProduct demand first last).val ∈ rules profiles := by
  apply trivial_mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨first, Symbol.mem_kernels _ _, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨last, Symbol.mem_kernels _ _, List.mem_cons_self⟩)⟩⟩

theorem concatenate_mem (demand : Demand profiles) (first middle last : Kernel S) :
    (concatenate demand first middle last).val ∈ rules profiles := by
  apply trivial_mem
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨first, Symbol.mem_kernels _ _, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨last, Symbol.mem_kernels _ _, List.mem_cons_of_mem _ (List.mem_map_of_mem
        (Symbol.mem_kernels _ middle))⟩)⟩⟩


theorem emptyJoin_mem {demand : Demand profiles} {first last : Kernel S} {entry : ListedKernelRule profiles}
    (built : emptyJoin? demand first last = some entry) : entry.val ∈ rules profiles := by
  apply trivial_mem
  apply List.mem_append_left
  refine List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨first, Symbol.mem_kernels _ _, List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨last, Symbol.mem_kernels _ _, ?_⟩)⟩⟩
  rw [built]
  exact List.mem_cons_self

theorem direct_mem (rule : CheckedPrimitiveRule profiles) (last : LiteralView rule.right)
    (same : last.demand = rule.sourceView.demand) (reverse : Bool) :
    (direct rule last same reverse).val ∈ rules profiles := by
  apply ground_mem
  refine List.mem_flatMap.mpr ⟨rule, rule.mem_catalogue, List.mem_append_left _ (List.mem_filterMap.mpr
    ⟨reverse, by cases reverse <;> simp only [List.mem_cons, true_or, or_true], ?_⟩)⟩
  simp only [direct?, Term.literal?_of_view rule.right last, Option.bind_eq_bind, Option.bind_some, dif_pos same]

theorem bridge_mem {first last : CheckedPrimitiveRule profiles} {entry : ListedKernelRule profiles}
    (built : bridge? first last = some entry) : entry.val ∈ rules profiles := by
  apply ground_mem
  exact List.mem_flatMap.mpr ⟨first, first.mem_catalogue, List.mem_append_right _
    (List.mem_filterMap.mpr ⟨last, last.mem_catalogue, built⟩)⟩

theorem replace_mem (demand : Demand profiles) (start : Kernel S) (before after : List (Kernel S))
    (first last : Kernel S) (width : (before ++ [last] ++ after).length ≤ S.count) :
    (replaceFactor demand start before after first last width).val ∈ rules profiles := by
  apply local_mem
  refine List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨start, Symbol.mem_kernels _ _, List.mem_flatMap.mpr
      ⟨(before, after), mem_contexts (List.cons_ne_nil _ _) width, List.mem_flatMap.mpr
        ⟨first, Symbol.mem_kernels _ _, List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨last, Symbol.mem_kernels _ _, ?_⟩)⟩⟩⟩⟩
  simp only [replace?, dif_pos width]

theorem swap_mem (demand : Demand profiles) (start : Kernel S) (before after : List (Kernel S))
    (first second : Kernel S) (width : (before ++ [second, first] ++ after).length ≤ S.count) :
    (swapFactors demand start before after first second width).val ∈ rules profiles := by
  apply local_mem
  refine List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _, List.mem_flatMap.mpr
    ⟨start, Symbol.mem_kernels _ _, List.mem_flatMap.mpr
      ⟨(before, after), mem_contexts (List.cons_ne_nil _ _) width, List.mem_flatMap.mpr
        ⟨first, Symbol.mem_kernels _ _, List.mem_append_right _ (List.mem_filterMap.mpr
          ⟨second, Symbol.mem_kernels _ _, ?_⟩)⟩⟩⟩⟩
  simp only [swap?, dif_pos width]

theorem split_mem (rule : CheckedPrimitiveRule profiles) (view : ChainView rule) (start : Kernel S)
    (before after : List (Kernel S)) (width : (before ++ [view.first, view.second] ++ after).length ≤ S.count) :
    (splitFactor rule view start before after width).val ∈ rules profiles := by
  apply chain_mem
  refine List.mem_flatMap.mpr ⟨rule, rule.mem_catalogue, ?_⟩
  rw [chainView?_exact rule view]
  refine List.mem_flatMap.mpr ⟨start, Symbol.mem_kernels _ _, List.mem_flatMap.mpr
    ⟨(before, after), mem_contexts (List.cons_ne_nil _ _) width, List.mem_append_left _ ?_⟩⟩
  simp only [dif_pos width, List.mem_cons, true_or]

theorem merge_mem (rule : CheckedPrimitiveRule profiles) (view : ChainView rule) (start : Kernel S)
    (before after : List (Kernel S)) (width : (before ++ [rule.sourceView.current] ++ after).length ≤ S.count) :
    (mergeFactors rule view start before after width).val ∈ rules profiles := by
  apply chain_mem
  refine List.mem_flatMap.mpr ⟨rule, rule.mem_catalogue, ?_⟩
  rw [chainView?_exact rule view]
  refine List.mem_flatMap.mpr ⟨start, Symbol.mem_kernels _ _, List.mem_flatMap.mpr
    ⟨(before, after), mem_contexts (List.cons_ne_nil _ _) width, List.mem_append_right _ ?_⟩⟩
  simp only [dif_pos width, List.mem_cons, true_or]

end KernelReachCatalogue
end Thesis.Causality.NativeDemandEncoding
