import Thesis.CausalTransport.NativeFiniteRuleClosure
import Thesis.CausalTransport.NativeKernelProductRuns

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Finite keys and concrete witnesses for kernel reachability

A kernel fact joins two literal kernels under one demand. A product
fact starts at one literal kernel and records the current bounded list
of literal factors. Every stored key has a concrete original trace as
its witness. Literal joins use finite table equality.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)}

def maskEqual (first last : NodeSet S) : Bool :=
  NodeSet.subsetBool first last && NodeSet.subsetBool last first

theorem maskEqual_exact (first last : NodeSet S) : maskEqual first last = true ↔ first = last := by
  rw [maskEqual, Bool.and_eq_true_iff, NodeSet.subsetBool_eq_true_iff, NodeSet.subsetBool_eq_true_iff]
  exact ⟨fun ⟨forward, backward⟩ => NodeSet.eq_of_subset_of_subset forward backward, fun same => by
    cases same
    exact ⟨fun _ h => h, fun _ h => h⟩⟩

instance : DecidableEq (Kernel S) := fun first last =>
  let check := maskEqual first.outcome last.outcome &&
    (maskEqual first.action last.action && maskEqual first.condition last.condition)
  decidable_of_iff (check = true) (by
    cases first
    cases last
    simp only [check, Bool.and_eq_true_iff, maskEqual_exact, Kernel.mk.injEq])

instance : DecidableEq (Demand profiles) := fun first last =>
  decidable_of_iff (demandEqual profiles first last = true) (demandEqual_exact ..)

inductive KernelReachKey (profiles : List (NativeTemplateInstance P)) where
  | literal (demand : Demand profiles) (first last : Kernel S)
  | product (demand : Demand profiles) (first : Kernel S) (factors : List (Kernel S))
  deriving DecidableEq

namespace KernelReachKey

def literalTerms (demand : Demand profiles) (factors : List (Kernel S)) : Term profiles :=
  Term.strictProduct demand (factors.map (Term.kernel demand))

def source : KernelReachKey profiles → Term profiles
  | .literal demand first _ | .product demand first _ => .kernel demand first

def target : KernelReachKey profiles → Term profiles
  | .literal demand _ last => .kernel demand last
  | .product demand _ factors => literalTerms demand factors

def requested : KernelReachKey profiles → Demand profiles
  | .literal demand .. | .product demand .. => demand

structure Witness (key : KernelReachKey profiles) where
  trace : RewriteTrace profiles key.source key.target
  checked : trace.check key.requested = true

abbrev Rule (profiles : List (NativeTemplateInstance P)) :=
  FiniteRuleClosure.Rule (Witness (profiles := profiles))

/-- The factor list carrier is bounded in width independently of the
sizes and lengths of the local expressions and traces. -/
def listsUpTo (kernels : List (Kernel S)) : Nat → List (List (Kernel S))
  | 0 => [[]]
  | n + 1 => [] :: kernels.flatMap (fun entry => (listsUpTo kernels n).map (entry :: ·))

theorem mem_listsUpTo {kernels : List (Kernel S)} {bound : Nat} {factors : List (Kernel S)}
    (width : factors.length ≤ bound) (listed : ∀ entry ∈ factors, entry ∈ kernels) :
    factors ∈ listsUpTo kernels bound := by
  induction bound generalizing factors with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero width)
    subst factors
    exact List.mem_cons_self
  | succ bound ih =>
    cases factors with
    | nil => exact List.mem_cons_self
    | cons first rest =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨first, listed _ List.mem_cons_self, List.mem_map_of_mem
        (ih (Nat.le_of_succ_le_succ width) (fun entry member => listed entry (List.mem_cons_of_mem _ member)))⟩

def catalogue (profiles : List (NativeTemplateInstance P)) : List (KernelReachKey profiles) :=
  let kernels := Symbol.kernels S
  let products := listsUpTo kernels S.count
  (demandCatalogue profiles).flatMap fun demand =>
    kernels.flatMap fun first =>
      kernels.map (.literal demand first) ++ products.map (.product demand first)

theorem mem_literal (demand : Demand profiles) (first last : Kernel S) :
    KernelReachKey.literal demand first last ∈ catalogue profiles := by
  exact List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _,
    List.mem_flatMap.mpr ⟨first, Symbol.mem_kernels _ _, List.mem_append_left _
      (List.mem_map_of_mem (Symbol.mem_kernels _ last))⟩⟩

theorem mem_product (demand : Demand profiles) (first : Kernel S) (factors : List (Kernel S))
    (width : factors.length ≤ S.count) : KernelReachKey.product demand first factors ∈ catalogue profiles := by
  exact List.mem_flatMap.mpr ⟨demand, mem_demandCatalogue profiles _,
    List.mem_flatMap.mpr ⟨first, Symbol.mem_kernels _ _, List.mem_append_right _
      (List.mem_map_of_mem (mem_listsUpTo width (fun entry _ => Symbol.mem_kernels _ entry)))⟩⟩

end KernelReachKey
end Thesis.Causality.NativeDemandEncoding
