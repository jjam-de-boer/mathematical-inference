import Thesis.CausalTransport.NativeStrictProductElision
import Thesis.CausalTransport.NativeRewriteChildren

namespace Thesis.Causality.NativeDemandEncoding

open Probability NativeDemandTyping

/-!
# Product runs over literal kernels

A chain changes the live factor list only at literal kernels. Between
chain steps a factor can follow a local checked trace. The finite
representation will retain the literal endpoints of those local traces
and allow their proof to be supplied by a relation on kernels.
-/

variable {S : ObservedSignature.{0}} {P : FiniteLatentProjection S}
variable {profiles : List (NativeTemplateInstance P)} {demand : Demand profiles}

namespace StrictChain

def sourceKernel (chain : StrictChain profiles demand) : Kernel S :=
  ⟨NodeSet.union chain.y chain.z, chain.x, chain.w⟩

def firstKernel (chain : StrictChain profiles demand) : Kernel S :=
  ⟨chain.y, chain.x, NodeSet.union chain.z chain.w⟩

def secondKernel (chain : StrictChain profiles demand) : Kernel S :=
  ⟨chain.z, chain.x, chain.w⟩

end StrictChain

inductive KernelProductMove (demand : Demand profiles) (relation : Kernel S → Kernel S → Prop) :
    List (Kernel S) → List (Kernel S) → Prop where
  | perm {source target} (order : source.Perm target) : KernelProductMove demand relation source target
  | replace (before after : List (Kernel S)) (first last : Kernel S) (known : relation first last) :
      KernelProductMove demand relation (before ++ [first] ++ after) (before ++ [last] ++ after)
  | split (before after : List (Kernel S)) (chain : StrictChain profiles demand) :
      KernelProductMove demand relation (before ++ [chain.sourceKernel] ++ after)
        (before ++ [chain.firstKernel, chain.secondKernel] ++ after)
  | merge (before after : List (Kernel S)) (chain : StrictChain profiles demand) :
      KernelProductMove demand relation (before ++ [chain.firstKernel, chain.secondKernel] ++ after)
        (before ++ [chain.sourceKernel] ++ after)

/-- Bounds apply at each listed vertex, including the initial and final
ones. A replacement can use a checked trace of arbitrary length. -/
inductive KernelProductRun (demand : Demand profiles) (relation : Kernel S → Kernel S → Prop) :
    List (Kernel S) → List (Kernel S) → Prop where
  | nil {kernels : List (Kernel S)} (width : kernels.length ≤ S.count) :
      KernelProductRun demand relation kernels kernels
  | cons {source next target : List (Kernel S)} (width : source.length ≤ S.count)
      (move : KernelProductMove demand relation source next)
      (rest : KernelProductRun demand relation next target) :
      KernelProductRun demand relation source target

/-- Count the original occurrences, including the ones that project to
identity. This bound is independent of the cost of replaying AC moves. -/
inductive CountedProductRun (demand : Demand profiles) :
    Nat → List (Term profiles) → List (Term profiles) → Prop where
  | nil {factors : List (Term profiles)} (width : factors.length ≤ S.count) :
      CountedProductRun demand 0 factors factors
  | cons {count : Nat} {first middle last : List (Term profiles)}
      (width : first.length ≤ S.count) (move : StrictProductMove demand first middle)
      (rest : CountedProductRun demand count middle last) :
      CountedProductRun demand (count + 1) first last

namespace RewriteTrace

theorem countedProductProjection {first last : Term profiles} (trace : RewriteTrace profiles first last)
    (accepted : trace.check demand = true) (origins : ∀ term ∈ first.strictFactors, HasKernelOrigin demand term)
    (weight : (first.strictFactors.map Term.outcomeWeight).sum ≤ (S.count : Int)) :
    CountedProductRun demand trace.length (first.strictFactors.filter Term.productive)
      (last.strictFactors.filter Term.productive) := by
  induction trace with
  | nil term =>
    have width := StrictProductRun.productive_length_bound _ origins
    exact .nil (by omega)
  | cons occurrence tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp accepted
    have move := StrictProductMove.ofOccurrence occurrence head
    have next := ih rest (move.origins origins) (move.weight_eq ▸ weight)
    have width := StrictProductRun.productive_length_bound _ origins
    rcases move.productiveProjection with same | projected
    · exact .cons (by omega) (.perm (.refl _)) (same ▸ next)
    · exact .cons (by omega) projected next

theorem length_append {a b c : Term profiles} (first : RewriteTrace profiles a b)
    (last : RewriteTrace profiles b c) :
    (first.append last).length = first.length + last.length := by
  induction first with
  | nil => exact (Nat.zero_add _).symm
  | cons occurrence rest ih =>
    change (rest.append last).length + 1 = (rest.length + 1) + last.length
    rw [ih]
    omega

theorem length_reindex {a b c e : Term profiles} (trace : RewriteTrace profiles a b)
    (left : a = c) (right : b = e) :
    (trace.reindex left right).length = trace.length := by
  cases left
  cases right
  rfl

end RewriteTrace

end Thesis.Causality.NativeDemandEncoding
