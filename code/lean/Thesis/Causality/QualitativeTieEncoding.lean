import Thesis.Causality.QualitativeTies
import Thesis.Probability.FiniteBinaryEncoding

namespace Thesis.Causality.QualitativeTies
open Probability FiniteBinaryEncoding

/-!
# Explicit matching inputs

The semantic matching has a function for its parents. Such a function
could be expensive if left supplied as an oracle. For the reduction
statements it is represented by a concrete list of parent entries.
The graph invariants certify well-formed input and erase at execution.
-/

private def parentAt (entries : List (Option (Fin n))) (length : entries.length = n) (index : Fin n) : Option (Fin n) :=
  entries[index.val]'(length.symm ▸ index.isLt)

structure ExplicitInstance where
  count : Nat
  parents : List (Option (Fin count))
  parentCount : parents.length = count
  parentEarlier : ∀ {child source}, parentAt parents parentCount child = some source → source.val < child.val
  parentRoot : ∀ {child source}, parentAt parents parentCount child = some source → parentAt parents parentCount source = none
  uniqueChild : ∀ {left right source},
    parentAt parents parentCount left = some source → parentAt parents parentCount right = some source → left = right
  ties : List (Tie count)

def ExplicitInstance.toInstance (problem : ExplicitInstance) : Instance :=
  ⟨problem.count, ⟨parentAt problem.parents problem.parentCount,
    problem.parentEarlier, problem.parentRoot, problem.uniqueChild⟩, problem.ties⟩

private theorem parentAt_map (fn : Fin n → Option (Fin n)) (index : Fin n) (length) :
    parentAt ((List.finRange n).map fn) length index = fn index := by
  simp [parentAt]

def Instance.explicit (problem : Instance) : ExplicitInstance where
  count := problem.count
  parents := (List.finRange problem.count).map problem.graph.parent
  parentCount := by simp
  parentEarlier := fun eq => problem.graph.parentEarlier (by simpa only [parentAt_map] using eq)
  parentRoot := fun eq => by
    simp only [parentAt_map] at eq ⊢
    exact problem.graph.parentRoot eq
  uniqueChild := fun left right => by
    simp only [parentAt_map] at left right
    exact problem.graph.uniqueChild left right
  ties := problem.ties

theorem Instance.explicit_roundtrip (problem : Instance) : problem.explicit.toInstance = problem := by
  have matchingExt {n : Nat} {a b : Matching n} (same : a.parent = b.parent) : a = b := by
    cases a
    cases b
    simp only at same
    cases same
    rfl
  cases problem with
  | mk count graph ties =>
    change Instance.mk count _ ties = Instance.mk count graph ties
    congr 1
    apply matchingExt
    funext i
    exact parentAt_map graph.parent i (by simp)

private def padName (count : Nat) : List Bool := List.replicate (nameWidth count) false

private def parentBits : Option (Fin n) → List Bool
  | none => false :: padName n
  | some value => true :: name value

private def experimentBits : Experiment n → List Bool
  | .observe => false :: false :: padName n
  | .set node value => true :: value :: name node

private def literalBits (event : Literal n) : List Bool := event.value :: name event.node

private def tieBits (tie : Tie n) : List Bool :=
  experimentBits tie.experiment ++ literalBits tie.left ++ literalBits tie.right

private theorem parentBits_length (parent : Option (Fin n)) : (parentBits parent).length = nameWidth n + 1 := by
  cases parent <;> simp [parentBits, padName, name_length]

private theorem experimentBits_length (experiment : Experiment n) : (experimentBits experiment).length = nameWidth n + 2 := by
  cases experiment <;> simp [experimentBits, padName, name_length]

private theorem tieBits_length (tie : Tie n) : (tieBits tie).length = 3 * nameWidth n + 4 := by
  simp only [tieBits, List.length_append, experimentBits_length, literalBits, List.length_cons, name_length]
  omega

def ExplicitInstance.encode (problem : ExplicitInstance) : List Bool :=
  List.replicate problem.count true ++ false ::
    (sequence parentBits problem.parents ++ sequence tieBits problem.ties)

def ExplicitInstance.bitLength (problem : ExplicitInstance) : Nat :=
  3 + problem.count + problem.count * (nameWidth problem.count + 2) +
    problem.ties.length * (3 * nameWidth problem.count + 5)

private theorem sum_constant (items : List α) (value : Nat) : (items.map fun _ => value).sum = items.length * value := by
  induction items with
  | nil => simp
  | cons first rest ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem ExplicitInstance.encode_length (problem : ExplicitInstance) : problem.encode.length = problem.bitLength := by
  simp only [encode, List.length_append, List.length_cons, List.length_replicate, sequence_length,
    parentBits_length, tieBits_length, bitLength]
  have h₁ : (fun (_ : Option (Fin problem.count)) => 1 + (nameWidth problem.count + 1)) =
      fun _ => nameWidth problem.count + 2 := by funext _; omega
  have h₂ : (fun (_ : Tie problem.count) => 1 + (3 * nameWidth problem.count + 4)) =
      fun _ => 3 * nameWidth problem.count + 5 := by funext _; omega
  rw [h₁, h₂, sum_constant, sum_constant]
  simp only [problem.parentCount]
  omega

end Thesis.Causality.QualitativeTies
