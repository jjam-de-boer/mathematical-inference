import Thesis.CausalTransport.HiddenDAGCollapse
import Thesis.Causality.LatentRootGrouping
import Thesis.Causality.ResponseParityMeasurement

namespace Thesis.Causality.ResponseParityMeasurement

open Probability

/-!
# Independent response mechanisms from separation in the projection

With fixed local parent rows, a response uses only the roots incident
to its output. Pairwise absence of bidirected edges prevents a root
from serving two marked outputs. Compute the owner of every collapsed
root, group the factors by owner, and use the exact finite product law.
The leftover group retains sources incident to none of the outputs.
-/

variable {S : ObservedSignature.{u}} {count : Nat}

/-- A family of distinct outputs with no bidirected edge between members.
Sources may still be shared with a reporter outside the family. -/
structure SeparatedOutputs (graph : ObservedGraph S) (count : Nat) where
  node : Fin count → Fin S.count
  distinct : ∀ i j, node i = node j → i = j
  separated : ∀ i j, i ≠ j → graph.bidirected (node i) (node j) = false

private theorem blockAccess {sources groups : Nat} {Value : Fin sources → Type u}
    {owner : Fin sources → Fin groups} (blocks : FiniteProductGrouping.GroupedAssignment Value owner)
    (source : Fin sources) {group : Fin groups} (owned : owner source = group) :
    FiniteProductGrouping.decode owner blocks source = blocks group source owned := by
  cases owned
  rfl

namespace SeparatedOutputs

variable {graph : ObservedGraph S} (outputs : SeparatedOutputs graph count)
variable (model : FiniteLatentSCM S)

def owner (source : Fin model.latent.count) : Fin (count + 1) :=
  match (List.finRange count).find? (fun i => model.latent.incident source (outputs.node i)) with
  | none => Fin.last count
  | some i => i.castSucc

theorem owner_eq_of_incident
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (source : Fin model.latent.count) (i : Fin count)
    (incident : model.latent.incident source (outputs.node i) = true) :
    outputs.owner model source = i.castSucc := by
  unfold owner
  split
  · rename_i missing
    exact False.elim (List.find?_eq_none.mp missing i (List.mem_finRange i) incident)
  · rename_i j found
    have present := List.find?_some found
    by_cases same : j = i
    · rw [same]
    have different : outputs.node j ≠ outputs.node i := fun equal => same (outputs.distinct j i equal)
    have clique := model.rootChildMask_isClique graph projected source
      (outputs.node j) (outputs.node i) present incident different
    rw [outputs.separated j i same] at clique
    cases clique

abbrev SourceBlock (i : Fin count) :=
  FiniteProductGrouping.Block model.latent.Value (outputs.owner model) i.castSucc

/-- The factor on the sources owned by one response. It retains all their
finite values and preserves their joint masses. -/
def factor (i : Fin count) : FiniteProbRecord (outputs.SourceBlock model i) :=
  FiniteProductGrouping.factor (outputs.owner model) model.factor i.castSucc

def localResponse
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (parentRows : (i : Fin count) → Bool → S.ParentValues (outputs.node i))
    (read : (i : Fin count) → S.Value (outputs.node i) → Bool)
    (i : Fin count) (block : outputs.SourceBlock model i) (setting : Bool) : Bool :=
  read i (model.mechanism (outputs.node i) (parentRows i setting)
    (fun source incident => block source (outputs.owner_eq_of_incident model projected source i incident)))

/-- The simultaneous parity event on the original latent prior is the
product of the individual response rates. This conclusion needs only the
observed projection and the specified local parent rows. -/
theorem parityProductOn
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (parentRows : (i : Fin count) → Bool → S.ParentValues (outputs.node i))
    (read : (i : Fin count) → S.Value (outputs.node i) → Bool) (active demand : Word count) :
    (model.prior.probVal (fun unit => (List.finRange count).all (fun i =>
      !active i || passes (demand i) (fun setting => read i (model.mechanism (outputs.node i) (parentRows i setting)
        (fun source _ => unit source)))))).Equiv
      (FiniteProduct.qProduct count (fun i => (outputs.factor model i).probVal
        (fun block => !active i || passes (demand i) (outputs.localResponse model projected parentRows read i block)))) := by
  let owner := outputs.owner model
  let grouped := FiniteProductGrouping.prior owner model.factor
  let localTests := fun i block => !active i || passes (demand i) (outputs.localResponse model projected parentRows read i block)
  let tests : (j : Fin (count + 1)) → FiniteProductGrouping.Block model.latent.Value owner j → Bool :=
    FiniteProduct.extend (fun _ => true) localTests
  have preserve := FiniteProductGrouping.decoded_probVal owner model.factor model.prior model.product_law
    model.latent.valueEnumeration model.latent.value_complete model.latent.valueDecidableEq
    (fun unit => (List.finRange count).all (fun i =>
      !active i || passes (demand i) (fun setting => read i (model.mechanism (outputs.node i) (parentRows i setting)
        (fun source _ => unit source)))))
  refine QProb.equiv_trans (QProb.equiv_symm preserve) ?_
  have event_eq (blocks : FiniteProductGrouping.GroupedAssignment model.latent.Value owner) :
      ((List.finRange count).all (fun i =>
        !active i || passes (demand i) (fun setting => read i (model.mechanism (outputs.node i) (parentRows i setting)
          (fun source _ => FiniteProductGrouping.decode owner blocks source))))) =
        FiniteProduct.rectangularEvent (count + 1) _ tests blocks := by
    have same (i : Fin count) (setting : Bool) :
        read i (model.mechanism (outputs.node i) (parentRows i setting)
          (fun source _ => FiniteProductGrouping.decode owner blocks source)) =
          outputs.localResponse model projected parentRows read i (blocks i.castSucc) setting := by
      unfold localResponse
      congr 2
      funext source incident
      exact blockAccess blocks source (outputs.owner_eq_of_incident model projected source i incident)
    simp only [FiniteProduct.rectangularEvent]
    rw [show tests (Fin.last count) (blocks (Fin.last count)) = true from by simp only [tests, FiniteProduct.extend_last], Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, FiniteProduct.rectangularEvent_eq_true_iff]
    have check (i : Fin count) :
        (fun setting => read i (model.mechanism (outputs.node i) (parentRows i setting)
          (fun source _ => FiniteProductGrouping.decode owner blocks source))) =
          outputs.localResponse model projected parentRows read i (blocks i.castSucc) := funext (same i)
    constructor
    · intro holds i
      simpa only [tests, FiniteProduct.extend_castSucc, localTests, ← check] using holds i (List.mem_finRange i)
    · intro holds i _
      simpa only [tests, FiniteProduct.extend_castSucc, localTests, ← check] using holds i
  refine QProb.equiv_trans (grouped.probVal_congr _ _ event_eq) ?_
  refine QProb.equiv_trans (FiniteProductGrouping.product_law owner model.factor tests) ?_
  have last : tests (Fin.last count) = topEvent := by
    simp only [tests, FiniteProduct.extend_last]
    rfl
  change QProb.Equiv
    (QProb.mul ((FiniteProductGrouping.factor owner model.factor (Fin.last count)).probVal (tests (Fin.last count)))
      (FiniteProduct.qProduct count (fun i =>
        (FiniteProductGrouping.factor owner model.factor i.castSucc).probVal (tests i.castSucc)))) _
  rw [last]
  refine QProb.equiv_trans (QProb.mul_congr
    (FiniteProductGrouping.factor owner model.factor (Fin.last count)).normalization ?_)
    (QProb.one_mul _)
  apply FiniteProduct.qProduct_congr count
  intro i
  rw [show tests i.castSucc = localTests i from FiniteProduct.extend_castSucc _ _ _]
  exact QProb.equiv_refl _


/-- The all-coordinate specialization of the masked product law. -/
theorem parityProduct
    (projected : ∀ first second, model.latent.projectedBidirected first second = graph.bidirected first second)
    (parentRows : (i : Fin count) → Bool → S.ParentValues (outputs.node i))
    (read : (i : Fin count) → S.Value (outputs.node i) → Bool) (demand : Word count) :
    (model.prior.probVal (fun unit => (List.finRange count).all (fun i =>
      passes (demand i) (fun setting => read i (model.mechanism (outputs.node i) (parentRows i setting)
        (fun source _ => unit source)))))).Equiv
      (FiniteProduct.qProduct count (fun i => (outputs.factor model i).probVal
        (fun block => passes (demand i) (outputs.localResponse model projected parentRows read i block)))) :=
  outputs.parityProductOn model projected parentRows read (fun _ => true) demand

end SeparatedOutputs
end Thesis.Causality.ResponseParityMeasurement
