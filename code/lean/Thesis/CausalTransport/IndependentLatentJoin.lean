import Thesis.CausalTransport.LatentRootNativeEvaluation
import Thesis.Probability.FiniteSignedProduct
import Thesis.Probability.FiniteProductBlocks

namespace Thesis.Causality.FiniteLatentSCM

open Probability

/-!
# Combine two independent root models on one undirected signature

The join keeps both lists of roots. It draws their assignments
independently and combines the two local outputs at each observed node.
It adds exactly the union of the two bidirected projections. The
evaluation theorem requires that the common signature have no directed
edges, so each local output can be evaluated without reading a combined
output at an earlier node.
-/

variable {S : ObservedSignature.{0}} (left right : FiniteLatentSCM S)

private structure RootData where
  Value : Type
  values : List Value
  complete : ∀ value, value ∈ values
  decEq : DecidableEq Value
  factor : FiniteProbRecord Value

private def rootData (model : FiniteLatentSCM S) (source : Fin model.latent.count) : RootData :=
  ⟨model.latent.Value source, model.latent.valueEnumeration source, model.latent.value_complete source,
    model.latent.valueDecidableEq source, model.factor source⟩

private def joinedRoot (index : Fin (left.latent.count + right.latent.count)) : RootData :=
  Fin.addCases (rootData left) (rootData right) index

private abbrev joinValue (index : Fin (left.latent.count + right.latent.count)) : Type :=
  (joinedRoot left right index).Value

private theorem leftRoot (i : Fin left.latent.count) :
    joinedRoot left right (i.castAdd right.latent.count) = rootData left i :=
  Fin.addCases_left i

private theorem rightRoot (i : Fin right.latent.count) :
    joinedRoot left right (Fin.natAdd left.latent.count i) = rootData right i :=
  Fin.addCases_right i

private def joinLatent : LatentExtension S where
  count := left.latent.count + right.latent.count
  Value := joinValue left right
  valueEnumeration := fun i => (joinedRoot left right i).values
  value_complete := fun i => (joinedRoot left right i).complete
  valueDecidableEq := fun i => (joinedRoot left right i).decEq
  incident := Fin.addCases left.latent.incident right.latent.incident

private def packLeft (i : Fin left.latent.count) (value : left.latent.Value i) :
    joinValue left right (i.castAdd right.latent.count) :=
  cast (congrArg RootData.Value (leftRoot left right i)).symm value

private def packRight (i : Fin right.latent.count) (value : right.latent.Value i) :
    joinValue left right (Fin.natAdd left.latent.count i) :=
  cast (congrArg RootData.Value (rightRoot left right i)).symm value

private def joinAssignment (pair : left.latent.Assignment × right.latent.Assignment) :
    (joinLatent left right).Assignment :=
  Fin.addCases (motive := fun source => joinValue left right source)
    (fun source => packLeft left right source (pair.1 source))
    (fun source => packRight left right source (pair.2 source))

private abbrev joinFactor (index : Fin (left.latent.count + right.latent.count)) :
    FiniteProbRecord (joinValue left right index) := (joinedRoot left right index).factor

private theorem rootMass_cast {a b : RootData} (equal : a = b) (test : Event a.Value) :
    a.factor.probVal test =
      b.factor.probVal (fun value => test (cast (congrArg RootData.Value equal).symm value)) := by
  cases equal
  rfl

private def leftTest
    (events : ((index : Fin (left.latent.count + right.latent.count)) → joinValue left right index → Bool)) (index : Fin left.latent.count) (value : left.latent.Value index) : Bool :=
  events (index.castAdd right.latent.count) (packLeft left right index value)

private def rightTest
    (events : ((index : Fin (left.latent.count + right.latent.count)) → joinValue left right index → Bool)) (index : Fin right.latent.count) (value : right.latent.Value index) : Bool :=
  events (Fin.natAdd left.latent.count index) (packRight left right index value)

private theorem joinRectangle (events : ((index : Fin (left.latent.count + right.latent.count)) → joinValue left right index → Bool))
    (pair : left.latent.Assignment × right.latent.Assignment) :
    (joinLatent left right).rectangularEvent events (joinAssignment left right pair) =
      (left.latent.rectangularEvent (leftTest left right events) pair.1 &&
        right.latent.rectangularEvent (rightTest left right events) pair.2) := by
  apply Bool.eq_iff_iff.mpr
  unfold LatentExtension.rectangularEvent
  rw [FiniteProduct.rectangularEvent_eq_true_iff, Bool.and_eq_true_iff,
    FiniteProduct.rectangularEvent_eq_true_iff, FiniteProduct.rectangularEvent_eq_true_iff]
  constructor
  · intro test
    constructor
    · intro i
      simpa only [leftTest, joinAssignment, Fin.addCases_left] using test (i.castAdd right.latent.count)
    · intro i
      simpa only [rightTest, joinAssignment, Fin.addCases_right] using test (Fin.natAdd left.latent.count i)
  · intro test
    exact Fin.addCases (fun i => by simpa only [leftTest, joinAssignment, Fin.addCases_left] using test.1 i)
      (fun i => by simpa only [rightTest, joinAssignment, Fin.addCases_right] using test.2 i)

private theorem joinProductLaw (events : ((index : Fin (left.latent.count + right.latent.count)) → joinValue left right index → Bool)) :
    QProb.Equiv
      (((left.prior.product right.prior).map (joinAssignment left right)).probVal
        ((joinLatent left right).rectangularEvent events))
      (FiniteProduct.qProduct (left.latent.count + right.latent.count) (fun source =>
        (joinFactor left right source).probVal (events source))) := by
  refine QProb.equiv_trans ((left.prior.product right.prior).map_probVal _ _) ?_
  refine QProb.equiv_trans ((left.prior.product right.prior).probVal_congr _ _ (joinRectangle left right events)) ?_
  refine QProb.equiv_trans (left.prior.product_probVal right.prior _ _) ?_
  refine QProb.equiv_trans (QProb.mul_congr (left.product_law _) (right.product_law _)) ?_
  have l (i : Fin left.latent.count) :
      (joinFactor left right (i.castAdd right.latent.count)).probVal (events (i.castAdd right.latent.count)) =
        (left.factor i).probVal (leftTest left right events i) :=
    rootMass_cast (leftRoot left right i) _
  have r (i : Fin right.latent.count) :
      (joinFactor left right (Fin.natAdd left.latent.count i)).probVal (events (Fin.natAdd left.latent.count i)) =
        (right.factor i).probVal (rightTest left right events i) :=
    rootMass_cast (rightRoot left right i) _
  simp only [QProb.Equiv, QProb.mul, FiniteProduct.qProduct_num, FiniteProduct.qProduct_den,
    FiniteProduct.natProduct_append, l, r]
  ac_rfl

private def toLeftInputs (vertex : Fin S.count) (inputs : (joinLatent left right).Inputs vertex) :
    left.latent.Inputs vertex := fun root incident =>
  cast (congrArg RootData.Value (leftRoot left right root))
    (inputs (root.castAdd right.latent.count) (by simpa only [joinLatent, Fin.addCases_left] using incident))

private def toRightInputs (vertex : Fin S.count) (inputs : (joinLatent left right).Inputs vertex) :
    right.latent.Inputs vertex := fun root incident =>
  cast (congrArg RootData.Value (rightRoot left right root))
    (inputs (Fin.natAdd left.latent.count root) (by simpa only [joinLatent, Fin.addCases_right] using incident))

/-- The factor list is a disjoint union. The displayed prior is the
actual product of the original priors under the assignment embedding. -/
def independentJoin (combine : (vertex : Fin S.count) → S.Value vertex → S.Value vertex → S.Value vertex) :
    FiniteLatentSCM S where
  latent := joinLatent left right
  factor := joinFactor left right
  prior := (left.prior.product right.prior).map (joinAssignment left right)
  product_law := joinProductLaw left right
  mechanism := fun vertex parents inputs => combine vertex
    (left.mechanism vertex parents (toLeftInputs left right vertex inputs))
    (right.mechanism vertex parents (toRightInputs left right vertex inputs))

theorem independentJoin_projected (combine : (vertex : Fin S.count) → S.Value vertex → S.Value vertex → S.Value vertex)
    (first second : Fin S.count) :
    (left.independentJoin right combine).latent.projectedBidirected first second =
      (left.latent.projectedBidirected first second || right.latent.projectedBidirected first second) := by
  apply Bool.eq_iff_iff.mpr
  simp only [LatentExtension.projectedBidirected, independentJoin, Bool.and_eq_true_iff,
    finAny_eq_true_iff, Bool.or_eq_true_iff]
  constructor
  · rintro ⟨different, source, present⟩
    revert present
    refine Fin.addCases (motive := fun root =>
      ((joinLatent left right).incident root first = true ∧
        (joinLatent left right).incident root second = true) → _) ?_ ?_ source
    · intro root present
      exact Or.inl ⟨different, root, by simpa only [joinLatent, Fin.addCases_left] using present⟩
    · intro root present
      exact Or.inr ⟨different, root, by simpa only [joinLatent, Fin.addCases_right] using present⟩
  · rintro (⟨different, root, present⟩ | ⟨different, root, present⟩)
    · exact ⟨different, root.castAdd right.latent.count, by simpa only [joinLatent, Fin.addCases_left] using present⟩
    · exact ⟨different, Fin.natAdd left.latent.count root, by simpa only [joinLatent, Fin.addCases_right] using present⟩

private theorem join_eval (noDirected : ∀ first second, S.directed first second = false)
    (combine : (vertex : Fin S.count) → S.Value vertex → S.Value vertex → S.Value vertex)
    (pair : left.latent.Assignment × right.latent.Assignment) (vertex : Fin S.count) :
    (left.independentJoin right combine).eval (joinAssignment left right pair) vertex =
      combine vertex (left.eval pair.1 vertex) (right.eval pair.2 vertex) := by
  let joined := left.independentJoin right combine
  change joined.evalNodeUnder (noIntervention S) (joinAssignment left right pair) vertex =
    combine vertex (left.evalNodeUnder (noIntervention S) pair.1 vertex)
      (right.evalNodeUnder (noIntervention S) pair.2 vertex)
  rw [joined.evalNodeUnder_unforced _ _ _ rfl, left.evalNodeUnder_unforced _ _ _ rfl,
    right.evalNodeUnder_unforced _ _ _ rfl]
  have noParents (parent : Fin S.count) (edge : S.directed parent vertex = true) : False := by
    rw [noDirected] at edge
    cases edge
  have leftParents :
      (fun parent (edge : S.directed parent vertex = true) =>
        joined.evalNodeUnder (noIntervention S) (joinAssignment left right pair) parent) =
      fun parent (edge : S.directed parent vertex = true) => left.evalNodeUnder (noIntervention S) pair.1 parent := by
    funext parent edge
    exact False.elim (noParents parent edge)
  have rightParents :
      (fun parent (edge : S.directed parent vertex = true) =>
        joined.evalNodeUnder (noIntervention S) (joinAssignment left right pair) parent) =
      fun parent (edge : S.directed parent vertex = true) => right.evalNodeUnder (noIntervention S) pair.2 parent := by
    funext parent edge
    exact False.elim (noParents parent edge)
  have leftInputs :
      toLeftInputs left right vertex (fun root _ => joinAssignment left right pair root) =
      (fun root _ => pair.1 root) := by
    funext root incident
    simp only [toLeftInputs, joinAssignment, Fin.addCases_left, packLeft, cast_cast]
    exact cast_eq _ _
  have rightInputs :
      toRightInputs left right vertex (fun root _ => joinAssignment left right pair root) =
      (fun root _ => pair.2 root) := by
    funext root incident
    simp only [toRightInputs, joinAssignment, Fin.addCases_right, packRight, cast_cast]
    exact cast_eq _ _
  change combine vertex (left.mechanism vertex _ (toLeftInputs left right vertex _))
    (right.mechanism vertex _ (toRightInputs left right vertex _)) = _
  exact congr (congrArg (combine vertex) (congr (congrArg (left.mechanism vertex) leftParents) leftInputs))
    (congr (congrArg (right.mechanism vertex) rightParents) rightInputs)

/-- Compare every mixed event of the actual joined model with the
independent product of the original observational records. -/
theorem independentJoin_event
    (noDirected : ∀ first second, S.directed first second = false)
    (combine : (vertex : Fin S.count) → S.Value vertex → S.Value vertex → S.Value vertex)
    (event : Event S.Assignment) :
    QProb.Equiv ((left.independentJoin right combine).observationalValue event)
      ((left.observationalDist.product right.observationalDist).probVal
        (fun pair => event (fun vertex => combine vertex (pair.1 vertex) (pair.2 vertex)))) := by
  let joined := left.independentJoin right combine
  let target : Event (S.Assignment × S.Assignment) :=
    fun pair => event (fun vertex => combine vertex (pair.1 vertex) (pair.2 vertex))
  refine QProb.equiv_trans (joined.observationalValue_eq _) ?_
  refine QProb.equiv_trans ((left.prior.product right.prior).map_probVal (joinAssignment left right) _) ?_
  refine QProb.equiv_trans ((left.prior.product right.prior).probVal_congr _
    (fun pair => target (left.eval pair.1, right.eval pair.2)) (fun pair => ?_)) ?_
  · exact congrArg event (funext (join_eval left right noDirected combine pair))
  exact QProb.equiv_symm (QProb.equiv_trans
    ((left.prior.map left.eval).product_map_right_probVal right.prior right.eval target)
    (left.prior.product_map_left_probVal right.prior left.eval (fun pair => target (pair.1, right.eval pair.2))))

end Thesis.Causality.FiniteLatentSCM
