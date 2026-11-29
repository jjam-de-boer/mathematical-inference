import Thesis.Causality.SharedResponseModel

/-!
# Evaluating staged mechanisms in an actual SCM

Nodes carry independently declared finite types in topological order.
Every mechanism may use earlier nodes. The complete data of one sampled
unit supplies its mechanism responses. Reusing the shared-response
realization gives an actual native SCM and connects staged evaluation
to its interventional semantics.
-/

namespace Thesis.Causality.FeedForwardSCM

open Probability

structure Alphabet (A : Type) where
  labels : FiniteWitness A
  default : A

def Alphabet.vector (alphabet : Alphabet A) (length : Nat) : Alphabet (Fin length → A) :=
  ⟨FiniteProduct.finiteWitness length (fun _ => A) (fun _ => alphabet.labels.enumeration)
    (fun _ => alphabet.labels.enumeration_complete) (fun _ => alphabet.labels.decidableEq),
    fun _ => alphabet.default⟩

def Alphabet.bool : Alphabet Bool :=
  ⟨FiniteWitness.ofList [false, true] (by intro value; cases value <;> simp) (by decide), false⟩

/-- The edges permit exactly the earlier values as inputs. Mechanisms
declare the particular inputs they use in their definitions. -/
def signature (Value : Fin n → Type) (alphabet : (i : Fin n) → Alphabet (Value i)) :
    ObservedSignature.{0} where
  count := n
  Value := Value
  valueEnumeration i :=
    letI := (alphabet i).labels.decidableEq
    deduplicate (alphabet i).labels.enumeration
  value_complete i a := by
    letI := (alphabet i).labels.decidableEq
    apply (mem_deduplicate _ _).mpr
    exact (alphabet i).labels.enumeration_complete a
  value_nodup i := by
    letI := (alphabet i).labels.decidableEq
    exact deduplicate_nodup _
  defaultValue i := (alphabet i).default
  valueDecidableEq i := (alphabet i).labels.decidableEq
  directed parent child := decide (parent.val < child.val)
  directed_earlier present := of_decide_eq_true present

abbrev Mechanisms (S : ObservedSignature.{0}) (UnitState : Type) :=
  UnitState → (child : Fin S.count) → S.ParentValues child → S.Value child

def Mechanisms.table (run : Mechanisms S UnitState) (unit : UnitState) : SharedResponse.Table S :=
  fun child => FiniteFunctionTable.tabulate (SharedResponse.parentWitness S child) (run unit child)

def Mechanisms.model (run : Mechanisms S UnitState) (law : FiniteProbRecord UnitState) : ExactModel S :=
  SharedResponse.model S (law.map run.table)

/-- Verify a proposed execution by checking that each node satisfies its
equation with the earlier values of that execution. -/
theorem Mechanisms.eval_eq (run : Mechanisms S UnitState) (unit : UnitState)
    (setting : HardIntervention S) (execution : S.Assignment)
    (equations : ∀ child, (match setting.value child with
      | some value => value
      | none => run unit child (fun parent _ => execution parent)) = execution child)
    (child : Fin S.count) :
    SharedResponse.evalNode S setting.value (run.table unit) child = execution child := by
  rw [SharedResponse.evalNode]
  cases assigned : setting.value child with
  | some value =>
    have expected := equations child
    rw [assigned] at expected
    exact expected
  | none =>
    have expected := equations child
    rw [assigned] at expected
    unfold SharedResponse.lookup Mechanisms.table FiniteFunctionTable.lookup FiniteFunctionTable.tabulate
    rw [(SharedResponse.parentWitness S child).decode_encode]
    rw [← expected]
    apply congrArg (run unit child)
    funext parent edge
    exact run.eval_eq unit setting execution equations parent
termination_by child.val
decreasing_by exact S.directed_earlier edge

/-- The execution of the actual native model has the law of the verified
staged program, including on a hard setting of any node. -/
theorem Mechanisms.interventionalValue (run : Mechanisms S UnitState)
    (law : FiniteProbRecord UnitState) (action : HardIntervention S)
    (execution : UnitState → S.Assignment)
    (equations : ∀ unit child, (match action.value child with
      | some value => value
      | none => run unit child (fun parent _ => execution unit parent)) = execution unit child)
    (event : Event S.Assignment) :
    QProb.Equiv ((run.model law).interventionalValue action.value event)
      (law.probVal (fun unit => event (execution unit))) := by
  refine QProb.equiv_trans (SharedResponse.model_interventionalValue S _ _ _) ?_
  refine QProb.equiv_trans (law.map_probVal run.table _) ?_
  apply law.probVal_congr
  intro unit
  apply congrArg event
  funext child
  exact run.eval_eq unit action (execution unit) (equations unit) child

end Thesis.Causality.FeedForwardSCM
