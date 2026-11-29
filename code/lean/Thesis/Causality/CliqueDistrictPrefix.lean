import Thesis.Causality.CliqueDistrictResponse

namespace Thesis.Causality.CliqueDistrictPartition

open Probability

/-!
# Factor the observed topological prefixes

Fix an observed reference assignment. Checking that a generating
assignment matches a prefix is equivalent to checking each equation
in the prefix at the reference parent values. The directed graph
ensures that every parent of a checked node is checked earlier.

Each equation then concerns a single district source, so the prefix
event is a rectangle in the independent district prior. This works
even when the district labels interleave in the topological order.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S}
variable (districts : CliqueDistrictPartition graph)

def prefixEvent (reference : S.Assignment) (length : Nat) : Event S.Assignment :=
  fun actual => finAll S.count (fun node =>
    if node.val < length then decide (actual node = reference node) else true)

theorem prefixEvent_exact (reference actual : S.Assignment) (length : Nat) :
    prefixEvent reference length actual = true ↔
      ∀ node : Fin S.count, node.val < length → actual node = reference node := by
  constructor
  · intro accepted node earlier
    exact of_decide_eq_true (by simpa only [if_pos earlier] using (finAll_eq_true_iff _).mp accepted node)
  · intro agrees
    apply (finAll_eq_true_iff _).mpr
    intro node
    by_cases earlier : node.val < length
    · rw [if_pos earlier]
      exact decide_eq_true (agrees node earlier)
    · rw [if_neg earlier]

/-- Check only the nodes of this root in the given prefix. Cross-district
parent values are taken from the supplied assignment. -/
def districtPrefixEvent (reference : S.Assignment) (length : Nat) (root : Fin districts.rootCount) :
    Event (districts.responseLatent.Value root) :=
  fun table => finAll S.count (fun node =>
    if node.val < length then
      if owned : districts.childRoot node = root then
        decide (FiniteFunctionTable.lookup (SharedResponse.parentWitness S node) (table node owned)
          (fun parent _ => reference parent) = reference node)
      else true
    else true)

theorem districtPrefixEvent_exact (reference : S.Assignment) (length : Nat)
    (root : Fin districts.rootCount) (table : districts.responseLatent.Value root) :
    districts.districtPrefixEvent reference length root table = true ↔
      ∀ node : Fin S.count, node.val < length → ∀ owned : districts.childRoot node = root,
        FiniteFunctionTable.lookup (SharedResponse.parentWitness S node) (table node owned)
          (fun parent _ => reference parent) = reference node := by
  constructor
  · intro accepted node earlier owned
    exact of_decide_eq_true (by
      simpa only [if_pos earlier, dif_pos owned] using (finAll_eq_true_iff _).mp accepted node)
  · intro agrees
    apply (finAll_eq_true_iff _).mpr
    intro node
    by_cases earlier : node.val < length
    · rw [if_pos earlier]
      by_cases owned : districts.childRoot node = root
      · rw [dif_pos owned]
        exact decide_eq_true (agrees node earlier owned)
      · rw [dif_neg owned]
    · rw [if_neg earlier]

private theorem factual_row (laws : districts.ResponseLaws) (unit : districts.responseLatent.Assignment)
    (node : Fin S.count) :
    (districts.responseModel laws).evalNodeUnder (FiniteLatentSCM.noIntervention S) unit node =
      FiniteFunctionTable.lookup (SharedResponse.parentWitness S node) (unit (districts.childRoot node) node rfl)
        (fun parent _ => (districts.responseModel laws).evalNodeUnder (FiniteLatentSCM.noIntervention S) unit parent) := by
  rw [FiniteLatentSCM.evalNodeUnder] <;> rfl

private theorem evalNode_of_rows (laws : districts.ResponseLaws) (unit : districts.responseLatent.Assignment)
    (reference : S.Assignment) (length : Nat)
    (rows : ∀ root, ∀ node : Fin S.count, node.val < length → ∀ owned : districts.childRoot node = root,
      FiniteFunctionTable.lookup (SharedResponse.parentWitness S node) (unit root node owned)
        (fun parent _ => reference parent) = reference node)
    (node : Fin S.count) (earlier : node.val < length) :
    (districts.responseModel laws).evalNodeUnder (FiniteLatentSCM.noIntervention S) unit node = reference node := by
  rw [districts.factual_row laws unit node]
  have parents : (fun parent (_ : S.directed parent node = true) =>
      (districts.responseModel laws).evalNodeUnder (FiniteLatentSCM.noIntervention S) unit parent) =
      (fun parent _ => reference parent) := by
    funext parent edge
    exact evalNode_of_rows laws unit reference length rows parent (Nat.lt_trans (S.directed_earlier edge) earlier)
  rw [parents]
  exact rows _ node earlier rfl
termination_by node.val
decreasing_by exact S.directed_earlier edge

private theorem evalUnder_prefixEvent (laws : districts.ResponseLaws) (reference : S.Assignment)
    (length : Nat) (unit : districts.responseLatent.Assignment) :
    prefixEvent reference length ((districts.responseModel laws).evalUnder (FiniteLatentSCM.noIntervention S) unit) =
      FiniteProduct.rectangularEvent _ _ (districts.districtPrefixEvent reference length) unit := by
  apply Bool.eq_iff_iff.mpr
  rw [prefixEvent_exact, FiniteProduct.rectangularEvent_eq_true_iff]
  constructor
  · intro matchesPrefix root
    apply (districts.districtPrefixEvent_exact reference length root (unit root)).mpr
    intro node earlier owned
    subst root
    have row := districts.factual_row laws unit node
    have parents : (fun parent (_ : S.directed parent node = true) =>
        (districts.responseModel laws).evalNodeUnder (FiniteLatentSCM.noIntervention S) unit parent) =
        (fun parent _ => reference parent) := by
      funext parent edge
      exact matchesPrefix parent (Nat.lt_trans (S.directed_earlier edge) earlier)
    rw [parents] at row
    exact row.symm.trans (matchesPrefix node earlier)
  · intro rectangle node earlier
    exact districts.evalNode_of_rows laws unit reference length
      (fun root => (districts.districtPrefixEvent_exact reference length root (unit root)).mp (rectangle root)) node earlier

theorem responsePrefix_factorization (laws : districts.ResponseLaws) (reference : S.Assignment) (length : Nat) :
    QProb.Equiv ((districts.responseModel laws).observationalValue (prefixEvent reference length))
      (FiniteProduct.qProduct districts.rootCount (fun root =>
        (laws root).probVal (districts.districtPrefixEvent reference length root))) := by
  let model := districts.responseModel laws
  have lawsAgree := model.prior.probVal_congr _ _ (districts.evalUnder_prefixEvent laws reference length)
  exact QProb.equiv_trans (model.interventionalValue_eq (FiniteLatentSCM.noIntervention S) (prefixEvent reference length))
    (QProb.equiv_trans lawsAgree (model.product_law (districts.districtPrefixEvent reference length)))

end Thesis.Causality.CliqueDistrictPartition
