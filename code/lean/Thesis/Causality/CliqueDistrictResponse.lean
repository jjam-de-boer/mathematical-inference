import Thesis.Causality.CliqueDistrictPartition
import Thesis.Causality.SharedResponseTables
import Thesis.Probability.FiniteProductReplacement

namespace Thesis.Causality.CliqueDistrictPartition

open Probability

/-!
# Independent response-table laws for clique districts

A district source holds exactly the local response tables of its nodes.
The tables take the same observed parent inputs as the original
mechanisms, including parents in other districts. A district law is
an ordinary finite rational record on these response tables.

Group the original roots, then tabulate each block separately. The
resulting district laws are independent because they are coordinatewise
pushforwards of an actual product law. Evaluation agrees under the same
hard intervention on every block assignment. Thus no observed support
assumption or hidden-alphabet bound enters this representation.
-/

variable {S : ObservedSignature.{0}} {graph : ObservedGraph S} (districts : CliqueDistrictPartition graph)

def responseLatent : LatentExtension S where
  count := districts.rootCount
  Value := FiniteProductGrouping.Block (SharedResponse.LocalTable S) districts.childRoot
  valueEnumeration := FiniteProductGrouping.blockEnumeration districts.childRoot (SharedResponse.localTables S)
  value_complete := FiniteProductGrouping.blockEnumeration_complete districts.childRoot
    (SharedResponse.localTables S) (SharedResponse.localTables_complete S)
  valueDecidableEq := FiniteProductGrouping.blockDecidableEq districts.childRoot (SharedResponse.localDecidableEq S)
  incident := districts.incident

/-- One source record per district, with a product prior constructed
from the records. The extra empty-incidence slot has no response rows. -/
abbrev ResponseLaws :=
  (root : Fin districts.rootCount) → FiniteProbRecord (districts.responseLatent.Value root)

def responseModel (laws : districts.ResponseLaws) : FiniteLatentSCM S where
  latent := districts.responseLatent
  factor := laws
  prior := FiniteProduct.record districts.rootCount districts.responseLatent.Value laws
  product_law := FiniteProduct.record_rectangular_probVal districts.rootCount districts.responseLatent.Value laws
  mechanism := fun child parents inputs =>
    FiniteFunctionTable.lookup (SharedResponse.parentWitness S child)
      ((inputs (districts.childRoot child) (districts.child_incident child)) child rfl) parents

theorem responseModel_projected (laws : districts.ResponseLaws) (left right : Fin S.count) :
    (districts.responseModel laws).latent.projectedBidirected left right = graph.bidirected left right :=
  districts.skeleton_projectedBidirected left right

section Representation

universe v
variable (original : FiniteLatentSCM.{0, v} S)
variable (projected : ∀ left right, original.latent.projectedBidirected left right = graph.bidirected left right)

private abbrev grouped := original.blockGroupedModel (districts.layout original projected)

private def tableSource (root : Fin districts.rootCount)
    (input : (districts.grouped original projected).latent.Value root) :
    districts.responseLatent.Value root :=
  fun child owned => FiniteFunctionTable.tabulate (SharedResponse.parentWitness S child) (fun parents =>
    (districts.grouped original projected).mechanism child parents fun source present =>
      have atRoot : source = districts.childRoot child := (districts.incident_exact source child).mp present
      have same : root = source := owned.symm.trans atRoot.symm
      same ▸ input)

private def mapTables (unit : (districts.grouped original projected).latent.Assignment) :
    districts.responseLatent.Assignment :=
  fun root => districts.tableSource original projected root (unit root)

/-- Push each grouped factor to its finite district response alphabet. -/
def lawsOf (root : Fin districts.rootCount) : FiniteProbRecord (districts.responseLatent.Value root) :=
  ((districts.grouped original projected).factor root).map (districts.tableSource original projected root)

private def pushedLaw : FiniteProduct.IndependentLaw districts.responseLatent.Value where
  factor := districts.lawsOf original projected
  prior := (districts.grouped original projected).prior.map (districts.mapTables original projected)
  product_law := by
    intro events
    let sourceEvents := fun root input => events root (districts.tableSource original projected root input)
    have pushed := (districts.grouped original projected).prior.map_probVal
      (districts.mapTables original projected) (FiniteProduct.rectangularEvent _ _ events)
    have pullback :
        (fun unit => FiniteProduct.rectangularEvent _ _ events (districts.mapTables original projected unit)) =
          FiniteProduct.rectangularEvent _ _ sourceEvents := by
      funext unit
      apply Bool.eq_iff_iff.mpr
      simp only [FiniteProduct.rectangularEvent_eq_true_iff]
      exact Iff.rfl
    rw [pullback] at pushed
    refine QProb.equiv_trans pushed (QProb.equiv_trans ((districts.grouped original projected).product_law sourceEvents) ?_)
    apply FiniteProduct.qProduct_congr districts.rootCount
    intro root
    exact QProb.equiv_symm (((districts.grouped original projected).factor root).map_probVal
      (districts.tableSource original projected root) (events root))

/-- The stored table at a node reads only the block of that node's
district. Its parents may use any earlier observed nodes. -/
private theorem evalNode_mapTables (target : (child : Fin S.count) → Option (S.Value child))
    (unit : (districts.grouped original projected).latent.Assignment) (child : Fin S.count) :
    (districts.responseModel (districts.lawsOf original projected)).evalNodeUnder
      target (districts.mapTables original projected unit) child =
      (districts.grouped original projected).evalNodeUnder target unit child := by
  rw [FiniteLatentSCM.evalNodeUnder, FiniteLatentSCM.evalNodeUnder]
  unfold FiniteLatentSCM.equationUnder
  cases chosen : target child with
  | some value => rfl
  | none =>
    let response := districts.responseModel (districts.lawsOf original projected)
    let groupedModel := districts.grouped original projected
    let mapped := districts.mapTables original projected unit
    let left : S.ParentValues child := fun parent _ => response.evalNodeUnder target mapped parent
    let right : S.ParentValues child := fun parent _ => groupedModel.evalNodeUnder target unit parent
    change FiniteFunctionTable.lookup (SharedResponse.parentWitness S child)
      (districts.tableSource original projected (districts.childRoot child)
        (unit (districts.childRoot child)) child rfl) left = groupedModel.mechanism child right (fun root _ => unit root)
    have parents : left = right := by
      funext parent edge
      exact evalNode_mapTables target unit parent
    rw [parents]
    unfold tableSource
    rw [FiniteFunctionTable.lookup_tabulate]
    congr 1
    funext root present
    have same : root = districts.childRoot child := (districts.incident_exact root child).mp present
    subst root
    rfl
termination_by child.val
decreasing_by exact S.directed_earlier edge

theorem lawsOf_interventionalValue (target : (child : Fin S.count) → Option (S.Value child))
    (event : Event S.Assignment) :
    QProb.Equiv ((districts.responseModel (districts.lawsOf original projected)).interventionalValue target event)
      (original.interventionalValue target event) := by
  let response := districts.responseModel (districts.lawsOf original projected)
  let groupedModel := districts.grouped original projected
  let evalEvent := fun unit => event (response.evalUnder target unit)
  have canonical := FiniteProduct.canonical_probVal (districts.pushedLaw original projected)
    districts.responseLatent.valueEnumeration districts.responseLatent.value_complete districts.responseLatent.valueDecidableEq evalEvent
  have pushed := groupedModel.prior.map_probVal (districts.mapTables original projected) evalEvent
  have execution := groupedModel.prior.probVal_congr _ _ (fun unit => by
    apply congrArg event
    funext child
    exact districts.evalNode_mapTables original projected target unit child)
  exact QProb.equiv_trans (response.interventionalValue_eq target event)
    (QProb.equiv_trans canonical (QProb.equiv_trans pushed (QProb.equiv_trans execution
      (QProb.equiv_trans (QProb.equiv_symm (groupedModel.interventionalValue_eq target event))
        (original.blockGroupedModel_interventionalValue (districts.layout original projected) target event)))))

end Representation
end Thesis.Causality.CliqueDistrictPartition
