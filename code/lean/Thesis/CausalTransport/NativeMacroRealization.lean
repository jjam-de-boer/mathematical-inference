import Thesis.CausalTransport.NativeProtocols
import Thesis.Causality.SharedResponseModel
import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Realize retained same-unit laws on a requested directed signature

A declared joint view reports a law on the readouts of one unit under
its listed surgeries. Use a one-action view for a lone marginal.
Several views impose several constraints on one and the same model.
The positive result constructs a native macro SCM with unrestricted
finite shared noise. The negative result excludes every finite SCM on
the directed signature, independent of latent cardinality. A fitted
view preserves every policy that uses that view and its reuse mask.
No unreported joint law is inferred from separate marginals.
-/

namespace Thesis.Causality.NativeProtocols
open Probability Probability.Distros
variable {S : ObservedSignature.{0}}

/-- A retained law and the native macro measurements which must realize it. -/
structure JointView (S : ObservedSignature.{0}) where
  actions : Nat
  outcomes : Nat
  menu : Menu S actions outcomes
  retained : Distro (Responses actions outcomes)

namespace JointView

def tableReadout (view : JointView S) (table : SharedResponse.Table S) :
    Responses view.actions view.outcomes :=
  fun i => view.menu.readout i (SharedResponse.eval S (view.menu.setting i).value table)

private instance (view : JointView S) : DecidableEq (Responses view.actions view.outcomes) :=
  FiniteProduct.assignmentDecidableEq view.actions (fun _ => Fin view.outcomes) (fun _ => inferInstance)

def cells (view : JointView S) : List (Responses view.actions view.outcomes) :=
  deduplicate (FiniteProduct.enumeration view.actions (fun _ => Fin view.outcomes)
    (fun _ => List.finRange view.outcomes))

theorem cells_complete (view : JointView S) (value : Responses view.actions view.outcomes) :
    value ∈ view.cells :=
  (mem_deduplicate _ _).mpr (FiniteProduct.enumeration_complete _ _ _
    (fun _ => List.mem_finRange) value)

def intervals (view : JointView S) : List (MomentInterval (SharedResponse.Table S)) :=
  view.cells.map (MomentInterval.exactPushforward view.tableReadout view.retained.record)

theorem fits_iff (view : JointView S) (law : Distro (SharedResponse.Table S)) :
    (∀ row ∈ view.intervals, row.LawHolds law) ↔
      (law.map view.tableReadout).SameLaw view.retained := by
  have byCells := MomentInterval.exactPushforward_iff law view.tableReadout view.retained.record view.cells
    (deduplicate_nodup _) view.cells_complete
  exact byCells.trans
    ⟨fun fits event => QProb.equiv_trans (law.record.map_probVal _ _) (fits event),
      fun fits event => QProb.equiv_trans (QProb.equiv_symm (law.record.map_probVal _ _)) (fits event)⟩

theorem lawOf_reads (view : JointView S) (model : ExactModel S) :
    ((⟨SharedResponse.lawOf S model⟩ : Distro (SharedResponse.Table S)).map view.tableReadout).SameLaw
      (view.menu.responseLaw model) := by
  intro event
  refine QProb.equiv_trans (FiniteProbRecord.map_probVal _ _ _) ?_
  refine QProb.equiv_trans (model.prior.map_probVal _ _) ?_
  refine QProb.equiv_trans (model.prior.probVal_congr _ _ (fun unit => congrArg event ?_))
    (QProb.equiv_symm (model.prior.map_probVal _ _))
  funext i
  exact congrArg (view.menu.readout i) (SharedResponse.eval_responseOf S model unit _)

theorem model_reads (view : JointView S) (law : FiniteProbRecord (SharedResponse.Table S)) :
    (view.menu.responseLaw (SharedResponse.model S law)).SameLaw
      ((⟨law⟩ : Distro (SharedResponse.Table S)).map view.tableReadout) := by
  intro event
  refine QProb.equiv_trans (FiniteProbRecord.map_probVal _ _ _) ?_
  let reads := fun unit : (SharedResponse.latent S).Assignment =>
    event (view.tableReadout (unit (SharedResponse.root S)))
  refine QProb.equiv_trans ((SharedResponse.prior S law).probVal_congr _ reads (fun unit => congrArg event ?_)) ?_
  · funext i
    exact congrArg (view.menu.readout i) (SharedResponse.model_eval S law _ unit)
  · exact QProb.equiv_trans (law.map_probVal _ _) (QProb.equiv_symm (law.map_probVal _ _))

end JointView

/-- All views use one shared response-table law. Each contributes linear
singleton constraints on its own complete readout alphabet. -/
def jointMacroProblem (views : List (JointView S)) : PartialMomentProblem (SharedResponse.Table S) where
  cells := SharedResponse.enumeration S
  default := SharedResponse.defaultTable S
  nonempty := SharedResponse.enumeration_nonempty S
  distinct := SharedResponse.enumeration_nodup S
  intervals := views.flatMap JointView.intervals

def JointlyRealizes (views : List (JointView S)) (model : ExactModel S) : Prop :=
  ∀ view ∈ views, (view.menu.responseLaw model).SameLaw view.retained

inductive JointMacroResult (views : List (JointView S)) where
  | realized (model : ExactModel S) (fits : JointlyRealizes views model)
  | infeasible (refutes : ∀ model : ExactModel S, ¬ JointlyRealizes views model)

/-- The separate executable macro realization check. A compatible source
law supplies native mechanisms. Infeasibility is complete by pushing any
claimed native macro solution back to the same response-table carrier. -/
def realizeJointViews (views : List (JointView S)) : JointMacroResult views :=
  match (jointMacroProblem views).solve with
  | .feasible solution =>
      .realized (SharedResponse.model S solution.distro.record) (fun view listed =>
        (view.model_reads solution.distro.record).trans
          ((view.fits_iff solution.distro).mp (fun row member =>
            solution.moments row (List.mem_flatMap.mpr ⟨view, listed, member⟩))))
  | .infeasible certificate =>
      .infeasible (fun model fits => by
        let law : Distro (SharedResponse.Table S) := ⟨SharedResponse.lawOf S model⟩
        apply (jointMacroProblem views).refutation_not_realizable certificate
        refine ⟨law, fun atom _ _ => SharedResponse.enumeration_complete S atom.1, ?_⟩
        intro row listed
        obtain ⟨view, member, admits⟩ := List.mem_flatMap.mp listed
        exact ((view.fits_iff law).mpr ((view.lawOf_reads model).trans (fits view member))) row admits)

/-- Matching the supplied joint law is sufficient for all bounded
adaptive transcript laws using that view, including same-unit readouts. -/
theorem JointlyRealizes.preserves_policy {views : List (JointView S)} {model : ExactModel S}
    (fits : JointlyRealizes views model) (view : JointView S) (listed : view ∈ views)
    {depth : Nat} (policy : Policy view.menu.reuse view.outcomes depth) :
    (policy.transcriptLaw (view.menu.responseLaw model)).SameLaw (policy.transcriptLaw view.retained) :=
  policy.transcriptLaw_congr (fits view listed)

end Thesis.Causality.NativeProtocols
