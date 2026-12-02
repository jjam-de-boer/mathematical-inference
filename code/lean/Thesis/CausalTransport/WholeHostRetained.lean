import Thesis.CausalTransport.WholeHostCoverage
import Thesis.Causality.CausalAbstractionProtocol

/-!
# Exact laws entailed by the whole original evidence

A reference population proposes the retained readouts. Containment
decides whether they are shared by every compatible original law. With
interval evidence the law of a requested setting can remain
underdetermined; the failed implication supplies an actual second law.
-/

namespace Thesis.Causality.WholeHost

open Probability Probability.Distros RationalLinear SignedRatio SharedResponse CausalAbstractionSynthesis

variable {I O V J U W E : Type} {firstWorlds nextWorlds : Nat}
variable {fine coarse : ObservedSignature.{0}}
variable (base : Base fine I O V J U W E firstWorlds nextWorlds)

def Base.coarseRead (protocol : Protocol fine coarse) (action : HardIntervention fine) :
    base.Cell → coarse.Assignment :=
  protocol.aggregation.assignmentMap ∘ base.readFine action

def Base.retainedLaw (protocol : Protocol fine coarse) (reference : Distro base.Cell)
    (action : HardIntervention fine) : FiniteProbRecord coarse.Assignment :=
  (reference.map (base.coarseRead protocol action)).record

def Base.Agrees (protocol : Protocol fine coarse) (reference law : Distro base.Cell) : Prop :=
  ∀ comparison ∈ protocol.comparisons,
    (law.map (base.coarseRead protocol comparison.1)).SameLaw ⟨base.retainedLaw protocol reference comparison.1⟩

private def constraint (protocol : Protocol fine coarse) (reference : Distro base.Cell)
    (comparison : HardIntervention fine × HardIntervention coarse) : List (MomentInterval base.Cell) :=
  ProbabilityBand.moments (assignmentLabels coarse) (base.coarseRead protocol comparison.1)
    (ProbabilityBand.exactBands (assignmentLabels coarse) (base.retainedLaw protocol reference comparison.1))

private def compareProblem (protocol : Protocol fine coarse) (reference : Distro base.Cell) :
    PartialMomentProblem base.Cell :=
  { base.problem with intervals := protocol.comparisons.flatMap (constraint base protocol reference) }

private theorem compareMoments_iff (protocol : Protocol fine coarse) (reference law : Distro base.Cell) :
    (∀ row ∈ (compareProblem base protocol reference).intervals, row.LawHolds law) ↔
      base.Agrees protocol reference law := by
  have item (comparison : HardIntervention fine × HardIntervention coarse) :=
    (ProbabilityBand.moments_iff (assignmentLabels coarse) (base.coarseRead protocol comparison.1)
      (ProbabilityBand.exactBands (assignmentLabels coarse) (base.retainedLaw protocol reference comparison.1)) law).trans
      (ProbabilityBand.exactBands_iff _ _ _ _)
  constructor
  · intro rows comparison listed
    exact (item comparison).mp (fun row generated => rows row (List.mem_flatMap.mpr ⟨comparison, listed, generated⟩))
  · intro agree row listed
    obtain ⟨comparison, member, generated⟩ := List.mem_flatMap.mp listed
    exact (item comparison).mpr (agree comparison member) row generated

private theorem agrees_encoded (protocol : Protocol fine coarse) (reference law : Distro base.Cell)
    (satisfies : Satisfies (compareProblem base protocol reference).rows (base.masses law)) :
    base.Agrees protocol reference law := by
  letI := base.cells.labels.decidableEq
  apply (compareMoments_iff base protocol reference law).mp
  intro row listed
  have bounds := (((compareProblem base protocol reference).rows_iff _).mp satisfies).2 row listed
  have observed := gridMasses_integer_expectation law base.problem.cells base.problem.default base.problem.distinct
    (grid_support base.cells base.moments law) row.response
  exact ⟨(le_congr (equiv_refl _) observed).mpr bounds.1, (le_congr observed (equiv_refl _)).mpr bounds.2⟩

private theorem agrees_decoded (protocol : Protocol fine coarse) (reference : Distro base.Cell)
    (point : Fin base.problem.cells.length → SignedRatio) (fits : Satisfies base.problem.rows point)
    (agrees : base.Agrees protocol reference (base.problem.decode point fits).distro) :
    Satisfies (compareProblem base protocol reference).rows point := by
  let simplex := ((base.problem.rows_iff point).mp fits).1
  apply ((compareProblem base protocol reference).rows_iff point).mpr
  refine ⟨simplex, ?_⟩
  intro row listed
  have bounds := (compareMoments_iff base protocol reference _).mpr agrees row listed
  have unscaled := simplexGrid_integer_expectation base.problem.cells base.problem.default point
    simplex base.problem.nonempty row.response
  exact ⟨(le_congr (equiv_refl _) unscaled).mp bounds.1, (le_congr unscaled (equiv_refl _)).mp bounds.2⟩

structure Retained (base : Base fine I O V J U W E firstWorlds nextWorlds) (protocol : Protocol fine coarse) where
  reference : Distro base.Cell
  compatible : base.Fits reference
  entailed : ∀ old : Distro base.Cell, base.Fits old → base.Agrees protocol reference old

inductive RetainedCheck (base : Base fine I O V J U W E firstWorlds nextWorlds) (protocol : Protocol fine coarse) where
  | inconsistent (proof : ¬ ∃ old : Distro base.Cell, base.Fits old)
  | undetermined (left right : Distro base.Cell) (leftFits : base.Fits left) (rightFits : base.Fits right)
      (different : ¬ base.Agrees protocol left right)
  | entailed (reference : Retained base protocol)

def Base.checkRetained (protocol : Protocol fine coarse) : RetainedCheck base protocol :=
  match solvePruned _ base.problem.rows with
  | .infeasible proof => .inconsistent (fun ⟨law, fits⟩ => proof.not_exists ⟨_, base.masses_fit law fits⟩)
  | .feasible point fits =>
    let reference := (base.problem.decode point fits).distro
    match checkContainment base.problem.rows (compareProblem base protocol reference).rows with
    | .included uniform => .entailed ⟨reference, base.decoded_fits point fits, fun law fit =>
        agrees_encoded base protocol reference law (uniform _ (base.masses_fit law fit))⟩
    | .excluded bad compatible row listed violates =>
      .undetermined reference (base.problem.decode bad compatible).distro (base.decoded_fits point fits)
        (base.decoded_fits bad compatible) (fun agrees =>
          violates (agrees_decoded base protocol reference bad compatible agrees row listed))

variable {base}

def Retained.macroProblem {protocol : Protocol fine coarse} (reference : Retained base protocol)
    (port : Port coarse I O V) : PartialMomentProblem (TaggedUnit coarse V) :=
  grid port.alphabet (protocol.comparisons.flatMap fun comparison =>
    ProbabilityBand.moments (assignmentLabels coarse)
      (fun unit => eval coarse comparison.2.value unit.1)
      (ProbabilityBand.exactBands (assignmentLabels coarse) (base.retainedLaw protocol reference.reference comparison.1)))

/-- The actual macro must generate every law fixed by the retained
comparison, including when several fine actions map to the same setting. -/
def Retained.MacroFits {protocol : Protocol fine coarse} (reference : Retained base protocol)
    (target : ExactModel coarse) : Prop :=
  ∀ comparison ∈ protocol.comparisons, ∀ event,
    QProb.Equiv (target.interventionalValue comparison.2.value event)
      ((base.retainedLaw protocol reference.reference comparison.1).probVal event)

theorem Retained.macroMoments_iff {protocol : Protocol fine coarse} (reference : Retained base protocol)
    (port : Port coarse I O V) (law : Distro (TaggedUnit coarse V)) :
    (∀ row ∈ (reference.macroProblem port).intervals, row.LawHolds law) ↔
      reference.MacroFits (taggedModel coarse port.tags.labels law.record) := by
  have item (comparison : HardIntervention fine × HardIntervention coarse) :
      (∀ row ∈ ProbabilityBand.moments (assignmentLabels coarse)
          (fun unit : TaggedUnit coarse V => eval coarse comparison.2.value unit.1)
          (ProbabilityBand.exactBands (assignmentLabels coarse)
            (base.retainedLaw protocol reference.reference comparison.1)), row.LawHolds law) ↔
      ∀ event, QProb.Equiv ((taggedModel coarse port.tags.labels law.record).interventionalValue comparison.2.value event)
        ((base.retainedLaw protocol reference.reference comparison.1).probVal event) := by
    refine ((ProbabilityBand.moments_iff _ _ _ _).trans (ProbabilityBand.exactBands_iff _ _ _ _)).trans ?_
    apply forall_congr'
    intro event
    have same := QProb.equiv_trans (taggedModel_interventionalValue coarse port.tags.labels law.record comparison.2.value event)
      (QProb.equiv_symm (law.map_probVal (fun unit => eval coarse comparison.2.value unit.1) event))
    exact ⟨QProb.equiv_trans same, QProb.equiv_trans (QProb.equiv_symm same)⟩
  constructor
  · intro holds comparison member
    exact (item comparison).mp (fun row listed => holds row (List.mem_flatMap.mpr ⟨comparison, member, listed⟩))
  · intro fits row member
    obtain ⟨comparison, listed, generated⟩ := List.mem_flatMap.mp member
    exact (item comparison).mpr (fits comparison listed) row generated

end Thesis.Causality.WholeHost
