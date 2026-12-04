import Thesis.Probability.Distros.CatalogueLogCoordinates
import Init.Data.Nat.Lcm

/-!
# Enumerate positive masks, pivots, and feasible charts

Each active tuple has positive evidence and positive product weight.
A chart chooses any active pivot, then bins the relative products of
the other active tuples. The top boundary of every bin is at most
zero, so retained charts certify that the pivot is maximal. The pivot
itself has relative weight one and needs no bin. In particular a
single active tuple never incurs a search through the grid.

The least common multiple is taken over the rational scores returned
by the search. Rational feasibility, including rejection, is
independent of this later denominator choice.
-/

namespace Thesis.Probability.Distros.IndependentMomentProblem

open FiniteProduct RelativeLogBins

variable {Value : Fin n → Type u} (problem : IndependentMomentProblem Value)

private def localMasks (size : Nat) : List (Fin size → Bool) :=
  enumeration size (fun _ => Bool) (fun _ => [false, true])

private theorem mem_localMasks (size : Nat) (mask : Fin size → Bool) : mask ∈ localMasks size :=
  enumeration_complete size (fun _ => Bool) _ (fun _ b => by cases b <;> simp) mask

def masks : List problem.PositiveMask :=
  enumeration n (fun i => problem.CatalogueIndex i → Bool) (fun i => localMasks (problem.localProblem i).supportPoints.length)

theorem mem_masks (mask : problem.PositiveMask) : mask ∈ problem.masks :=
  enumeration_complete n (fun i => problem.CatalogueIndex i → Bool) _ (fun _ => mem_localMasks _) mask

structure PivotChart (evidence : Event (Assignment n Value)) where
  mask : problem.PositiveMask
  pivot : problem.CatalogueTuple
  active : pivot ∈ problem.activeTuples evidence mask

variable {problem} {evidence : Event (Assignment n Value)}

def PivotChart.others (chart : problem.PivotChart evidence) : List problem.CatalogueTuple :=
  letI : DecidableEq problem.CatalogueTuple := assignmentDecidableEq n problem.CatalogueIndex (fun _ => inferInstance)
  (problem.activeTuples evidence chart.mask).filter (fun s => decide (s ≠ chart.pivot))

theorem PivotChart.mem_others (chart : problem.PivotChart evidence) (s : problem.CatalogueTuple) :
    s ∈ chart.others ↔ s ∈ problem.activeTuples evidence chart.mask ∧ s ≠ chart.pivot := by
  simp only [PivotChart.others, List.mem_filter, decide_eq_true_eq]

def PivotChart.terms (chart : problem.PivotChart evidence) (i : Fin chart.others.length) :
    PositiveMonomial problem.weightCoordinates.length :=
  problem.relativeTerm chart.pivot (chart.others.get i)

variable (problem) (evidence)

def pivotCharts : List (problem.PivotChart evidence) :=
  problem.masks.flatMap (fun mask => (problem.activeTuples evidence mask).attach.map
    (fun s => ⟨mask, s.val, s.property⟩))

theorem mem_pivotCharts (chart : problem.PivotChart evidence) : chart ∈ problem.pivotCharts evidence := by
  cases chart with
  | mk mask pivot active =>
    exact List.mem_flatMap.mpr ⟨mask, problem.mem_masks mask, List.mem_map.mpr
      ⟨⟨pivot, active⟩, List.mem_attach _ _, rfl⟩⟩

structure LogCandidate (grid : Grid) where
  chart : problem.PivotChart evidence
  representative : grid.Representative chart.terms

def logCandidates (grid : Grid) : List (problem.LogCandidate evidence grid) :=
  (problem.pivotCharts evidence).flatMap (fun chart =>
    (grid.search chart.terms).map (fun representative => ⟨chart, representative⟩))

theorem mem_logCandidates (grid : Grid) (chart : problem.PivotChart evidence)
    (rep : grid.Representative chart.terms) (listed : rep ∈ grid.search chart.terms) :
    (⟨chart, rep⟩ : problem.LogCandidate evidence grid) ∈ problem.logCandidates evidence grid :=
  List.mem_flatMap.mpr ⟨chart, problem.mem_pivotCharts evidence chart, List.mem_map.mpr ⟨rep, listed, rfl⟩⟩

private def commonMultiple : List Nat → Nat
  | [] => 1
  | first :: rest => Nat.lcm first (commonMultiple rest)

private theorem commonMultiple_positive (values : List Nat) (positive : ∀ d ∈ values, 0 < d) :
    0 < commonMultiple values := by
  induction values with
  | nil => exact Nat.zero_lt_one
  | cons first rest ih =>
    exact Nat.lcm_pos (positive first List.mem_cons_self)
      (ih fun d listed => positive d (List.mem_cons_of_mem _ listed))

private theorem dvd_commonMultiple (values : List Nat) (d : Nat) (listed : d ∈ values) : d ∣ commonMultiple values := by
  induction values with
  | nil => exact (List.not_mem_nil listed).elim
  | cons first rest ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih later) (Nat.dvd_lcm_right _ _)

private def logDenominators (grid : Grid) : List Nat :=
  (problem.logCandidates evidence grid).flatMap (fun candidate =>
    (List.finRange problem.weightCoordinates.length).map (fun i => (candidate.representative.scores i).den))

/-- The factor left after dividing the common power unit by the grid
resolution. Each retained denominator divides this factor itself. -/
def logMultiple (grid : Grid) : Nat := commonMultiple (problem.logDenominators evidence grid)

theorem logMultiple_positive (grid : Grid) : 0 < problem.logMultiple evidence grid := by
  apply commonMultiple_positive
  intro d present
  obtain ⟨candidate, _, denominator⟩ := List.mem_flatMap.mp present
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp denominator
  exact (candidate.representative.scores i).den_pos

theorem logMultiple_clears (grid : Grid) (candidate : problem.LogCandidate evidence grid)
    (listed : candidate ∈ problem.logCandidates evidence grid) (i : problem.CoordinateIndex) :
    (candidate.representative.scores i).den ∣ grid.resolution * problem.logMultiple evidence grid := by
  apply Nat.dvd_trans (dvd_commonMultiple (problem.logDenominators evidence grid) _ ?_) (Nat.dvd_mul_left _ _)
  exact List.mem_flatMap.mpr ⟨candidate, listed, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩⟩

variable {problem evidence}

def LogCandidate.realizedCoordinates {grid : Grid} (candidate : problem.LogCandidate evidence grid) :
    problem.CoordinateIndex → PositiveRatio :=
  candidate.representative.weights grid (problem.logMultiple evidence grid) (problem.logMultiple_positive evidence grid)

def LogCandidate.realizedWeights {grid : Grid} (candidate : problem.LogCandidate evidence grid) :
    problem.RawCatalogueWeights :=
  problem.maskedWeights candidate.chart.mask candidate.realizedCoordinates

theorem LogCandidate.realized_mask {grid : Grid} (candidate : problem.LogCandidate evidence grid) :
    problem.maskOf candidate.realizedWeights = candidate.chart.mask :=
  problem.maskedWeights_mask _ _

theorem LogCandidate.active_pivot {grid : Grid} (candidate : problem.LogCandidate evidence grid) :
    0 < (problem.catalogueEventMass evidence candidate.chart.pivot).num ∧
      0 < (problem.rawProduct candidate.realizedWeights candidate.chart.pivot).num := by
  apply (problem.mem_activeTuples_weights evidence _ _).mp
  rw [candidate.realized_mask]
  exact candidate.chart.active

/-- Only the proof needs the input log weights. The retained rational
representative is computed without logarithms, and both profiles are
checked against exactly the same edges at the chosen scale. -/
theorem chart_cover {grid : Grid} (chart : problem.PivotChart evidence)
    (coordinates : problem.CoordinateIndex → PositiveRatio)
    (bounded : ∀ i, PositiveRatio.LE ((chart.terms i).evaluate coordinates) PositiveRatio.one) :
    ∃ rep : grid.Representative chart.terms,
      (⟨chart, rep⟩ : problem.LogCandidate evidence grid) ∈ problem.logCandidates evidence grid ∧
      ∀ i,
        grid.Contains (problem.logMultiple evidence grid) (problem.logMultiple_positive evidence grid)
          (rep.bins i) ((chart.terms i).evaluate coordinates) ∧
        grid.Contains (problem.logMultiple evidence grid) (problem.logMultiple_positive evidence grid)
          (rep.bins i) ((chart.terms i).evaluate (LogCandidate.realizedCoordinates ⟨chart, rep⟩)) := by
  obtain ⟨rep, retained, covers⟩ := grid.search_covers (problem.logMultiple evidence grid)
    (problem.logMultiple_positive evidence grid) chart.terms coordinates bounded
  have listed := problem.mem_logCandidates evidence grid chart rep retained
  refine ⟨rep, listed, fun i => ⟨covers i, ?_⟩⟩
  exact rep.contains grid (problem.logMultiple evidence grid) (problem.logMultiple_positive evidence grid)
    (problem.logMultiple_clears evidence grid ⟨chart, rep⟩ listed) i

end Thesis.Probability.Distros.IndependentMomentProblem
