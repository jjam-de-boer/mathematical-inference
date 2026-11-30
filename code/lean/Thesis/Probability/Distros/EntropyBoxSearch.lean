import Thesis.Probability.Distros.EntropyBoxes

/-!
A total finite-box reference algorithm for entropy approximation.

The complete rational feasibility solver supplies one exactly feasible law
from each nonempty coordinate box; infeasible boxes contribute none. Coverage
and the entropy continuity modulus guarantee a nearby feasible candidate for
every feasible law, without searching over probability denominators. Exact
log comparisons select the best candidate and certify a global symbolic
entropy gap. A universal log-cardinality bound can skip enumeration when
already sufficient. The exhaustive fallback is finite but may be expensive.
-/

namespace Thesis.Probability.Distros.PartialMomentProblem

/-- Solve every finite box with the existing complete rational feasibility
solver. Witnesses satisfy all moment constraints exactly; infeasible boxes
produce no candidate. -/
def boxCandidates [DecidableEq A] (problem : PartialMomentProblem A) (size : Nat) (positive : 0 < size) :
    List problem.CompatibleLaw :=
  (ProbabilityBoxes.enumerate problem.cells.length size).filterMap (fun indices =>
    match (problem.withBox size positive indices).solve with
    | .feasible law => some (problem.forgetBox size positive indices law)
    | .infeasible _ => none)

/-- A feasible law always has a nearby exactly feasible candidate. This
uses box coverage and certified infeasibility, not a denominator search. -/
theorem boxCandidates_cover [DecidableEq A] (problem : PartialMomentProblem A) (size : Nat) (positive : 0 < size)
    (μ : Distro A) (valid : problem.Admissible μ) :
    ∃ law ∈ problem.boxCandidates size positive, ∀ value ∈ problem.cells,
      QProb.LE (μ.pmf value) (QProb.add (law.distro.pmf value) (ProbabilityBoxes.width size positive)) ∧
      QProb.LE (law.distro.pmf value) (QProb.add (μ.pmf value) (ProbabilityBoxes.width size positive)) := by
  obtain ⟨indices, listed, inside⟩ := problem.boxes_cover size positive μ valid
  cases result : (problem.withBox size positive indices).solve with
  | feasible law =>
      refine ⟨problem.forgetBox size positive indices law, ?_, ?_⟩
      · apply List.mem_filterMap.mpr
        refine ⟨indices, listed, ?_⟩
        rw [result]
      · exact problem.same_box_close size positive indices μ law.distro inside ⟨law.support, law.moments⟩
  | infeasible certificate =>
      exact False.elim ((problem.withBox size positive indices).refutation_not_realizable certificate
        ⟨μ, inside.1, inside.2⟩)

/-- Evaluate a candidate on the problem's unchanged entropy grid.
Its compatible-law support proof permits forced-zero cells and null outliers. -/
private def lawEntropy [DecidableEq A] (problem : PartialMomentProblem A) (law : problem.CompatibleLaw) : ExactLog :=
  law.distro.entropy problem.entropyGrid law.support

/-- A generic exact finite maximizer. It scans only the supplied
candidates and uses the initial candidate when the list is empty.
Negating the score selects a minimum using the same scan. -/
def selectScoreMaximum (score : C → ExactLog) (initial : C) : List C → C
  | [] => initial
  | candidate :: rest => selectScoreMaximum score
      (if ExactLog.LE (score initial) (score candidate) then candidate else initial) rest

theorem selectScoreMaximum_bounds (score : C → ExactLog) (initial : C) (candidates : List C) :
    ExactLog.LE (score initial) (score (selectScoreMaximum score initial candidates)) ∧
      ∀ candidate ∈ candidates, ExactLog.LE (score candidate) (score (selectScoreMaximum score initial candidates)) := by
  induction candidates generalizing initial with
  | nil => exact ⟨ExactLog.le_refl _, fun _ member => False.elim (List.not_mem_nil member)⟩
  | cons candidate rest ih =>
      by_cases better : ExactLog.LE (score initial) (score candidate)
      · simp only [selectScoreMaximum, if_pos better]
        have tail := ih candidate
        refine ⟨ExactLog.le_trans better tail.1, ?_⟩
        intro other member
        rcases List.mem_cons.mp member with rfl | later
        · exact tail.1
        · exact tail.2 other later
      · simp only [selectScoreMaximum, if_neg better]
        have tail := ih initial
        have reverse := (ExactLog.le_total (score initial) (score candidate)).resolve_left better
        refine ⟨tail.1, ?_⟩
        intro other member
        rcases List.mem_cons.mp member with rfl | later
        · exact ExactLog.le_trans reverse tail.1
        · exact tail.2 other later

/-- A finite exact comparison selects an entropy maximum among the supplied
feasible candidates. The initial law makes the procedure total on empty lists. -/
def selectEntropyMaximum [DecidableEq A] (problem : PartialMomentProblem A) (initial : problem.CompatibleLaw) :
    List problem.CompatibleLaw → problem.CompatibleLaw :=
  selectScoreMaximum (lawEntropy problem) initial

theorem selectEntropyMaximum_bounds [DecidableEq A] (problem : PartialMomentProblem A)
    (initial : problem.CompatibleLaw) (laws : List problem.CompatibleLaw) :
    ExactLog.LE (lawEntropy problem initial) (lawEntropy problem (problem.selectEntropyMaximum initial laws)) ∧
    ∀ law ∈ laws, ExactLog.LE (lawEntropy problem law) (lawEntropy problem (problem.selectEntropyMaximum initial laws)) :=
  selectScoreMaximum_bounds (lawEntropy problem) initial laws

/-- Exactly feasible rational output with a global symbolic entropy gap.
Rational enclosures of this gap are a separate final certificate layer. -/
structure EntropyApproximation [DecidableEq A] (problem : PartialMomentProblem A) (tolerance : QProb) where
  law : problem.CompatibleLaw
  upper : ∀ μ (valid : problem.Admissible μ), ExactLog.LE (μ.entropy problem.entropyGrid valid.1)
    (ExactLog.add (law.distro.entropy problem.entropyGrid law.support) (ExactLog.ofSignedRatio tolerance.toSignedRatio))

/-- A total reference algorithm for symbolic epsilon optimality over every
rational feasible law. The finite box cover is independent of input or witness
denominators; no claim of efficient exhaustive enumeration is made. -/
def approximateEntropyByBoxes [DecidableEq A] (problem : PartialMomentProblem A) (initial : problem.CompatibleLaw)
    (tolerance : QProb) (positive : 0 < tolerance.num) : problem.EntropyApproximation tolerance := by
  let threshold := problem.entropyGrid.continuityThreshold tolerance
  let size := threshold.den
  have sizePositive : 0 < size := threshold.den_pos
  let candidates := problem.boxCandidates size sizePositive
  let best := problem.selectEntropyMaximum initial candidates
  refine ⟨best, ?_⟩
  intro μ valid
  obtain ⟨law, listed, close⟩ := problem.boxCandidates_cover size sizePositive μ valid
  have comparison := μ.entropy_uniform_continuity law.distro problem.entropyGrid valid.1 law.support tolerance positive
    (fun value member => (close value member).1)
    (fun value member => (close value member).2)
  have maximal := (problem.selectEntropyMaximum_bounds initial candidates).2 law listed
  exact ExactLog.le_trans comparison.1 ((ExactLog.add_le_add_right_iff _ _ _).mpr maximal)

/-- Skip exhaustive boxes whenever the existing universal entropy bound
already certifies the supplied feasible law to the requested error. -/
def approximateEntropy [DecidableEq A] (problem : PartialMomentProblem A) (initial : problem.CompatibleLaw)
    (tolerance : QProb) (positive : 0 < tolerance.num) : problem.EntropyApproximation tolerance :=
  if sufficient : ExactLog.LE (ExactLog.log (PositiveRatio.ofNat problem.cells.length problem.nonempty))
      (ExactLog.add (initial.distro.entropy problem.entropyGrid initial.support) (ExactLog.ofSignedRatio tolerance.toSignedRatio)) then
    ⟨initial, fun μ valid => ExactLog.le_trans
      (μ.entropy_le_log_card problem.entropyGrid valid.1 problem.nonempty) sufficient⟩
  else problem.approximateEntropyByBoxes initial tolerance positive

end Thesis.Probability.Distros.PartialMomentProblem
