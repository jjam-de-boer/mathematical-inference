import Thesis.Probability.Distros.MomentCatalogueMixtures

/-!
# Attained finite entropy minima under exact moments

The exact-moment catalogue already represents any feasible rational law
as a finite rational mixture. Entropy concavity supplies a catalogue law
of no larger cost. A finite comparison of exact logarithms therefore
returns a rational minimum without a denominator bound on the inputs.
-/

namespace Thesis.Probability.Distros

open FiniteProbRecord

private theorem top_positive (law : FiniteProbRecord A) : law.EventPositive topEvent := by
  change 0 < eventMass law.atoms topEvent
  rw [eventMass_top,law.total_mass]
  exact law.den_pos

private theorem top_condition_cost [DecidableEq A] (law : FiniteProbRecord A)
    (live : law.EventPositive topEvent) (grid : EntropyGrid A) (complete : ∀ a, a ∈ grid.cells) :
    ExactLog.Equiv (conditionalReadoutEntropy law topEvent live id grid complete)
      ((⟨law⟩ : Distro A).entropy grid (fun atom _ _ => complete atom.1)) := by
  apply Distro.entropy_sameLaw _ grid (fun atom _ _ => complete atom.1) (fun atom _ _ => complete atom.1)
  intro event
  refine QProb.equiv_trans ((law.conditionOn topEvent live).map_probVal id event) ?_
  have normalized := law.conditionOn_probVal topEvent event live
  simp only [topEvent,Bool.true_and] at normalized
  exact QProb.equiv_trans normalized (QProb.div_equiv_of_den_equiv_one _ (law.probVal topEvent) live law.normalization)

private theorem catalogue_entropy_lower [DecidableEq A] (problem : PartialMomentProblem A)
    (exactMoments : problem.HasExactMoments) (grid : EntropyGrid A) (complete : ∀ a, a ∈ grid.cells)
    (input : Distro A) (fit : problem.Admissible input) :
    ∃ entry ∈ problem.supportPoints,
      ExactLog.LE ((problem.lawOfSupportPoint entry).distro.entropy grid (fun atom _ _ => complete atom.1))
        (input.entropy grid (fun atom _ _ => complete atom.1)) := by
  let decomposition := problem.catalogueMixture exactMoments input fit
  let tree := decomposition.val
  obtain ⟨leaf,listed,live,below⟩ := tree.conditional_entropy_lower_leaf topEvent (top_positive tree.law)
    id grid complete
  obtain ⟨entry,inCatalogue,equal⟩ := decomposition.property.2 leaf listed
  refine ⟨entry,inCatalogue,?_⟩
  let output := (problem.lawOfSupportPoint entry).distro
  have lawEq : output = ⟨leaf⟩ := congrArg Distro.mk equal
  change ExactLog.LE (output.entropy grid (fun atom _ _ => complete atom.1)) _
  rw [lawEq]
  exact (ExactLog.le_congr (top_condition_cost leaf live grid complete)
    (ExactLog.equiv_trans (top_condition_cost tree.law (top_positive tree.law) grid complete)
      (Distro.entropy_sameLaw decomposition.property.1 grid _ _))).mp below

private def leastAvailable (score : X → ExactLog) (initial : X) : (entries : List X) →
    {best : X // ∀ candidate ∈ entries, ExactLog.LE (score best) (score candidate)}
  | [] => ⟨initial,fun _ present => False.elim (List.not_mem_nil present)⟩
  | entry::rest =>
    let tail := leastAvailable score initial rest
    if less : ExactLog.LE (score entry) (score tail.val) then
      ⟨entry,fun candidate present => by
        rcases List.mem_cons.mp present with rfl | later
        · exact ExactLog.le_refl _
        · exact ExactLog.le_trans less (tail.property candidate later)⟩
    else
      ⟨tail.val,fun candidate present => by
        rcases List.mem_cons.mp present with here | later
        · rw [here]
          rcases ExactLog.le_total (score entry) (score tail.val) with bad | good
          · exact False.elim (less bad)
          · exact good
        · exact tail.property candidate later⟩

namespace PartialMomentProblem

/-- Minimize exact entropy over all rational laws satisfying exact
moments. The input supplies feasibility. The returned finite law is a
minimum over the full rational feasible set. -/
def minimumEntropy [DecidableEq A] (problem : PartialMomentProblem A)
    (exactMoments : problem.HasExactMoments) (grid : EntropyGrid A) (complete : ∀ a, a ∈ grid.cells)
    (input : Distro A) (fit : problem.Admissible input) :
    {best : problem.CompatibleLaw // ∀ law : Distro A, problem.Admissible law →
      ExactLog.LE (best.distro.entropy grid (fun atom _ _ => complete atom.1))
        (law.entropy grid (fun atom _ _ => complete atom.1))} := by
  let initial := problem.lawOfVector _ (problem.vectorOfLaw input fit.1 fit.2)
  let score := fun law : problem.CompatibleLaw => law.distro.entropy grid (fun atom _ _ => complete atom.1)
  let best := leastAvailable score initial (problem.supportPoints.map problem.lawOfSupportPoint)
  refine ⟨best.val,fun law feasible => ?_⟩
  obtain ⟨entry,listed,smaller⟩ := catalogue_entropy_lower problem exactMoments grid complete law feasible
  exact ExactLog.le_trans (best.property _ (List.mem_map_of_mem listed)) smaller

end PartialMomentProblem
end Thesis.Probability.Distros
