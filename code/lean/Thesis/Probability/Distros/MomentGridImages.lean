import Thesis.Probability.Distros.PartialMomentBounds

/-!
# Finite probability grids and linear mass maps

Every coordinate is a singleton probability, including declared zeros.
For a deterministic map of cell alphabets, its linear coefficients are
the indicators of the target singleton preimages. The lemmas apply to
both an original law and a law reconstructed from a solver vector.
-/

namespace Thesis.Probability.Distros.PartialMomentProblem

open RationalLinear SignedRatio

def decode (problem : PartialMomentProblem A) (point : Fin problem.cells.length → SignedRatio)
    (fits : Satisfies problem.rows point) : problem.CompatibleLaw :=
  problem.lawOfVector point ((problem.rows_iff point).mp fits)

theorem decodedEvent (problem : PartialMomentProblem A) (point : Fin problem.cells.length → SignedRatio)
    (fits : Satisfies problem.rows point) (event : Event A) :
    Equiv ((problem.decode point fits).distro.record.probVal event).toSignedRatio
      (dot _ (problem.objectiveCoefficients (eventResponse event)) point) :=
  equiv_trans (equiv_symm (eventResponse_expectation _ event))
    (simplexGrid_integer_expectation _ _ _ ((problem.rows_iff point).mp fits).1 problem.nonempty _)

/-- The entire grid vector survives reconstruction extensionally, even
with repeated denominators and zero-weight cells. -/
theorem decodedMasses [DecidableEq A] (problem : PartialMomentProblem A)
    (point : Fin problem.cells.length → SignedRatio) (fits : Satisfies problem.rows point)
    (i : Fin problem.cells.length) :
    Equiv (gridMasses (problem.decode point fits).distro problem.cells problem.default i) (point i) := by
  let event := FiniteProbRecord.singletonEvent (problem.cells.getD i.val problem.default)
  have coefficients : problem.objectiveCoefficients (eventResponse event) = fun j => if j = i then 1 else 0 := by
    funext j
    have same : problem.cells.getD j.val problem.default = problem.cells.getD i.val problem.default ↔ j = i :=
      (List.getD_inj j.isLt i.isLt problem.distinct).trans ⟨Fin.ext, fun h => congrArg Fin.val h⟩
    change (if decide (problem.cells.getD j.val problem.default = problem.cells.getD i.val problem.default)
      then (1 : Int) else 0) = _
    by_cases equal : j = i
    · simp [equal]
    · have different : problem.cells.getD j.val problem.default ≠ problem.cells.getD i.val problem.default :=
        fun h => equal (same.mp h)
      simp only [if_neg equal, decide_eq_false different, Bool.false_eq_true, if_false]
  exact equiv_trans (problem.decodedEvent point fits event)
    (by rw [coefficients]; exact dot_unit _ i point)

theorem sameLaw_iff_masses [DecidableEq A] (problem : PartialMomentProblem A)
    (complete : ∀ cell, cell ∈ problem.cells) (left right : Distro A) :
    left.SameLaw right ↔ ∀ i, Equiv (gridMasses left problem.cells problem.default i)
      (gridMasses right problem.cells problem.default i) := by
  constructor
  · intro same i
    exact QProb.toSignedRatio_congr (same (FiniteProbRecord.singletonEvent (problem.cells.getD i.val problem.default)))
  · intro same
    apply FiniteProbRecord.probVal_extensional_of_singletons _ _ problem.cells problem.distinct complete
    intro cell
    obtain ⟨i, within, found⟩ := List.getElem_of_mem (complete cell)
    have agrees := (QProb.toSignedRatio_equiv_iff _ _).mp (same ⟨i, within⟩)
    change QProb.Equiv (left.record.probVal (FiniteProbRecord.singletonEvent
      (problem.cells.getD i problem.default))) (right.record.probVal (FiniteProbRecord.singletonEvent
      (problem.cells.getD i problem.default))) at agrees
    rwa [← List.getElem_eq_getD (h := within) problem.default, found] at agrees

private def projectedEvent [DecidableEq B] (target : PartialMomentProblem B) (read : A → B)
    (i : Fin target.cells.length) : Event A :=
  FiniteProbRecord.singletonEvent (target.cells.getD i.val target.default) ∘ read

def massMap [DecidableEq B] (source : PartialMomentProblem A) (target : PartialMomentProblem B) (read : A → B) :
    Fin target.cells.length → Fin source.cells.length → Int :=
  fun i => source.objectiveCoefficients (eventResponse (projectedEvent target read i))

theorem imageMasses [DecidableEq A] [DecidableEq B] (source : PartialMomentProblem A)
    (target : PartialMomentProblem B) (read : A → B) (law : Distro A)
    (support : law.AlmostSurely (fun cell => cell ∈ source.cells)) (i : Fin target.cells.length) :
    Equiv (gridMasses (law.map read) target.cells target.default i)
      (dot _ (source.massMap target read i) (gridMasses law source.cells source.default)) :=
  equiv_trans (QProb.toSignedRatio_congr (law.map_probVal read _))
    (equiv_trans (equiv_symm (eventResponse_expectation law (projectedEvent target read i)))
      (gridMasses_integer_expectation law _ _ source.distinct support _))

theorem decodedImage [DecidableEq B] (source : PartialMomentProblem A) (target : PartialMomentProblem B)
    (read : A → B) (point : Fin source.cells.length → SignedRatio) (fits : Satisfies source.rows point)
    (i : Fin target.cells.length) :
    Equiv (gridMasses ((source.decode point fits).distro.map read) target.cells target.default i)
      (dot _ (source.massMap target read i) point) :=
  equiv_trans (QProb.toSignedRatio_congr ((source.decode point fits).distro.map_probVal read _))
    (source.decodedEvent point fits (projectedEvent target read i))

end Thesis.Probability.Distros.PartialMomentProblem
