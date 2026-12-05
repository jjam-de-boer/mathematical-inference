import Thesis.Probability.Distros.RationalLinearOpenProjection

/-!
# Symbolic experiment design for a common safe choice

Coordinates are ordered as reading, macro, original law, joint law.
An attainable reading is obstructive when every macro fails somewhere
in its full original fiber. Project first over installed laws, then over
original laws, then over the macro. Complementation at the corresponding
steps implements the alternating quantifiers without discretizing data.
-/

namespace Thesis.Probability.Distros.RationalLinear

open SignedRatio LinearFormula

structure ExperimentDesignProblem (read targetCount old joint : Nat) where
  attainable : LinearFormula read
  candidates : LinearFormula (read + targetCount)
  original : LinearFormula ((read + targetCount) + old)
  retained : LinearFormula ((read + targetCount) + old)
  installed : LinearFormula (((read + targetCount) + old) + joint)
  safety : LinearFormula (((read + targetCount) + old) + joint)

namespace ExperimentDesignProblem

variable {read targetCount old joint : Nat}
variable (problem : ExperimentDesignProblem read targetCount old joint)

def Qualifies (answer : Fin read → SignedRatio) (candidate : Fin targetCount → SignedRatio) : Prop :=
  let chosen : Fin (read + targetCount) → SignedRatio := Fin.addCases answer candidate
  problem.candidates.Holds chosen ∧
    ∀ original : Fin old → SignedRatio, problem.original.Holds (Fin.addCases chosen original) →
      let before : Fin ((read + targetCount) + old) → SignedRatio := Fin.addCases chosen original
      problem.retained.Holds before ∧
        (∃ coupling : Fin joint → SignedRatio, problem.installed.Holds (Fin.addCases before coupling)) ∧
        ∀ coupling : Fin joint → SignedRatio, problem.installed.Holds (Fin.addCases before coupling) →
          problem.safety.Holds (Fin.addCases before coupling)

private def failures : LinearFormula ((read + targetCount) + old) :=
  let missing := (existsSuffix _ joint problem.installed).prunedComplement
  let violation := existsSuffix _ joint (problem.installed.intersection problem.safety.prunedComplement)
  problem.original.intersection ((problem.retained.prunedComplement ++ missing) ++ violation)

def qualifiesFormula : LinearFormula (read + targetCount) :=
  problem.candidates.intersection (existsSuffix _ old problem.failures).prunedComplement

theorem qualifies_iff (answer : Fin read → SignedRatio) (candidate : Fin targetCount → SignedRatio) :
    problem.qualifiesFormula.Holds (Fin.addCases answer candidate) ↔ problem.Qualifies answer candidate := by
  unfold qualifiesFormula Qualifies
  rw [intersection_iff, LinearFormula.prunedComplement_iff, existsSuffix_addCases]
  let chosen : Fin (read + targetCount) → SignedRatio := Fin.addCases answer candidate
  have fails (original : Fin old → SignedRatio) :
      problem.failures.Holds (Fin.addCases chosen original) ↔
        problem.original.Holds (Fin.addCases chosen original) ∧
          ((¬ problem.retained.Holds (Fin.addCases chosen original) ∨
            ¬ (existsSuffix _ joint problem.installed).Holds (Fin.addCases chosen original)) ∨
            ∃ coupling : Fin joint → SignedRatio,
              problem.installed.Holds (Fin.addCases (Fin.addCases chosen original) coupling) ∧
                ¬ problem.safety.Holds (Fin.addCases (Fin.addCases chosen original) coupling)) := by
    rw [failures, intersection_iff, union_iff, union_iff, LinearFormula.prunedComplement_iff, LinearFormula.prunedComplement_iff,
      existsSuffix_addCases _ _ (problem.installed.intersection problem.safety.prunedComplement) _]
    refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
    constructor <;> rintro ⟨coupling, h⟩ <;> refine ⟨coupling, ?_⟩
    · exact ⟨((intersection_iff _ _ _).mp h).1,
        (LinearFormula.prunedComplement_iff _ _).mp ((intersection_iff _ _ _).mp h).2⟩
    · exact (intersection_iff _ _ _).mpr ⟨h.1, (LinearFormula.prunedComplement_iff _ _).mpr h.2⟩
  constructor
  · rintro ⟨admissible, none⟩
    refine ⟨admissible, fun original admitted => ?_⟩
    have excludes (bad : _) : False :=
      none ⟨original, (fails original).mpr ⟨admitted, bad⟩⟩
    have retained : problem.retained.Holds (Fin.addCases chosen original) := by
      by_cases good : problem.retained.Holds (Fin.addCases chosen original)
      · exact good
      · exact False.elim (excludes (Or.inl (Or.inl good)))
    have covered : (existsSuffix _ joint problem.installed).Holds (Fin.addCases chosen original) := by
      by_cases good : (existsSuffix _ joint problem.installed).Holds (Fin.addCases chosen original)
      · exact good
      · exact False.elim (excludes (Or.inl (Or.inr good)))
    refine ⟨retained, (existsSuffix_addCases _ _ _ _).mp covered, fun coupling fits => ?_⟩
    by_cases safe : problem.safety.Holds (Fin.addCases (Fin.addCases chosen original) coupling)
    · exact safe
    · exact False.elim (excludes (Or.inr ⟨coupling, fits, safe⟩))
  · rintro ⟨candidateFits, robust⟩
    refine ⟨candidateFits, fun ⟨original, failure⟩ => ?_⟩
    obtain ⟨admitted, obstruction⟩ := (fails original).mp failure
    obtain ⟨retained, extension, safe⟩ := robust original admitted
    rcases obstruction with (differs | missing) | ⟨coupling, fits, violates⟩
    · exact differs retained
    · exact missing ((existsSuffix_addCases _ _ _ _).mpr extension)
    · exact violates (safe coupling fits)

def obstructions : LinearFormula read :=
  problem.attainable.intersection (existsSuffix _ targetCount problem.qualifiesFormula).prunedComplement

theorem obstructions_iff (answer : Fin read → SignedRatio) :
    problem.obstructions.Holds answer ↔
      problem.attainable.Holds answer ∧ ∀ candidate, ¬ problem.Qualifies answer candidate := by
  rw [obstructions, intersection_iff, LinearFormula.prunedComplement_iff, existsSuffix_addCases]
  exact and_congr Iff.rfl
    ⟨fun no target fits => no ⟨target, (problem.qualifies_iff _ _).mpr fits⟩,
      fun no ⟨target, fits⟩ => no target ((problem.qualifies_iff _ _).mp fits)⟩

inductive Check (problem : ExperimentDesignProblem read targetCount old joint) where
  | empty (proof : ∀ answer, ¬ problem.attainable.Holds answer)
  | succeeds (proof : ∀ answer, problem.attainable.Holds answer → ∃ candidate, problem.Qualifies answer candidate)
  | obstructed (answer : Fin read → SignedRatio) (attained : problem.attainable.Holds answer)
      (proof : ∀ candidate, ¬ problem.Qualifies answer candidate)

def check : Check problem :=
  match problem.attainable.check with
  | .excluded noReading => .empty noReading
  | .feasible .. =>
    match problem.obstructions.check with
    | .feasible answer obstruction => by
      obtain ⟨attained, refutes⟩ := (problem.obstructions_iff _).mp obstruction
      exact .obstructed answer attained refutes
    | .excluded clear => .succeeds (fun answer attained => by
        have possible : (existsSuffix _ targetCount problem.qualifiesFormula).Holds answer := by
          by_cases h : (existsSuffix _ targetCount problem.qualifiesFormula).Holds answer
          · exact h
          · exact False.elim (clear answer ((problem.obstructions_iff _).mpr
              ⟨attained, fun candidate fits => h ((existsSuffix_addCases _ _ _ _).mpr
                ⟨candidate, (problem.qualifies_iff _ _).mpr fits⟩)⟩))
        obtain ⟨candidate, fits⟩ := (existsSuffix_addCases _ _ _ _).mp possible
        exact ⟨candidate, (problem.qualifies_iff _ _).mp fits⟩)

end ExperimentDesignProblem

end Thesis.Probability.Distros.RationalLinear
