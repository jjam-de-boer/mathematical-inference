import Thesis.Probability.Distros.RationalLinearLazyCover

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

private def leftBlock (extra : Nat) (formula : LinearFormula n) : LinearFormula (n + extra) :=
  formula.map (List.map (fun atom => ⟨atom.row.leftBlock extra, atom.strict⟩))

private theorem leftBlock_iff (formula : LinearFormula n) (kept : Fin n → SignedRatio)
    (suffix : Fin extra → SignedRatio) :
    (leftBlock extra formula).Holds (Fin.addCases kept suffix) ↔ formula.Holds kept := by
  have atom_iff (atom : LinearAtom n) :
      (⟨atom.row.leftBlock extra, atom.strict⟩ : LinearAtom (n + extra)).Holds (Fin.addCases kept suffix) ↔
        atom.Holds kept := by
    unfold LinearAtom.Holds
    cases atom.strict
    · simpa only [Bool.false_eq_true, if_false, Fin.addCases_left] using atom.row.leftBlock_iff extra
        (Fin.addCases kept suffix)
    · have value := dot_leftBlock extra atom.row.coefficients (Fin.addCases kept suffix)
      simp only [Fin.addCases_left] at value
      simp only [if_true, Inequality.strict_iff, Inequality.leftBlock]
      exact not_congr (le_congr (equiv_refl _) value)
  constructor
  · rintro ⟨region, listed, holds⟩
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨source, member, fun atom inRegion => (atom_iff atom).mp (holds _ (List.mem_map_of_mem inRegion))⟩
  · rintro ⟨region, listed, holds⟩
    refine ⟨_, List.mem_map_of_mem listed, fun atom inRegion => ?_⟩
    obtain ⟨source, member, rfl⟩ := List.mem_map.mp inRegion
    exact (atom_iff source).mpr (holds source member)

private def failures : LinearFormula ((read + targetCount) + old) :=
  -- The existential macro search ranges over candidates only. Their
  -- exact equalities eliminate impossible failure branches before projection.
  let context := problem.original.intersection (leftBlock old problem.candidates)
  let differs := context.difference problem.retained
  let missing := context.difference (existsSuffix _ joint problem.installed)
  let violation := existsSuffix _ joint (problem.installed.difference problem.safety)
  (differs ++ missing) ++ (context.intersection violation).prune

def qualifiesFormula : LinearFormula (read + targetCount) :=
  problem.candidates.disjointDifference (existsSuffix _ old problem.failures)

theorem qualifies_iff (answer : Fin read → SignedRatio) (candidate : Fin targetCount → SignedRatio) :
    problem.qualifiesFormula.Holds (Fin.addCases answer candidate) ↔ problem.Qualifies answer candidate := by
  unfold qualifiesFormula Qualifies
  rw [disjointDifference_iff, existsSuffix_addCases]
  let chosen : Fin (read + targetCount) → SignedRatio := Fin.addCases answer candidate
  have fails (admissible : problem.candidates.Holds chosen) (original : Fin old → SignedRatio) :
      problem.failures.Holds (Fin.addCases chosen original) ↔
        problem.original.Holds (Fin.addCases chosen original) ∧
          ((¬ problem.retained.Holds (Fin.addCases chosen original) ∨
            ¬ (existsSuffix _ joint problem.installed).Holds (Fin.addCases chosen original)) ∨
            ∃ coupling : Fin joint → SignedRatio,
              problem.installed.Holds (Fin.addCases (Fin.addCases chosen original) coupling) ∧
                ¬ problem.safety.Holds (Fin.addCases (Fin.addCases chosen original) coupling)) := by
    simp only [failures, union_iff, difference_iff, prune_iff, intersection_iff, leftBlock_iff,
      admissible, and_true, existsSuffix_addCases _ _ (problem.installed.difference problem.safety) _]
    constructor
    · rintro ((⟨admitted, diff⟩ | ⟨admitted, missing⟩) | ⟨admitted, coupling, violates⟩)
      · exact ⟨admitted, Or.inl (Or.inl diff)⟩
      · exact ⟨admitted, Or.inl (Or.inr missing)⟩
      · exact ⟨admitted, Or.inr ⟨coupling, violates⟩⟩
    · rintro ⟨admitted, (diff | missing) | ⟨coupling, fits, violates⟩⟩
      · exact Or.inl (Or.inl ⟨admitted, diff⟩)
      · exact Or.inl (Or.inr ⟨admitted, missing⟩)
      · exact Or.inr ⟨admitted, coupling, fits, violates⟩
  constructor
  · rintro ⟨admissible, none⟩
    refine ⟨admissible, fun original admitted => ?_⟩
    have excludes (bad : _) : False :=
      none ⟨original, (fails admissible original).mpr ⟨admitted, bad⟩⟩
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
    obtain ⟨admitted, obstruction⟩ := (fails candidateFits original).mp failure
    obtain ⟨retained, extension, safe⟩ := robust original admitted
    rcases obstruction with (differs | missing) | ⟨coupling, fits, violates⟩
    · exact differs retained
    · exact missing ((existsSuffix_addCases _ _ _ _).mpr extension)
    · exact violates (safe coupling fits)

private def candidatesOn (domain : LinearFormula read) : ExperimentDesignProblem read targetCount old joint :=
  { problem with candidates := problem.candidates.intersection (leftBlock targetCount domain) }

private theorem candidatesOn_iff (domain : LinearFormula read) (answer : Fin read → SignedRatio)
    (candidate : Fin targetCount → SignedRatio) (available : domain.Holds answer) :
    (problem.candidatesOn domain).Qualifies answer candidate ↔ problem.Qualifies answer candidate := by
  simp only [Qualifies, candidatesOn, intersection_iff, leftBlock_iff, available, and_true]

private def attainableCandidates : ExperimentDesignProblem read targetCount old joint :=
  problem.candidatesOn problem.attainable

private theorem attainableCandidates_iff (answer : Fin read → SignedRatio)
    (candidate : Fin targetCount → SignedRatio) (available : problem.attainable.Holds answer) :
    problem.attainableCandidates.Qualifies answer candidate ↔ problem.Qualifies answer candidate :=
  problem.candidatesOn_iff problem.attainable answer candidate available

/-- Only an attainable reading can obstruct a design. Include its domain
while eliminating original and candidate coordinates, so the declared
simplex equalities constrain the inner partitions as well. -/
def obstructions : LinearFormula read :=
  problem.attainable.disjointDifference (existsSuffix _ targetCount problem.attainableCandidates.qualifiesFormula)

theorem obstructions_iff (answer : Fin read → SignedRatio) :
    problem.obstructions.Holds answer ↔
      problem.attainable.Holds answer ∧ ∀ candidate, ¬ problem.Qualifies answer candidate := by
  rw [obstructions, disjointDifference_iff, existsSuffix_addCases]
  refine and_congr_right (fun available => ?_)
  have signifies (target : Fin targetCount → SignedRatio) :=
    (problem.attainableCandidates.qualifies_iff answer target).trans
      (problem.attainableCandidates_iff answer target available)
  exact ⟨fun no target fits => no ⟨target, (signifies target).mpr fits⟩,
    fun no ⟨target, fits⟩ => no target ((signifies target).mp fits)⟩

/-- Keep the full attainable set at the outer search. Inner partitions
only need the simpler containing domain. This avoids introducing dense
reachability rows into the original-law failure checks. -/
def lazyObstructions (envelope : LinearFormula read) : LinearFormula read :=
  let restricted := problem.candidatesOn envelope
  problem.attainable.uncovered read targetCount restricted.candidates
    (existsSuffix _ old restricted.failures)

theorem lazyObstructions_iff (envelope : LinearFormula read)
    (contains : ∀ answer, problem.attainable.Holds answer → envelope.Holds answer)
    (answer : Fin read → SignedRatio) :
    (problem.lazyObstructions envelope).Holds answer ↔ problem.obstructions.Holds answer := by
  rw [lazyObstructions, LinearFormula.uncovered_iff, obstructions_iff]
  refine and_congr_right (fun available => ?_)
  have qualifies (candidate : Fin targetCount → SignedRatio) :
      ((problem.candidatesOn envelope).candidates.Holds (Fin.addCases answer candidate) ∧
        ¬ (existsSuffix _ old (problem.candidatesOn envelope).failures).Holds (Fin.addCases answer candidate)) ↔
      problem.Qualifies answer candidate :=
    (disjointDifference_iff _ _ _).symm.trans
      (((problem.candidatesOn envelope).qualifies_iff _ _).trans
        (problem.candidatesOn_iff envelope _ _ (contains _ available)))
  exact ⟨fun none candidate good => none ⟨candidate, (qualifies candidate).mpr good⟩,
    fun none ⟨candidate, good⟩ => none candidate ((qualifies candidate).mp good)⟩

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
