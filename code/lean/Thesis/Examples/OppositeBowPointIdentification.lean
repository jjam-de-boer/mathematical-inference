import Thesis.Examples.OppositeBowPointIdentification.Witnesses

namespace Thesis.Causality.Examples.OppositeBowPointIdentification

open Probability

/-!
# Exact risks on the opposite-bow four-cycle

Every family law has a finite rational fit. Its forced B risk is either
the AND value or the XOR value. The latter is attained exactly when
the associated parameter is a rational square. The proof covers all
finite hidden DAGs with the declared projection, including arbitrary
finite hidden alphabets and rational denominators.
-/

namespace FamilyParameter

/-- The parameterization by parity mass is equivalent to using the
rational square-test parameter s in the closed interval [1/32, 1/8]. -/
def ofSquareParameter (s : QProb) (lower : s.den ≤ 32 * s.num) (upper : 8 * s.num ≤ s.den) :
    FamilyParameter where
  joint := ⟨s.den - s.num, 2 * (s.den - 2 * s.num), by have := s.den_pos; omega⟩
  lower := by
    change 31 * (2 * (s.den - 2 * s.num)) ≤ 60 * (s.den - s.num)
    have := s.den_pos
    omega
  upper := by
    change 12 * (s.den - s.num) ≤ 7 * (2 * (s.den - 2 * s.num))
    have := s.den_pos
    omega

theorem squareParameter_ofSquareParameter (s : QProb) (lower : s.den ≤ 32 * s.num)
    (upper : 8 * s.num ≤ s.den) :
    QProb.Equiv (ofSquareParameter s lower upper).squareParameter s := by
  let p := ofSquareParameter s lower upper
  have num : p.gap = 2 * s.num := by
    change 2 * (s.den - s.num) - 2 * (s.den - 2 * s.num) = _
    have := s.den_pos
    omega
  have den : p.squareDen = 2 * s.den := by
    change 4 * (s.den - s.num) - 2 * (s.den - 2 * s.num) = _
    have := s.den_pos
    omega
  change p.gap * s.den = s.num * p.squareDen
  rw [num, den]
  ac_rfl

variable (p : FamilyParameter)

/-- An attainable risk is witnessed by an actual fitted finite hidden DAG. -/
def Attainable (risk : QProb) : Prop :=
  ∃ model : ProjectedHiddenDAGModel graph, Fits model p.law ∧ QProb.Equiv risk (childRisk model)

theorem attainable_iff (risk : QProb) : p.Attainable risk ↔ AllowedRisk p risk := by
  constructor
  · rintro ⟨model, fitted, value⟩
    rcases allowedRisk_of_moments model fitted p.law_moments with andValue | ⟨root, square, xorValue⟩
    · exact Or.inl (QProb.equiv_trans value andValue)
    · exact Or.inr ⟨root, square, QProb.equiv_trans value xorValue⟩
  · rintro (andValue | ⟨root, square, xorValue⟩)
    · exact ⟨p.andWitness, p.and_fits, QProb.equiv_trans andValue (QProb.equiv_symm p.and_risk_eq)⟩
    · exact ⟨p.xorWitness root square, p.xor_fits root square,
        QProb.equiv_trans xorValue (QProb.equiv_symm (p.xor_risk_eq root square))⟩

/-- A successful square test yields precisely two distinct attained risks. -/
theorem attainable_square (root : QProb) (square : QProb.Equiv (QProb.mul root root) p.squareParameter)
    (risk : QProb) : p.Attainable risk ↔ QProb.Equiv risk p.andRisk ∨ QProb.Equiv risk p.xorRisk := by
  rw [p.attainable_iff]
  constructor
  · rintro (andValue | ⟨_, _, xorValue⟩)
    · exact Or.inl andValue
    · exact Or.inr xorValue
  · rintro (andValue | xorValue)
    · exact Or.inl andValue
    · exact Or.inr ⟨root, square, xorValue⟩

/-- A failed exact square test yields a single attained risk. -/
theorem attainable_nonsquare (none : p.squareParameter.squareRoot? = Option.none)
    (risk : QProb) : p.Attainable risk ↔ QProb.Equiv risk p.andRisk := by
  rw [p.attainable_iff]
  constructor
  · rintro (andValue | ⟨root, square, _⟩)
    · exact andValue
    · obtain ⟨found, computed, _⟩ := QProb.squareRoot?_complete _ root square
      rw [none] at computed
      cases computed
  · exact Or.inl

/-- Point identification is exactly the nonsquare result of the executable
test. Compatibility always holds by the AND witness. -/
theorem point_identified_iff_nonsquare :
    (∀ first second : ProjectedHiddenDAGModel graph, Fits first p.law → Fits second p.law →
      QProb.Equiv (childRisk first) (childRisk second)) ↔ p.squareParameter.squareRoot? = none := by
  constructor
  · intro agrees
    cases checked : p.squareParameter.squareRoot? with
    | none => rfl
    | some root =>
      have square := QProb.squareRoot?_some checked
      have same := agrees p.andWitness (p.xorWitness root square) p.and_fits (p.xor_fits root square)
      exact False.elim (p.risk_distinct (QProb.equiv_trans (QProb.equiv_symm p.and_risk_eq)
        (QProb.equiv_trans same (p.xor_risk_eq root square))))
  · intro none first second left right
    have firstValue := (p.attainable_nonsquare none _).mp ⟨first, left, QProb.equiv_refl _⟩
    have secondValue := (p.attainable_nonsquare none _).mp ⟨second, right, QProb.equiv_refl _⟩
    exact QProb.equiv_trans firstValue (QProb.equiv_symm secondValue)

private theorem squareNone_of_equiv {left right : QProb} (same : QProb.Equiv left right)
    (absent : left.squareRoot? = none) : right.squareRoot? = none := by
  cases checked : right.squareRoot? with
  | none => rfl
  | some root =>
    have square := QProb.equiv_trans (QProb.squareRoot?_some checked) (QProb.equiv_symm same)
    obtain ⟨found, computed, _⟩ := QProb.squareRoot?_complete left root square
    rw [absent] at computed
    cases computed

/-- In the original parameter s, the intervention risk is
point-identified exactly when the rational square test for s fails. -/
theorem point_identified_iff_original_parameter (s : QProb) (lower : s.den ≤ 32 * s.num)
    (upper : 8 * s.num ≤ s.den) :
    let parameter := ofSquareParameter s lower upper
    (∀ first second : ProjectedHiddenDAGModel graph, Fits first parameter.law → Fits second parameter.law →
      QProb.Equiv (childRisk first) (childRisk second)) ↔ s.squareRoot? = none := by
  dsimp only
  rw [(ofSquareParameter s lower upper).point_identified_iff_nonsquare]
  have same := squareParameter_ofSquareParameter s lower upper
  exact ⟨squareNone_of_equiv same, squareNone_of_equiv (QProb.equiv_symm same)⟩

end FamilyParameter

private def squareExample : FamilyParameter := ⟨⟨15, 28, by decide⟩, by decide, by decide⟩
private def nonSquareExample : FamilyParameter := ⟨⟨7, 12, by decide⟩, by decide, by decide⟩

local instance : DecidableEq signature.Assignment := signature.assignmentDecidableEq

private theorem squareExample_law (event : Event signature.Assignment) :
    QProb.Equiv (squareLaw.probVal event) (squareExample.law.probVal event) := by
  apply FiniteProbRecord.probVal_extensional_of_singletons _ _ signature.assignmentEnumeration
    signature.assignmentEnumeration_nodup signature.assignmentEnumeration_complete _ event
  have checked : signature.assignmentEnumeration.all (fun row =>
      decide (QProb.Equiv (squareLaw.probVal (FiniteProbRecord.singletonEvent row))
        (squareExample.law.probVal (FiniteProbRecord.singletonEvent row)))) = true := by decide +kernel
  exact fun row => of_decide_eq_true (List.all_eq_true.mp checked row (signature.assignmentEnumeration_complete row))

private theorem nonSquareExample_law (event : Event signature.Assignment) :
    QProb.Equiv (nonSquareLaw.probVal event) (nonSquareExample.law.probVal event) := by
  apply FiniteProbRecord.probVal_extensional_of_singletons _ _ signature.assignmentEnumeration
    signature.assignmentEnumeration_nodup signature.assignmentEnumeration_complete _ event
  have checked : signature.assignmentEnumeration.all (fun row =>
      decide (QProb.Equiv (nonSquareLaw.probVal (FiniteProbRecord.singletonEvent row))
        (nonSquareExample.law.probVal (FiniteProbRecord.singletonEvent row)))) = true := by decide +kernel
  exact fun row => of_decide_eq_true (List.all_eq_true.mp checked row (signature.assignmentEnumeration_complete row))

/-- The square-law regression has exactly two attainable risks. In
particular, no rational value strictly between them has a fitted witness. -/
theorem squareLaw_exact_risks (risk : QProb) :
    (∃ model : ProjectedHiddenDAGModel graph, Fits model squareLaw ∧ QProb.Equiv risk (childRisk model)) ↔
      QProb.Equiv risk ⟨15, 56, by decide⟩ ∨ QProb.Equiv risk ⟨3, 7, by decide⟩ := by
  have lawTransfer :
      (∃ model : ProjectedHiddenDAGModel graph, Fits model squareLaw ∧ QProb.Equiv risk (childRisk model)) ↔
        squareExample.Attainable risk := by
    constructor
    · rintro ⟨model, fit, value⟩
      exact ⟨model, fun event => QProb.equiv_trans (fit event) (squareExample_law event), value⟩
    · rintro ⟨model, fit, value⟩
      exact ⟨model, fun event => QProb.equiv_trans (fit event) (QProb.equiv_symm (squareExample_law event)), value⟩
  refine lawTransfer.trans ((squareExample.attainable_square ⟨1, 4, by decide⟩ (by decide +kernel) risk).trans ?_)
  have andValue : QProb.Equiv squareExample.andRisk ⟨15, 56, by decide⟩ := by decide +kernel
  have xorValue : QProb.Equiv squareExample.xorRisk ⟨3, 7, by decide⟩ := by decide +kernel
  exact or_congr
    ⟨fun h => QProb.equiv_trans h andValue, fun h => QProb.equiv_trans h (QProb.equiv_symm andValue)⟩
    ⟨fun h => QProb.equiv_trans h xorValue, fun h => QProb.equiv_trans h (QProb.equiv_symm xorValue)⟩

/-- The nonsquare law point-identifies the forced risk throughout the
declared projection class, with no bound on hidden topology or weights. -/
theorem nonSquare_identifies (original : ProjectedHiddenDAGModel graph) (fits : Fits original nonSquareLaw) :
    QProb.Equiv (childRisk original) ⟨7, 24, by decide⟩ := by
  have attainable : nonSquareExample.Attainable (childRisk original) :=
    ⟨original, fun event => QProb.equiv_trans (fits event) (nonSquareExample_law event), QProb.equiv_refl _⟩
  exact QProb.equiv_trans ((nonSquareExample.attainable_nonsquare (by decide +kernel) _).mp attainable)
    (by decide +kernel)

/-- Equal observational support on the same projection is compatible
with point identification at one law and genuine ambiguity at another. -/
theorem same_support_different_identification :
    (∀ row : signature.Assignment, squareLaw.support row = nonSquareLaw.support row) ∧
    Fits nonSquareFit nonSquareLaw ∧
    (∀ original : ProjectedHiddenDAGModel graph, Fits original nonSquareLaw →
      QProb.Equiv (childRisk original) ⟨7, 24, by decide⟩) ∧
    Fits andFit squareLaw ∧ Fits xorFit squareLaw ∧ ¬ QProb.Equiv (childRisk andFit) (childRisk xorFit) := by
  exact ⟨fun row => (witness_laws_support row).1.trans (witness_laws_support row).2.symm,
    nonSquare_fits, nonSquare_identifies, square_and_fits,
    fun event => QProb.equiv_trans (QProb.equiv_symm (square_fits_same_law event)) (square_and_fits event),
    square_disagreement⟩

end Thesis.Causality.Examples.OppositeBowPointIdentification
