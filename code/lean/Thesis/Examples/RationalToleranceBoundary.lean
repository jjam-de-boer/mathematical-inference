import Thesis.Probability.Distros.RationalToleranceBoundarySearch

/-!
# Two risk changes, only one of which can change the verdict

The first risk varies between zero and one. The second is already
bounded by a quarter. At tolerance one half, the first risk has an
active boundary and the second stays strictly inside tolerance.
Reading the first risk decides safety even when the second risk
remains numerically undetermined.
-/

namespace Thesis.Examples.RationalToleranceBoundary

open Probability Probability.Distros.RationalLinear SignedRatio

private def half : SignedRatio := ⟨1, 2, by decide⟩
private def quarter : SignedRatio := ⟨1, 4, by decide⟩
private def point (first second : SignedRatio) : Assignment 2 :=
  fun i => if i = 0 then first else second

private def first : Fin 2 → Int := fun i => if i = 0 then 1 else 0
private def second : Fin 2 → Int := fun i => if i = 1 then 1 else 0

private def firstLower : Inequality 2 := ⟨fun i => -first i, zero⟩
private def secondUpper : Inequality 2 := ⟨second, quarter⟩
private def firstTest : Inequality 2 := ⟨first, half⟩
private def secondTest : Inequality 2 := ⟨second, half⟩

def baseline : List (Inequality 2) :=
  [firstLower, ⟨first, one⟩, ⟨fun i => -second i, zero⟩, secondUpper]

def safety : List (Inequality 2) :=
  [firstTest, ⟨fun i => -first i, half⟩, secondTest, ⟨fun i => -second i, half⟩]

private def center : Assignment 2 := point half ⟨1, 8, by decide⟩

theorem centerInterior : RelativeInterior baseline center := by
  have strict : ∀ row ∈ baseline, row.Strict center := by decide +kernel
  exact ⟨fun row listed => row.holds_of_strict center (strict row listed),
    fun row listed => Or.inl (strict row listed)⟩

theorem firstActive : ActiveBoundary baseline safety firstTest :=
  ⟨center, centerInterior, by decide +kernel, by decide +kernel⟩

theorem secondInactive : ¬ ActiveBoundary baseline safety secondTest := by
  rintro ⟨values, inside, _, tight⟩
  have limited := inside.1 secondUpper (by simp [baseline])
  have impossible : LE half quarter := (le_congr tight (equiv_refl _)).mp limited
  exact (by decide +kernel : ¬ LE half quarter) impossible

private theorem negativeInactive (row : Fin 2 → Int)
    (floor : (⟨row, zero⟩ : Inequality 2) ∈ baseline) :
    ¬ ActiveBoundary baseline safety ⟨row, half⟩ := by
  rintro ⟨values, inside, _, tight⟩
  have limited := inside.1 ⟨row, zero⟩ floor
  have impossible : LE half zero := (le_congr tight (equiv_refl _)).mp limited
  exact (by decide +kernel : ¬ LE half zero) impossible

theorem readingFirstSettles : SettlesRows baseline safety [first] := by
  apply (settlesRows_iff_preservesActive baseline safety [first] center centerInterior (by decide +kernel)).mpr
  intro row member active direction _ invisible
  simp only [safety, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with atFirst | atNegativeFirst | atSecond | atNegativeSecond
  · subst row
    exact invisible first (List.mem_cons_self ..)
  · subst row
    exact False.elim (negativeInactive _ (by simp [baseline, firstLower]) active)
  · subst row
    exact False.elim (secondInactive active)
  · subst row
    exact False.elim (negativeInactive _ (by simp [baseline]) active)

theorem undecidedWithoutReadings : ¬ SettlesRows baseline safety [] := by
  intro settles
  have flat := preservesActive_of_settlesRows baseline safety [] settles firstTest
    (by simp [safety]) firstActive (point one zero)
    (by
      intro row listed always
      have strictly : row.Strict center := (by decide +kernel :
        ∀ row ∈ baseline, row.Strict center) row listed
      exact False.elim (((row.strict_iff _).mp strictly)
        ((le_congr (equiv_refl _) (equiv_symm (always center centerInterior.1))).mp (le_refl _))))
    (fun _ listed => False.elim (List.not_mem_nil listed))
  exact (by decide +kernel : ¬ Equiv (dot 2 first (point one zero)) zero) flat

theorem readingFirstLeavesSecondUndetermined :
    ∃ left right, Satisfies baseline left ∧ Satisfies baseline right ∧
      EqualReadings [first] left right ∧ ¬ Equiv (dot 2 second left) (dot 2 second right) := by
  refine ⟨point half zero, point half quarter, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro read listed
  have equal := List.mem_singleton.mp listed
  subst read
  decide +kernel

/-- The executable check verifies the same distinction. The second row
needs a checked inactivity certificate because the single reading does
not determine its value. -/
def readingFirstCheck : Bool :=
  match checkBoundaries baseline safety [first] center centerInterior.1 (by decide +kernel) with
  | .decides _ => true
  | _ => false

#guard readingFirstCheck

def noReadingCheck : Bool :=
  match checkBoundaries baseline safety [] center centerInterior.1 (by decide +kernel) with
  | .ambiguous _ => true
  | _ => false

#guard noReadingCheck

end Thesis.Examples.RationalToleranceBoundary
