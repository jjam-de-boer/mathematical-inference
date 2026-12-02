import Thesis.Probability.Distros.RationalLinearImage

/-!
# Four exact verdicts for a finite set of tolerance bounds

A bad compatible point refutes universal safety. Certifying that the
decision is always bad also requires refuting feasibility of the safe
subsystem. Both branches retain their meanings even at equality.
-/

namespace Thesis.Probability.Distros.RationalLinear

abbrev Point (n : Nat) := Fin n → SignedRatio

structure ViolatingPoint (evidence safety : List (Inequality n)) where
  point : Point n
  compatible : Satisfies evidence point
  row : Inequality n
  tested : row ∈ safety
  violates : ¬ row.Holds point

theorem ViolatingPoint.notSafe (witness : ViolatingPoint evidence safety) :
    ¬ Satisfies safety witness.point :=
  fun holds => witness.violates (holds witness.row witness.tested)

inductive VerdictCheck (evidence safety : List (Inequality n)) where
  | inconsistent (refutes : ∀ point, ¬ Satisfies evidence point)
  | safe (point : Point n) (fits : Satisfies evidence point)
      (proof : ∀ point, Satisfies evidence point → Satisfies safety point)
  | violation (witness : ViolatingPoint evidence safety)
      (proof : ∀ point, Satisfies evidence point → ¬ Satisfies safety point)
  | unresolved (safePoint : Point n) (fits : Satisfies evidence safePoint)
      (safe : Satisfies safety safePoint) (witness : ViolatingPoint evidence safety)

/-- Decide the status of the entire evidence class. The mixed branch
returns two actual compatible rational laws at opposite verdicts. -/
def checkVerdict (evidence safety : List (Inequality n)) : VerdictCheck evidence safety :=
  match solvePruned n evidence with
  | .infeasible refutes => .inconsistent (fun point fits => refutes.not_exists ⟨point, fits⟩)
  | .feasible point fits =>
    match checkContainment evidence safety with
    | .included proof => .safe point fits proof
    | .excluded bad compatible row tested violates =>
      let witness := ⟨bad, compatible, row, tested, violates⟩
      match solvePruned n (evidence ++ safety) with
      | .infeasible refutes => .violation witness (fun current before after =>
          refutes.not_exists ⟨current, fun inequality member =>
            (List.mem_append.mp member).elim (before inequality) (after inequality)⟩)
      | .feasible good proof => .unresolved good
          (fun inequality member => proof inequality (List.mem_append_left _ member))
          (fun inequality member => proof inequality (List.mem_append_right _ member)) witness

end Thesis.Probability.Distros.RationalLinear
