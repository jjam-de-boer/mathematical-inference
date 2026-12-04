import Thesis.Probability.Distros.RationalHostDesign

namespace Thesis.Examples.RationalHostDesign

open Probability Probability.Distros
open RationalLinear SignedRatio

private def probabilityRows : List (Inequality 1) := [⟨fun _ => -1, zero⟩, ⟨fun _ => 1, one⟩]

/-- The old coordinate has already been read exactly. The candidate must
match it, and every attainable reading between zero and one is checked.
Reducing the tolerance to zero admits the endpoint zero and rejects
positive readings. -/
def scalarDesign (limit : SignedRatio) : ExperimentDesignProblem 1 1 0 0 where
  attainable := LinearFormula.ofClosed probabilityRows
  candidates := LinearFormula.ofClosed (blockEqualityRows (fun _ => 1) (fun _ => 1))
  original := [[]]
  retained := [[]]
  installed := [[]]
  safety := LinearFormula.ofClosed [⟨fun i => if i = 1 then 1 else 0, limit⟩]

#guard match (scalarDesign one).check with
  | .succeeds _ => true
  | _ => false
#guard match (scalarDesign zero).check with
  | .obstructed reading _ _ => decide (¬ LE (reading 0) zero)
  | _ => false

end Thesis.Examples.RationalHostDesign
