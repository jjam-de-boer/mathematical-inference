import Thesis.Probability.RelativeLogFeasibility

/-!
# Small executable checks of the actual bin search

With resolution two and depth one there are two regular bins and one
tail. A single free log variable reaches all three. A variable and
its inverse can both have relative weight at most one only at zero
log score. That search retains one of its nine bin assignments and
rejects the other eight through the rational feasibility checker.
-/

namespace Thesis.Examples.ConditionalEntropyLogBins

open Probability Probability.RelativeLogBins

private def grid : Grid := ⟨2, 1, by decide⟩

private def single (_ : Fin 1) : PositiveMonomial 1 := .coordinate 0

private def inversePair (slot : Fin 2) : PositiveMonomial 1 :=
  if slot.val = 0 then .coordinate 0 else .inverse (.coordinate 0)

#guard (grid.search single).map (fun representative => (representative.bins 0).val) == [0, 1, 2]

#guard (grid.search inversePair).length == 1

-- The edge shared by the final regular interval and the tail is
-- allowed in the tail. A positive ratio strictly below it is too.
#guard (grid.locate 1 (by decide) (grid.edge 1 (by decide) 2) (grid.edge_le_one 1 (by decide) 2)).val.val == 2

#guard (grid.locate 1 (by decide) ⟨1, 4, by decide, by decide⟩ (by decide)).val.val == 2


end Thesis.Examples.ConditionalEntropyLogBins
