import Init.Omega

namespace Thesis.Causality.ResponseParityMeasurement

/-!
# Route failing response patterns to their certificates

The units with just one failing coordinate must report that coordinate.
After subtracting those masses, each two-failure pattern can divide
its mass between its two coordinates. In the three-coordinate panel,
units failing all three tests can fill any remaining capacity. These
constructions work on common-denominator counts, including zero cells.
-/

/-- Split a mass that may be assigned to either of two labels. The
first label takes as much as its capacity permits. -/
theorem splitTwo (mass first second : Nat) (room : mass ≤ first + second) :
    ∃ left right : Nat, left + right = mass ∧ left ≤ first ∧ right ≤ second := by
  refine ⟨min mass first, mass - min mass first, ?_, ?_, ?_⟩ <;> omega

/-- Supplies for cells failing at exactly two coordinates. Single-failure
cells have already consumed their mandatory share of the label capacities. -/
structure PairMasses where
  firstSecond : Nat
  firstThird : Nat
  secondThird : Nat

/-- One oriented share for each pair. The opposite share is the rest of
the corresponding supply. Spare capacity at any vertex can accept the
all-failure cell. -/
structure PairShares (mass : PairMasses) (first second third : Nat) where
  firstFromFirstSecond : Nat
  firstFromFirstThird : Nat
  secondFromSecondThird : Nat
  firstPairBound : firstFromFirstSecond ≤ mass.firstSecond
  secondPairBound : firstFromFirstThird ≤ mass.firstThird
  thirdPairBound : secondFromSecondThird ≤ mass.secondThird
  firstBound : firstFromFirstSecond + firstFromFirstThird ≤ first
  secondBound : (mass.firstSecond - firstFromFirstSecond) + secondFromSecondThird ≤ second
  thirdBound : (mass.firstThird - firstFromFirstThird) + (mass.secondThird - secondFromSecondThird) ≤ third

/-- Allocate the three pair cells when every pair and the total have
enough capacity. Reserve enough of the first pair for the first vertex
that the second and third vertices can still accommodate their pair.
The rest can then be placed greedily. -/
def allocatePairs (mass : PairMasses) (first second third : Nat)
    (firstSecond : mass.firstSecond ≤ first + second)
    (firstThird : mass.firstThird ≤ first + third)
    (secondThird : mass.secondThird ≤ second + third)
    (total : mass.firstSecond + mass.firstThird + mass.secondThird ≤ first + second + third) :
    PairShares mass first second third := by
  let chosen := max (mass.firstSecond - second)
    (mass.firstSecond + mass.secondThird - (second + third))
  have chosenSupply : chosen ≤ mass.firstSecond := by dsimp [chosen]; omega
  have chosenCapacity : chosen ≤ first := by dsimp [chosen]; omega
  have remainingSecond : mass.firstSecond - chosen ≤ second := by dsimp [chosen]; omega
  have firstThirdRoom : mass.firstThird ≤ (first - chosen) + third := by dsimp [chosen]; omega
  have secondThirdRoom : mass.secondThird ≤ (second - (mass.firstSecond - chosen)) + third := by
    dsimp [chosen]
    omega
  let fromFirstThird := min mass.firstThird (first - chosen)
  let fromSecondThird := min mass.secondThird (second - (mass.firstSecond - chosen))
  refine ⟨chosen, fromFirstThird, fromSecondThird, chosenSupply, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [fromFirstThird]; omega
  · dsimp [fromSecondThird]; omega
  · dsimp [fromFirstThird]; omega
  · dsimp [fromSecondThird]; omega
  · dsimp [fromFirstThird, fromSecondThird]
    omega

/-- Every residual slot can be filled from the all-failure cell
exactly when the aggregate capacity equals the aggregate supply. -/
theorem PairShares.residual_total {mass : PairMasses} {first second third : Nat}
    (shares : PairShares mass first second third) (allFailure : Nat)
    (total : mass.firstSecond + mass.firstThird + mass.secondThird + allFailure = first + second + third) :
    first - (shares.firstFromFirstSecond + shares.firstFromFirstThird) +
      (second - ((mass.firstSecond - shares.firstFromFirstSecond) + shares.secondFromSecondThird)) +
      (third - ((mass.firstThird - shares.firstFromFirstThird) +
        (mass.secondThird - shares.secondFromSecondThird))) = allFailure := by
  have firstPair := shares.firstPairBound
  have secondPair := shares.secondPairBound
  have thirdPair := shares.thirdPairBound
  have firstBound := shares.firstBound
  have secondBound := shares.secondBound
  have thirdBound := shares.thirdBound
  omega

/-- The seven cells with at least one failed test. The all-pass cell
routes to its own label and does not compete for any of these counts. -/
structure ThreeFailureMasses extends PairMasses where
  onlyFirst : Nat
  onlySecond : Nat
  onlyThird : Nat
  allThree : Nat

def ThreeFailureMasses.total (cells : ThreeFailureMasses) : Nat :=
  cells.onlyFirst + cells.onlySecond + cells.onlyThird +
    cells.firstSecond + cells.firstThird + cells.secondThird + cells.allThree

structure ThreeFailureLabels where
  first : Nat
  second : Nat
  third : Nat

/-- Each singleton and pair of report labels must accommodate the cells
that can only name those labels. The total is fixed by normalization. -/
structure ThreeFailureCuts (cells : ThreeFailureMasses) (labels : ThreeFailureLabels) : Prop where
  onlyFirst : cells.onlyFirst ≤ labels.first
  onlySecond : cells.onlySecond ≤ labels.second
  onlyThird : cells.onlyThird ≤ labels.third
  firstSecond : cells.onlyFirst + cells.onlySecond + cells.firstSecond ≤ labels.first + labels.second
  firstThird : cells.onlyFirst + cells.onlyThird + cells.firstThird ≤ labels.first + labels.third
  secondThird : cells.onlySecond + cells.onlyThird + cells.secondThird ≤ labels.second + labels.third
  total : cells.total = labels.first + labels.second + labels.third

/-- Exact integer routing counts with the seven cell and three label
margins. Singleton cells are forced. Each pair uses just one free share,
with its remainder assigned to the other label. -/
structure ThreeFailureAllocation (cells : ThreeFailureMasses) (labels : ThreeFailureLabels) where
  firstFromFirstSecond : Nat
  firstFromFirstThird : Nat
  secondFromSecondThird : Nat
  firstFromAll : Nat
  secondFromAll : Nat
  thirdFromAll : Nat
  firstPairBound : firstFromFirstSecond ≤ cells.firstSecond
  secondPairBound : firstFromFirstThird ≤ cells.firstThird
  thirdPairBound : secondFromSecondThird ≤ cells.secondThird
  allSplit : firstFromAll + secondFromAll + thirdFromAll = cells.allThree
  firstTotal : cells.onlyFirst + firstFromFirstSecond + firstFromFirstThird + firstFromAll = labels.first
  secondTotal : cells.onlySecond + (cells.firstSecond - firstFromFirstSecond) + secondFromSecondThird +
    secondFromAll = labels.second
  thirdTotal : cells.onlyThird + (cells.firstThird - firstFromFirstThird) + (cells.secondThird - secondFromSecondThird) +
    thirdFromAll = labels.third

/-- Subtract the mandatory singleton cells, allocate the three pair
cells, and put the all-failure cell into exactly the remaining slots. -/
def allocateThreeFailures (cells : ThreeFailureMasses) (labels : ThreeFailureLabels)
    (cuts : ThreeFailureCuts cells labels) : ThreeFailureAllocation cells labels := by
  let first := labels.first - cells.onlyFirst
  let second := labels.second - cells.onlySecond
  let third := labels.third - cells.onlyThird
  have firstLegal := cuts.onlyFirst
  have secondLegal := cuts.onlySecond
  have thirdLegal := cuts.onlyThird
  have pairFirstSecond := cuts.firstSecond
  have pairFirstThird := cuts.firstThird
  have pairSecondThird := cuts.secondThird
  have total := cuts.total
  unfold ThreeFailureMasses.total at total
  let pairs := allocatePairs cells.toPairMasses first second third
    (by dsimp [first, second]; omega)
    (by dsimp [first, third]; omega)
    (by dsimp [second, third]; omega)
    (by dsimp [first, second, third]; omega)
  let restFirst := first - (pairs.firstFromFirstSecond + pairs.firstFromFirstThird)
  let restSecond := second - ((cells.firstSecond - pairs.firstFromFirstSecond) + pairs.secondFromSecondThird)
  let restThird := third - ((cells.firstThird - pairs.firstFromFirstThird) +
    (cells.secondThird - pairs.secondFromSecondThird))
  have restTotal : restFirst + restSecond + restThird = cells.allThree :=
    pairs.residual_total _ (by dsimp [first, second, third]; omega)
  refine ⟨pairs.firstFromFirstSecond, pairs.firstFromFirstThird, pairs.secondFromSecondThird,
    restFirst, restSecond, restThird, pairs.firstPairBound, pairs.secondPairBound, pairs.thirdPairBound,
    restTotal, ?_, ?_, ?_⟩
  · have filled := pairs.firstBound
    dsimp [restFirst, first] at filled ⊢
    omega
  · have filled := pairs.secondBound
    dsimp [restSecond, second] at filled ⊢
    omega
  · have filled := pairs.thirdBound
    dsimp [restThird, third] at filled ⊢
    omega

/-- The cut inequalities are also necessary. Each restricted set of
labels receives its forced cells regardless of how the other cells
are routed. -/
theorem ThreeFailureAllocation.cuts {cells : ThreeFailureMasses} {labels : ThreeFailureLabels}
    (allocation : ThreeFailureAllocation cells labels) : ThreeFailureCuts cells labels := by
  have firstBound := allocation.firstPairBound
  have secondBound := allocation.secondPairBound
  have thirdBound := allocation.thirdPairBound
  have allSplit := allocation.allSplit
  have firstTotal := allocation.firstTotal
  have secondTotal := allocation.secondTotal
  have thirdTotal := allocation.thirdTotal
  constructor
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · unfold ThreeFailureMasses.total
    omega

theorem threeFailureAllocation_iff_cuts (cells : ThreeFailureMasses) (labels : ThreeFailureLabels) :
    Nonempty (ThreeFailureAllocation cells labels) ↔ ThreeFailureCuts cells labels :=
  ⟨fun ⟨allocation⟩ => allocation.cuts, fun cuts => ⟨allocateThreeFailures cells labels cuts⟩⟩

end Thesis.Causality.ResponseParityMeasurement
