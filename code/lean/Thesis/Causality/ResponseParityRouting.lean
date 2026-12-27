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

end Thesis.Causality.ResponseParityMeasurement
