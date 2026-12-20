import Thesis.Probability.Distros.Reweight
import Thesis.Probability.QProbOrder

/-!
# Finite plausibility rankings and prior underdetermination

The qualitative data below report whether one supported conditional
event is at most as plausible as another. The conditioning events
may differ. Undefined comparisons retain their own outcome.

On a bare two-outcome space the full table of such comparisons can
agree for distinct rational laws. Adding calibrated reference events
or independent replications would change the space of comparisons.
-/

namespace Thesis.Probability.Distros.QualitativePrior

variable {A : Type u}

/-- Outcome of an ordinal comparison, retaining explicit evidence
support on both sides. No relative numerical gap is reported. -/
def compareConditionals (law : Distro A) (first conditionFirst second conditionSecond : Event A) :
    Option Bool :=
  if left : law.record.EventPositive conditionFirst then
    if right : law.record.EventPositive conditionSecond then
      some (decide (QProb.LE ((law.record.conditionOn conditionFirst left).probVal first)
        ((law.record.conditionOn conditionSecond right).probVal second)))
    else none
  else none

/-- Two indistinguishable qualitative books may use different actual
relative frequencies on the same pair of outcomes. -/
def SameComparisons (p q : Distro A) : Prop :=
  ∀ first conditionFirst second conditionSecond,
    compareConditionals p first conditionFirst second conditionSecond =
      compareConditionals q first conditionFirst second conditionSecond

def threeToTwo : Distro Bool := ofWeightedAtoms [(false, 2), (true, 3)] (by decide)
def threeToOne : Distro Bool := ofWeightedAtoms [(false, 1), (true, 3)] (by decide)

private def eventOfBits (onFalse onTrue : Bool) : Event Bool :=
  fun value => if value then onTrue else onFalse

private theorem represents (event : Event Bool) :
    eventOfBits (event false) (event true) = event := by
  funext value
  cases value <;> rfl

private theorem finiteTable :
    ∀ a b c d e f g h : Bool,
      compareConditionals threeToTwo (eventOfBits a b) (eventOfBits c d) (eventOfBits e f) (eventOfBits g h) =
        compareConditionals threeToOne (eventOfBits a b) (eventOfBits c d) (eventOfBits e f) (eventOfBits g h) := by
  decide +kernel

theorem same_comparisons : SameComparisons threeToTwo threeToOne := by
  intro first conditionFirst second conditionSecond
  have check := finiteTable (first false) (first true) (conditionFirst false) (conditionFirst true)
    (second false) (second true) (conditionSecond false) (conditionSecond true)
  simpa only [represents] using check

theorem distinct_laws : ¬ threeToTwo.SameLaw threeToOne := by
  intro agrees
  have difference : ¬ QProb.Equiv (threeToTwo.record.probVal id) (threeToOne.record.probVal id) := by
    decide +kernel
  exact difference (agrees id)

end Thesis.Probability.Distros.QualitativePrior
