import Thesis.Probability.Distros.EntropyUniform
import Thesis.Probability.Distros.Reweight

/-!
# An operational test for independent updates

Two devices each have two possible outcomes, and the baseline uses two
independent fair bits. Separate reports specify a new success rate of
three quarters for each device. If a joint update is supposed to
preserve independence under this kind of separate report, it must
return the product of those two new margins.

For a uniform reference, minimizing Pearson divergence is equivalent
to minimizing the sum of squared cell probabilities. It can prefer
a different coupling with the same margins. The example uses only
positive cells, so support conventions do not explain the difference.
This tests an additional selection principle. It does not assert that
the reports themselves prove independence in a causal model.
-/

namespace Thesis.Examples.QualitativeUpdateLimits

open Probability Probability.Distros

private def outcomes : EntropyGrid (Bool × Bool) :=
  ⟨[(false, false), (false, true), (true, false), (true, true)], by decide⟩

private def marginal : Distro Bool := ofWeightedAtoms [(false, 1), (true, 3)] (by decide)

private def independent : Distro (Bool × Bool) := marginal.product marginal

private def alternative : Distro (Bool × Bool) :=
  ofWeightedAtoms [((false, false), 1), ((false, true), 7), ((true, false), 7), ((true, true), 17)] (by decide)

private def pearsonUniform (law : Distro (Bool × Bool)) : QProb :=
  QProb.listSum (outcomes.cells.map fun x => QProb.mul (law.pmf x) (law.pmf x))

/-- The competing positive law agrees with both marginal reports. -/
theorem marginal_reports :
    (alternative.map Prod.fst).SameLaw marginal ∧ (alternative.map Prod.snd).SameLaw marginal := by
  constructor <;> apply Distro.sameLaw_of_pmf <;> intro b <;> cases b <;> decide +kernel

/-- Pearson minimization would reject the independent update. Scaling by
the uniform reference mass or subtracting the conventional constant does
not affect this strict order. -/
theorem pearson_rejects_product :
    QProb.LT (pearsonUniform alternative) (pearsonUniform independent) := by
  decide +kernel

end Thesis.Examples.QualitativeUpdateLimits
