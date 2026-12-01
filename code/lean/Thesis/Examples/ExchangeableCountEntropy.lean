import Thesis.Probability.ExchangeableCountEntropy

/-!
# Exact rational inputs for compressed count fitting

The mean-only example uses the fair binomial count law. The two-moment
example assigns mass 3/8 to each extreme count and 1/4 to the middle
count. It is exchangeable and correlated: the chance of two active bits
is 3/8, versus 1/4 under independence with the same one-bit mean.
The boundary example forces both bits to zero and retains the other
count cells with weight zero.
-/

namespace Thesis.Examples.ExchangeableCountEntropy

open Probability Probability.Distros
open Probability.Distros.ExchangeableCountEntropy

private def fairCounts : Distro (Fin 4) := binomialDistro 3 1 1 (by decide)
private def halfPopulation : SignedRatio := ⟨3, 2, by decide⟩
private def meanOnly := problem 3 halfPopulation none

example : meanOnly.CandidateFeasible (fun i => (fairCounts.pmf i).toSignedRatio) := by
  have normalized : Probability.Distros.RationalLinear.Simplex (fun i => (fairCounts.pmf i).toSignedRatio) := by
    change Probability.Distros.RationalLinear.Simplex _
    apply (Probability.Distros.RationalLinear.satisfies_simplex_iff 4 _).mp
    decide +kernel
  refine ⟨normalized, ?_⟩
  change ∀ row ∈ meanOnly.rows, row.Holds (fun i => (fairCounts.pmf i).toSignedRatio)
  decide +kernel

/-- In the fair example the count multiplicity cancels in the point
query, giving the same mass for strings in different count orbits. -/
example : QProb.Equiv (stringMass 3 fairCounts (fun _ => false)) ⟨1, 8, by decide⟩ := by decide +kernel
example : QProb.Equiv (stringMass 3 fairCounts (fun i => decide (i = 0))) ⟨1, 8, by decide⟩ := by decide +kernel

private def correlated : Distro (Fin 3) :=
  ⟨⟨[(0, 3), (1, 2), (2, 3)], 8, by decide, by decide⟩⟩
private def correlatedProblem := problem 2 SignedRatio.one (some ⟨3, 8, by decide⟩)

example : correlatedProblem.CandidateFeasible (fun i => (correlated.pmf i).toSignedRatio) := by decide +kernel
example : QProb.Equiv (stringMass 2 correlated (fun _ => true)) ⟨3, 8, by decide⟩ := by decide +kernel
example : QProb.LT (⟨1, 4, by decide⟩ : QProb) (stringMass 2 correlated (fun _ => true)) := by decide +kernel

private def allZero : Distro (Fin 3) :=
  ⟨⟨[(0, 1), (1, 0), (2, 0)], 1, by decide, by decide⟩⟩
private def boundary := problem 2 SignedRatio.zero (some SignedRatio.zero)

example : boundary.CandidateFeasible (fun i => (allZero.pmf i).toSignedRatio) := by decide +kernel
example : (stringMass 2 allZero (fun _ => true)).num = 0 := by decide +kernel


private def verifiedStatus (n : Nat) (mean : SignedRatio) (pairs : Option SignedRatio)
    (law : Distro (Fin (n + 1))) (tolerance : PositiveRatio) : Bool :=
  match checkFit n mean pairs (fun i => (law.pmf i).toSignedRatio) (fun _ => SignedRatio.zero) tolerance with
  | .certified _ _ => true
  | _ => false

-- These executable fits use the count grid. The correlated case can
-- use a valid conservative bound from the zero multiplier vector.
#guard verifiedStatus 3 halfPopulation none fairCounts (PositiveRatio.ofNat 2 (by decide))
#guard verifiedStatus 2 SignedRatio.one (some ⟨3, 8, by decide⟩) correlated (PositiveRatio.ofNat 2 (by decide))
#guard verifiedStatus 2 SignedRatio.zero (some SignedRatio.zero) allZero (PositiveRatio.ofNat 8 (by decide))

end Thesis.Examples.ExchangeableCountEntropy
