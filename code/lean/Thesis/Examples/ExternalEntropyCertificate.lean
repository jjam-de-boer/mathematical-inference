import Thesis.Probability.ConstructiveRealExternalEntropyCertificate

/-!
# A checked fit and a deliberately loose dual proposal

The one-state law has entropy zero. Its redundant row is (0 leq 1).
The zero multiplier gives a tight dual objective. A large multiplier
on the same slack row still gives a valid upper bound, but its certified
gap is too wide. The invalid candidate and invalid multiplier paths
are distinguished before evaluating logarithms or exponentials.
-/

namespace Thesis.Examples.ExternalEntropyCertificate

open Probability Probability.Distros

private def problem : RationalEntropyProblem 1 :=
  ⟨by decide, [⟨fun _ => SignedRatio.zero, SignedRatio.one⟩]⟩

private def tolerance : PositiveRatio := PositiveRatio.ofNat 4 (by decide)

private def status (mass multiplier : SignedRatio) : Nat :=
  match problem.checkExternalFit (fun _ => PositiveRatio.one) (fun _ => mass) (fun _ => multiplier) tolerance with
  | .certified _ _ => 0
  | .gapTooWide _ _ => 1
  | .invalidCandidate _ => 2
  | .invalidMultipliers _ => 3

-- These checks exercise the executable proposal and enclosure paths.
#guard status SignedRatio.one SignedRatio.zero == 0
#guard status SignedRatio.one ⟨16, 1, by decide⟩ == 1

example : status SignedRatio.zero SignedRatio.zero = 2 := by decide +kernel
example : status SignedRatio.one ⟨-1, 1, by decide⟩ = 3 := by decide +kernel

end Thesis.Examples.ExternalEntropyCertificate
