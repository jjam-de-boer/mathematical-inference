import Thesis.Probability.ExchangeableCountCertificate

/-!
The one-bit mean fixes a deterministic count law. A nonzero mean
multiplier gives scores 0 and 4, so the checker really evaluates a
nonconstant exponential partition. The exact boundary candidate is
certified to within a quarter bit. With a zero multiplier, the same
candidate gives a wide certificate because the unconstrained partition
leaves a one-bit gap. Both certificates retain the exact zero point query.
-/

namespace Thesis.Examples.ExchangeableCountCertificate

open Probability Probability.Distros ExchangeableCountEntropy

private def tolerance : PositiveRatio := ⟨1, 4, by decide, by decide⟩
private def boundary (i : Fin 2) : SignedRatio :=
  if i.val = 0 then SignedRatio.one else SignedRatio.zero

private abbrev boundaryProblem := problem 1 SignedRatio.zero none

private def tilted (r : Fin boundaryProblem.rows.length) : SignedRatio :=
  if r.val = 0 then ⟨4, 1, by decide⟩ else SignedRatio.zero

private def queryNull (certificate : boundaryProblem.ExternalCertificate (multiplicity 1) boundary) : Bool :=
  (checkedStringMass 1 SignedRatio.zero none boundary certificate.feasible (fun _ => true)).num == 0

private def tiltedStatus : Bool :=
  let result := checkFit 1 SignedRatio.zero none boundary tilted tolerance
  match result with
  | .certified certificate _ => queryNull certificate
  | _ => false

-- The actual check passes a quarter-bit gap with nonconstant scores.
#guard tiltedStatus

private def hasWideBracketAndNullQuery : Bool :=
  let result := checkFit 1 SignedRatio.zero none boundary (fun _ => SignedRatio.zero) tolerance
  match result with
  | .gapTooWide certificate _ => queryNull certificate
  | _ => false

-- The wide-gap result retains exact feasibility and the forced zero.
#guard hasWideBracketAndNullQuery

end Thesis.Examples.ExchangeableCountCertificate
