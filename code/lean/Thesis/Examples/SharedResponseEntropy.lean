import Thesis.CausalTransport.SharedResponseEntropy
import Thesis.Examples.SharedResponseSupportedBounds

/-!
# Equal-entropy endpoints can conceal causal entropy ambiguity

The supplied observational law always observes the false treatment and
the false response. The two compatible response tables disagree only on a
response to the other treatment. Under setting the treatment true, both
endpoint outcome laws are deterministic and have entropy zero. The
half-and-half mixture still reproduces the same observational law, but
the two equally likely outcomes now give exactly one bit of entropy.
-/

namespace Thesis.Causality.Examples.SharedResponseEntropy

open Probability Probability.Distros Causality.SharedResponse
open BinaryBow
open SharedResponseLinearBounds.Bow (observed)
open SharedResponseSupportedBounds.Bow (endpointLaw endpointLaw_fits)

private def endpoint (bit : Bool) : Distro (Table signature) :=
  ⟨endpointLaw bit⟩

private def midpoint : Distro (Table signature) :=
  (endpoint false).mixture (endpoint true) 1 1 (by decide)

theorem midpoint_fits : Fits signature observed midpoint.record :=
  fits_mixture signature observed (endpoint false) (endpoint true)
    (endpointLaw_fits false) (endpointLaw_fits true) 1 1 (by decide)

theorem endpoint_entropy_zero (bit : Bool) :
    ExactLog.Equiv (jointEntropy (outcomeLaw signature (intervention true) (endpoint bit))) ExactLog.zero := by
  cases bit <;> decide +kernel

/-- Both endpoints have the same entropy but distinct event laws. The
outcome alternates between false and true for the target under the setting. -/
theorem endpoints_differ :
    ¬ (outcomeLaw signature (intervention true) (endpoint false)).SameLaw
      (outcomeLaw signature (intervention true) (endpoint true)) := by
  intro same
  exact (by decide +kernel : ¬ QProb.Equiv
    ((outcomeLaw signature (intervention true) (endpoint false)).record.probVal (fun values => values y))
    ((outcomeLaw signature (intervention true) (endpoint true)).record.probVal (fun values => values y)))
    (same (fun values => values y))

theorem midpoint_entropy_one :
    ExactLog.Equiv (jointEntropy (outcomeLaw signature (intervention true) midpoint))
      (ExactLog.log (PositiveRatio.ofNat 2 (by decide))) := by
  decide +kernel

theorem outcome_entropy_unidentified :
    ¬ OutcomeEntropyIdentified signature observed (intervention true) := by
  intro identified
  have law := (outcomeEntropyIdentified_iff_law signature observed (intervention true)).mp identified
  exact endpoints_differ (law.2 (endpoint false) (endpoint true) (endpointLaw_fits false) (endpointLaw_fits true))

private def source : PartialMomentProblem Bool where
  cells := [false, true]
  default := false
  nonempty := by decide
  distinct := by decide
  intervals := []

private def impossible : PartialMomentProblem Bool :=
  { source with intervals := [MomentInterval.exact (fun _ => 0) SignedRatio.one] }

private def constantGrid : EntropyGrid Bool := ⟨[true], by decide⟩
private def coarseTolerance : QProb := ⟨1, 2, by decide⟩

/-- The executable solver distinguishes two feasible witnesses from a
linear refutation. A constant readout reaches the certified shortcut. -/
example :
    (match source.solveReadoutEntropy (fun _ => true) constantGrid (by intro _; simp [constantGrid])
      coarseTolerance (by decide) with
    | .feasible certificate => decide (SignedRatio.LE certificate.lower SignedRatio.zero ∧
        QProb.LE certificate.upper coarseTolerance)
    | .infeasible _ => false) = true := by decide +kernel

example :
    (match impossible.solveReadoutEntropy (fun _ => true) constantGrid (by intro _; simp [constantGrid])
      coarseTolerance (by decide) with
    | .feasible _ => false
    | .infeasible _ => true) = true := by decide +kernel

end Thesis.Causality.Examples.SharedResponseEntropy
