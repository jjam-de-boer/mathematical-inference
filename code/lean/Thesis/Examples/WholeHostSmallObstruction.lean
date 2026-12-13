import Thesis.Examples.WholeHostPrecision
import Thesis.Probability.Distros.RationalHostSmallObstruction

/-!
# A two-population refutation of a native precision band

At radius one half the native tagged replacement admits all old tag
biases for an appropriate compatible report. Their risk changes are
the new bias minus the old bias, regardless of the coupling. The lazy
radius checker finds the obstructing report and the convex checker
extracts a short trace using the one-dimensional macro simplex.
-/

namespace Thesis.Examples.WholeHostSmallObstruction

open Probability Probability.Distros RationalLinear SignedRatio
open Causality.WholeHost Causality.CoupledSerialHost
open Thesis.Examples.WholeHostPrecision

private def problem : HostPrecisionProblem 2 2 2 4 := design.precision protocol tolerance [tagOne]

private def radius : SignedRatio := ⟨1, 2, by decide⟩

private def form (reverse : Bool) : MarginalForm 4 where
  coefficients i :=
    let scores : Fin 4 → Int := fun j => if j.val = 1 then -1 else if j.val = 3 then 1 else 0
    if reverse then -scores i else scores i
  denominator := 1
  positive := by decide

private def chart : AffineChart problem.host.candidates 1 :=
  AffineChart.simplex _ (fun candidate fits =>
    ((ObservationDesign.candidateProblem installed).rows_iff candidate).mp fits |>.1)

private theorem bounded (center : design.Answer) :
    LinearlyBounded (problem.host.populationRows center (fun _ => radius)) :=
  linearlyBounded_of_simplex _ (fun point fits =>
    (original.problem.rows_iff point).mp ((problem.host.populationRows_iff _ _ point).mp fits).1 |>.1)

structure Replay where
  center : design.Answer
  legal : Satisfies problem.centerRows center
  checked : problem.host.CheckedSafety
  witness : FittedPoint (problem.host.populationRows center (fun _ => radius))
  certificate : problem.host.SmallBandObstruction checked center (fun _ => radius) chart

def replay : Option Replay := do
  match problem.checkRadiusLazy radius with
  | .passes _ => none
  | .fails center legal originalLaw fits reads excludes =>
    let contract := problem.host.toParametricInstallation
    let checked ← contract.checkRisks contract.safety [form false, form true]
    match problem.host.checkSmallBand checked center (fun _ => radius) chart (bounded center) with
    | .obstructed witness certificate => some ⟨center, legal, checked, witness, certificate⟩
    | .macroFound target serves => False.elim (excludes target serves)
    | .inconsistent contradiction => False.elim (contradiction.not_exists
        ⟨originalLaw, (problem.host.populationRows_iff _ _ originalLaw).mpr ⟨fits, reads⟩⟩)

theorem Replay.refutes (result : Replay) (target : Fin 2 → SignedRatio)
    (fits : Satisfies problem.host.candidates target) :
    ¬ ∀ point ∈ result.certificate.populations, problem.host.ForPopulation point.val target :=
  HostDesignProblem.SmallBandObstruction.excludes _ _ _ _ _ result.certificate target fits

/-- Replay against the native host contract on the decoded full
original-law class represented by these exact vectors. -/
theorem Replay.refutesNative (result : Replay) (law : Distro (Causality.SharedResponse.TaggedUnit coarse Bool)) :
    ¬ ObservationDesign.ServesClass (install := installed) protocol tolerance [tagOne]
      (fun old => ∃ point ∈ result.certificate.populations,
        ∀ i, Equiv (original.masses old i) (point.val i)) law := by
  intro serves
  let observed (p : Fin 2 → SignedRatio) :=
    ∃ point ∈ result.certificate.populations, ∀ i, Equiv (p i) (point.val i)
  have transport (p q : Fin 2 → SignedRatio) (same : ∀ i, Equiv (p i) (q i)) :
      observed p → observed q := by
    rintro ⟨point, selected, samePoint⟩
    exact ⟨point, selected, fun i => equiv_trans (equiv_symm (same i)) (samePoint i)⟩
  have encoded := (design.servesClass_iff protocol tolerance [tagOne] observed transport law).mpr serves
  apply result.refutes _ encoded.1
  intro point listed
  exact encoded.2 point.val ((problem.host.populationRows_iff _ _ point.val).mp point.property).1
    ⟨point, listed, fun _ => equiv_refl _⟩

#guard match replay with
  | some result => result.certificate.populations.length == 2
  | none => false

end Thesis.Examples.WholeHostSmallObstruction
