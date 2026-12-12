import Thesis.Probability.Distros.RationalHostPrecision
import Thesis.Probability.Distros.RationalLinearUnitSupremum

/-!
# Exact precision threshold

Project away all report centers after eliminating candidate and host
coordinates. If zero passes, the infimum of the failing radii gives the
supremum of the passing radii. Check the original obstruction at that
endpoint to determine whether it passes. If no radius fails, return one.
-/

namespace Thesis.Probability.Distros.RationalLinear.HostPrecisionProblem

open SignedRatio LinearFormula

variable {read targetCount old joint : Nat} (problem : HostPrecisionProblem read targetCount old joint)

private def failuresFrom (obstructions : LinearFormula (1 + read)) : LinearFormula 1 :=
  existsSuffix 1 read obstructions

private def passingFrom (obstructions : LinearFormula (1 + read)) : LinearFormula 1 :=
  (failuresFrom obstructions).prunedComplement

def passingFormula : LinearFormula 1 :=
  passingFrom problem.compiled.obstructions

set_option maxHeartbeats 1000000 in
theorem passingFormula_iff (radius : SignedRatio) :
    problem.passingFormula.Holds (oneValues radius) ↔ problem.Passes radius := by
  have radiusValue : oneValues radius = (fun _ => radius) := by
    funext i
    have atZero : i = 0 := Fin.ext (by have bound := i.isLt; omega)
    rw [atZero, oneValues_zero]
  rw [passingFormula, passingFrom, failuresFrom, prunedComplement_iff, existsSuffix_addCases, radiusValue]
  cases problem.checkRadius radius with
  | passes passes =>
    refine ⟨fun _ => passes, fun _ ⟨center, bad⟩ => ?_⟩
    obtain ⟨attainable, excludes⟩ := (problem.compiled.obstructions_iff _).mp bad
    obtain ⟨domain, nonempty⟩ := (problem.attainable_iff _ _).mp attainable
    obtain ⟨target, serves⟩ := passes center domain nonempty
    exact excludes target ((problem.qualifies_iff _ _ _).mpr serves)
  | fails center domain witness fits reads excludes =>
    have obstruction := (problem.compiled.obstructions_iff (Fin.addCases (fun _ : Fin 1 => radius) center)).mpr
      ⟨(problem.attainable_iff _ _).mpr ⟨domain, witness, fits, reads⟩,
        fun target qualifies => excludes target ((problem.qualifies_iff _ _ _).mp qualifies)⟩
    exact ⟨fun none => False.elim (none ⟨center, obstruction⟩),
      fun passes _ => by
        obtain ⟨target, serves⟩ := passes center domain ⟨witness, fits, reads⟩
        exact excludes target serves⟩

structure SharpThreshold where
  value : SignedRatio
  within : Radius value
  passesBelow : ∀ radius, Radius radius → ¬ LE value radius → problem.Passes radius
  upperBound : ∀ radius, Radius radius → problem.Passes radius → LE radius value

private theorem passes_iff (radius : SignedRatio) :
    problem.Passes radius ↔ ¬ (failuresFrom problem.compiled.obstructions).Holds (oneValues radius) :=
  (problem.passingFormula_iff radius).symm.trans (prunedComplement_iff _ _)

private theorem passes_using_iff (obstructions : LinearFormula (1 + read))
    (same : ∀ point, obstructions.Holds point ↔ problem.compiled.obstructions.Holds point)
    (radius : SignedRatio) :
    problem.Passes radius ↔ ¬ (failuresFrom obstructions).Holds (oneValues radius) := by
  refine (problem.passes_iff radius).trans (not_congr ?_)
  unfold failuresFrom
  rw [existsSuffix_addCases, existsSuffix_addCases]
  exact exists_congr (fun _ => (same _).symm)

private def fromInfimum {obstructions : LinearFormula (1 + read)}
    (same : ∀ point, obstructions.Holds point ↔ problem.compiled.obstructions.Holds point)
    (result : UnitInfimum (failuresFrom obstructions)) : problem.SharpThreshold where
  value := result.value
  within := result.within
  passesBelow := fun radius within below => (problem.passes_using_iff obstructions same radius).mpr
    (fun fails => below (result.bounds radius ⟨within, fails⟩))
  upperBound := fun radius _ passes => by
    by_cases bounded : LE radius result.value
    · exact bounded
    · obtain ⟨other, fails, below⟩ := result.approximation radius bounded
      exact False.elim (((problem.passes_using_iff obstructions same other).mp
        (problem.passes_mono below passes)) fails.2)

inductive Threshold where
  | inconsistent (excludes : ∀ point, ¬ Satisfies problem.host.original point)
  | zeroFails (center : Fin read → SignedRatio) (valid : Satisfies problem.centerRows center)
      (witness : Fin old → SignedRatio) (fits : Satisfies problem.host.original witness)
      (reads : problem.host.InBand center (fun _ => zero) witness)
      (excludes : ∀ target, ¬ problem.host.ServesOn (problem.host.InBand center (fun _ => zero)) target)
  | zeroOnly (atZero : problem.Passes zero)
      (excludes : ∀ radius, Radius radius → ¬ LE radius zero → ¬ problem.Passes radius)
  | positive (sharp : problem.SharpThreshold) (greater : ¬ LE sharp.value zero)
      (endpoint : problem.RadiusCheck sharp.value)

set_option maxHeartbeats 1000000 in
/-- Inconsistency takes precedence over the vacuous universal design
condition. The same projection is reused at zero and at the endpoint. -/
private def thresholdUsing (obstructions : Unit → LinearFormula (1 + read))
    (same : ∀ point, (obstructions ()).Holds point ↔ problem.compiled.obstructions.Holds point) :
    problem.Threshold :=
  match (ofClosed problem.host.original).check with
  | .excluded impossible => .inconsistent (fun p fits => impossible p ((ofClosed_iff _ _).mpr fits))
  | .feasible .. =>
    let projected := obstructions ()
    match problem.checkRadiusUsing projected same zero with
    | .fails center valid witness fits reads excludes => .zeroFails center valid witness fits reads excludes
    | .passes atZero =>
      match unitInfimum (failuresFrom projected) with
      | .empty noFailure =>
        have serves (radius : SignedRatio) (within : Radius radius) : problem.Passes radius :=
          (problem.passes_using_iff projected same radius).mpr (fun fails => noFailure radius ⟨within, fails⟩)
        let sharp : problem.SharpThreshold :=
          ⟨one, ⟨by decide, by decide⟩, fun radius within _ => serves radius within, fun _ within _ => within.2⟩
        .positive sharp (show ¬ LE one zero from by decide) (.passes (serves one ⟨by decide, by decide⟩))
      | .bounded result =>
        let sharp := problem.fromInfimum same result
        if nonpositive : LE sharp.value zero then
          .zeroOnly atZero (fun radius within positive passes =>
            positive (le_trans (sharp.upperBound radius within passes) nonpositive))
        else
          .positive sharp nonpositive (problem.checkRadiusUsing projected same sharp.value)

/-- Eager reference threshold. -/
def threshold : problem.Threshold :=
  problem.thresholdUsing (fun _ => problem.compiled.obstructions) (fun _ => Iff.rfl)

/-- Exact threshold using the on-demand report coverage partition. -/
def lazyThreshold : problem.Threshold :=
  problem.thresholdUsing (fun _ => problem.lazyObstructions) problem.lazyObstructions_iff

end Thesis.Probability.Distros.RationalLinear.HostPrecisionProblem
