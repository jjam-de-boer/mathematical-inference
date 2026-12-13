import Thesis.Probability.Distros.RationalHostThreshold

/-!
# Exact reduction of redundant report coordinates

A shorter experiment design must work for every band produced by a
valid longer report after restriction. Conversely each shorter report
must have a valid reproduction with exactly its original-law band.
This second property is what preserves a sharp worst-case threshold.
An unattainable center is allowed on either side under the same rules.
-/

namespace Thesis.Probability.Distros.RationalLinear.HostPrecisionProblem

open SignedRatio

variable {longRead shortRead targetCount old joint : Nat}

structure ReportReduction (long : HostPrecisionProblem longRead targetCount old joint)
    (short : HostPrecisionProblem shortRead targetCount old joint) where
  restrict : (Fin longRead → SignedRatio) → Fin shortRead → SignedRatio
  reproduce : (Fin shortRead → SignedRatio) → Fin longRead → SignedRatio
  originals : long.host.original = short.host.original
  serves : ∀ observed target, long.host.ServesOn observed target ↔ short.host.ServesOn observed target
  validRestriction : ∀ center, Satisfies long.centerRows center → Satisfies short.centerRows (restrict center)
  validReproduction : ∀ center, Satisfies short.centerRows center → Satisfies long.centerRows (reproduce center)
  restrictsBand : ∀ center radius p, long.host.InBand center (fun _ => radius) p →
    short.host.InBand (restrict center) (fun _ => radius) p
  reproducesBand : ∀ center radius p, LE zero radius →
    (long.host.InBand (reproduce center) (fun _ => radius) p ↔ short.host.InBand center (fun _ => radius) p)

namespace ReportReduction

variable {long : HostPrecisionProblem longRead targetCount old joint}
variable {short : HostPrecisionProblem shortRead targetCount old joint}
variable (reduction : ReportReduction long short)

private theorem monoOn (host : HostDesignProblem n targetCount old joint)
    {first second : (Fin old → SignedRatio) → Prop} (subset : ∀ p, first p → second p)
    {target : Fin targetCount → SignedRatio} (valid : host.ServesOn second target) :
    host.ServesOn first target :=
  ⟨valid.1, fun p fits reads => valid.2 p fits (subset p reads)⟩

include reduction in
theorem passes_iff (radius : SignedRatio) (nonnegative : LE zero radius) :
    long.Passes radius ↔ short.Passes radius := by
  constructor
  · intro pass center legal ⟨p, fits, observes⟩
    obtain ⟨target, serves⟩ := pass (reduction.reproduce center) (reduction.validReproduction center legal)
      ⟨p, reduction.originals.symm ▸ fits, (reduction.reproducesBand center radius p nonnegative).mpr observes⟩
    exact ⟨target, monoOn short.host (fun p => (reduction.reproducesBand center radius p nonnegative).mpr)
      ((reduction.serves _ _).mp serves)⟩
  · intro pass center legal ⟨p, fits, observes⟩
    obtain ⟨target, serves⟩ := pass (reduction.restrict center) (reduction.validRestriction center legal)
      ⟨p, reduction.originals ▸ fits, reduction.restrictsBand center radius p observes⟩
    exact ⟨target, monoOn long.host (reduction.restrictsBand center radius)
      ((reduction.serves _ _).mpr serves)⟩

private theorem reproduce_excludes (radius : SignedRatio) (nonnegative : LE zero radius)
    (center : Fin shortRead → SignedRatio)
    (excludes : ∀ target, ¬ short.host.ServesOn (short.host.InBand center (fun _ => radius)) target) :
    ∀ target, ¬ long.host.ServesOn (long.host.InBand (reduction.reproduce center) (fun _ => radius)) target :=
  fun target serves => excludes target (monoOn short.host
    (fun p => (reduction.reproducesBand center radius p nonnegative).mpr) ((reduction.serves _ _).mp serves))

def radiusCheck (radius : SignedRatio) (nonnegative : LE zero radius) :
    short.RadiusCheck radius → long.RadiusCheck radius
  | .passes all => .passes ((reduction.passes_iff radius nonnegative).mpr all)
  | .fails center legal witness fits observed excludes =>
    .fails (reduction.reproduce center) (reduction.validReproduction center legal) witness
      (reduction.originals.symm ▸ fits) ((reduction.reproducesBand center radius witness nonnegative).mpr observed)
      (reduction.reproduce_excludes radius nonnegative center excludes)

/-- Use the shorter search and replay its result on the actual long
design. Failing centers are reproduced, and passing certificates cover
arbitrary valid long reports, including centers off the exact image. -/
def threshold : short.Threshold → long.Threshold
  | .inconsistent excludes => .inconsistent (fun p fits => excludes p (reduction.originals ▸ fits))
  | .zeroFails center legal witness fits observed excludes =>
    .zeroFails (reduction.reproduce center) (reduction.validReproduction center legal) witness
      (reduction.originals.symm ▸ fits) ((reduction.reproducesBand center zero witness (le_refl _)).mpr observed)
      (reduction.reproduce_excludes zero (le_refl _) center excludes)
  | .zeroOnly atZero excludes =>
    .zeroOnly ((reduction.passes_iff zero (le_refl _)).mpr atZero)
      (fun r bounded positive passing => excludes r bounded positive ((reduction.passes_iff r bounded.1).mp passing))
  | .positive sharp positive endpoint =>
    let sharpLong : long.SharpThreshold := ⟨sharp.value, sharp.within,
      fun r within below => (reduction.passes_iff r within.1).mpr (sharp.passesBelow r within below),
      fun r within passing => sharp.upperBound r within ((reduction.passes_iff r within.1).mp passing)⟩
    .positive sharpLong positive (reduction.radiusCheck sharp.value sharp.within.1 endpoint)

end ReportReduction

end Thesis.Probability.Distros.RationalLinear.HostPrecisionProblem
