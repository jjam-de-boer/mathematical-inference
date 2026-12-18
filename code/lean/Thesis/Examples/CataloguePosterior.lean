import Thesis.CausalTransport.CataloguePosteriorBounds
import Thesis.Examples.FinitePrior

/-!
# Certified posterior bounds from a design and an observed transcript

The prior puts between a quarter and three quarters on the responsive
model. Fresh randomized units cannot distinguish the two response
models; seeing an equal outcome pair under the permitted paired protocol
eliminates the responsive model. The same solver also handles negative
readouts and an evidence-null face of a compatible prior family.
-/
namespace Thesis.Examples.CataloguePosterior

open Probability Probability.Distros
open Probability.Distros.RationalLinear
open Causality.CataloguePosteriorBounds
open FinitePrior (fresh paired)

private def interval : List (Inequality 2) :=
  [⟨fun i => if i == 1 then 1 else 0, ⟨3, 4, by decide⟩⟩,
   ⟨fun i => if i == 1 then -1 else 0, ⟨-1, 4, by decide⟩⟩]

private def trial (weights : Fin 2 → Nat) (den : Nat) (positive : 0 < den)
    (bounds : ∀ i, weights i ≤ den) : Problem 2 where
  constraints := interval
  evidenceCount := weights
  evidenceDen := den
  evidenceDen_pos := positive
  evidenceBound := bounds
  score i := if i == 1 then 1 else 0
  scoreDen := 1
  scoreDen_pos := by decide
  scoreMin := 0
  scoreSpan := 1
  scoreSpan_pos := by decide
  scoreLower i := by split <;> decide
  scoreUpper i := by split <;> decide

/-- The selected transcript is treatment false with outcome false. -/
def freshProblem : Problem 2 := trial (fun _ => 1) 4 (by decide) (fun _ => by change 1 ≤ 4; decide)

/-- Positive evidence in the unchanged model only. The outcome pair
`(false,false)` is possible when the treatment cannot change a unit. -/
def pairedProblem : Problem 2 :=
  trial (fun i => if i == 1 then 0 else 1) 2 (by decide) (fun i => by change (if i == 1 then 0 else 1) ≤ 2; split <;> decide)

theorem fresh_likelihood_is_transcript :
    ∀ i, QProb.Equiv (freshProblem.likelihood i) ((fresh.law i).record.probVal (@FiniteProbRecord.singletonEvent _ fresh.decidableEq (false, false))) := by
  decide +kernel

theorem paired_likelihood_is_transcript :
    ∀ i, QProb.Equiv (pairedProblem.likelihood i) ((paired.law i).record.probVal (@FiniteProbRecord.singletonEvent _ paired.decidableEq (false, false))) := by
  decide +kernel

theorem readout_is_shared_unit_change_risk :
    ∀ i, SignedRatio.Equiv (freshProblem.readout i)
      (((paired.law i).record.probVal fun (left, right) => left != right).toSignedRatio) := by
  decide +kernel

private def hasBounds (problem : Problem 2) (low high : SignedRatio) : Bool :=
  match problem.solve with
  | .bounded range =>
      decide (SignedRatio.Equiv (range.lower.mean problem) low ∧
        SignedRatio.Equiv (range.upper.mean problem) high)
  | _ => false

theorem fresh_leaves_the_prior_interval :
    hasBounds freshProblem ⟨1, 4, by decide⟩ ⟨3, 4, by decide⟩ = true := by
  decide +kernel

theorem paired_decides_the_target : hasBounds pairedProblem SignedRatio.zero SignedRatio.zero = true := by
  decide +kernel

/-- The all-responsive prior belongs to this relaxed family and assigns
zero mass to the evidence. Both returned bounds still attain zero on
supported priors. -/
theorem paired_with_null_face_still_decides :
    hasBounds {pairedProblem with constraints := []} SignedRatio.zero SignedRatio.zero = true := by
  decide +kernel

private def signedTrial : Problem 2 :=
  Problem.ofTables interval (fun i => if i == 1 then QProb.one else ⟨1, 2, by decide⟩)
    (fun i => by
      change QProb.LE (if i == 1 then QProb.one else ⟨1, 2, by decide⟩) QProb.one
      split <;> decide)
    (fun i => if i == 1 then ⟨2, 1, by decide⟩ else ⟨-1, 1, by decide⟩)

theorem signed_and_unequal_likelihood_endpoints :
    hasBounds signedTrial ⟨1, 5, by decide⟩ ⟨11, 7, by decide⟩ = true := by
  decide +kernel

private def classify (problem : Problem 2) : Problem.Verdict := problem.solve.verdict problem

theorem reports_unsupported_evidence :
    classify {pairedProblem with evidenceCount := fun _ => 0, evidenceBound := fun _ => Nat.zero_le _} = .unsupported := by
  decide +kernel

theorem reports_incompatible_priors :
    classify {pairedProblem with constraints := [⟨fun _ => 0, SignedRatio.neg SignedRatio.one⟩]} = .incompatible := by
  decide +kernel

end Thesis.Examples.CataloguePosterior
