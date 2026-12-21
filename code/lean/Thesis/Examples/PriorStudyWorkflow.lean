import Thesis.CausalTransport.CataloguePriorStudy
import Thesis.Examples.CataloguePosterior

/-!
The same causal question has a particular answer at a chosen coded
reference and a separate range over all permitted priors. An observationally
equivalent pair can be resolved by a declared same-unit protocol, whose
law is justified by reading both entries of one stable response table.
-/

namespace Thesis.Examples.PriorStudyWorkflow

open Probability Probability.Distros
open Causality.CataloguePriorStudy Causality.CataloguePosteriorBounds
open FinitePrior (fresh paired)

private def freshStudy : Study 2 where
  sampling := fresh
  datum := @FiniteProbRecord.singletonEvent _ fresh.decidableEq (false, false)
  target := CataloguePosterior.freshProblem.readout
  constraints := CataloguePosterior.freshProblem.constraints
  followups := [fresh, paired]

private def pairedStudy : Study 2 :=
  { freshStudy with
    sampling := paired
    datum := @FiniteProbRecord.singletonEvent _ paired.decidableEq (false, false) }

/-- Three code leaves produce two semantic hypotheses, with two
descriptions of the responsive model. -/
private def code : PrefixPriorCode.Tree (Fin 3) :=
  .fork (.leaf 0) (.fork (.leaf 1) (.leaf 2))

private def meaning (description : Fin 3) : Fin 2 :=
  if description == 0 then 0 else 1

private def reportsValue (result : Study.ReferenceResult problem) (expected : SignedRatio) : Bool :=
  match result with
  | .posterior point => decide (SignedRatio.Equiv (point.mean problem) expected)
  | _ => false

private def reportsRange (problem : Problem 2) (result : problem.Result) (lower upper : SignedRatio) : Bool :=
  match result with
  | .bounded range =>
      decide (SignedRatio.Equiv (range.lower.mean problem) lower ∧ SignedRatio.Equiv (range.upper.mean problem) upper)
  | _ => false

/-- The coded reference answers one half after the fresh readout,
while the family retains the whole interval. -/
theorem fresh_reference_and_robust_range :
    reportsValue (freshStudy.evaluateCode code meaning (by decide)) ⟨1, 2, by decide⟩ = true ∧
    reportsRange freshStudy.problem freshStudy.bounds ⟨1, 4, by decide⟩ ⟨3, 4, by decide⟩ = true := by
  constructor <;> decide +kernel

/-- The paired outcome collapses the family range to the single answer
zero, which also agrees with the coded reference's answer. -/
theorem paired_reference_and_robust_range :
    reportsValue (pairedStudy.evaluateCode code meaning (by decide)) SignedRatio.zero = true ∧
    reportsRange pairedStudy.problem pairedStudy.bounds SignedRatio.zero SignedRatio.zero = true := by
  constructor <;> decide +kernel

private def chosenDesignSize : Option Nat :=
  match freshStudy.design with
  | .obstructed _ => none
  | .design used _ _ => some used.length

/-- The permitted paired readout resolves the target with one protocol. -/
theorem one_followup : chosenDesignSize = some 1 := by
  decide +kernel

end Thesis.Examples.PriorStudyWorkflow
