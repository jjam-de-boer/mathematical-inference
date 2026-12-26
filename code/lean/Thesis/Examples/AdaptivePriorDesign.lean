import Thesis.CausalTransport.AdaptivePriorDesign
import Thesis.Examples.NativeProtocolQuotient
import Thesis.Examples.CataloguePosterior

/-!
The earlier randomized observation leaves the probability of a responsive
model between one quarter and three quarters. The decision asks whether
unit-change risk reaches one half. There is a permanent obstruction
for fresh-only measurements. With unit reuse, the two-read policy is
correct without abstention in both models.
-/

namespace Thesis.Examples.FinitePrior
open Causality Causality.NativeProtocols Probability Probability.Distros
open Causality.CataloguePosteriorBounds

def adaptiveTrial : PriorStudy 2 where
  constraints := CataloguePosterior.freshProblem.constraints
  currentLikelihood := fun _ => ⟨1, 4, by decide⟩
  isLikelihood := fun _ => by decide
  target := CataloguePosterior.freshProblem.readout
  cut := ⟨1, 2, by decide⟩

private def priorTrialBounds : Bool :=
  let problem := adaptiveTrial.current adaptiveTrial.target
  match problem.solve with
  | .bounded range =>
      decide (SignedRatio.Equiv (range.lower.mean problem) ⟨1, 4, by decide⟩ ∧
        SignedRatio.Equiv (range.upper.mean problem) ⟨3, 4, by decide⟩)
  | _ => false

theorem adaptiveTrial_initialBounds : priorTrialBounds = true := by decide +kernel

theorem adaptiveTrial_relevant : adaptiveTrial.relevant 0 = true ∧ adaptiveTrial.relevant 1 = true := by
  decide +kernel

theorem adaptiveTrial_paired_qualifies :
    adaptiveTrial.Qualifies QProb.one ((trialMenu true).protocol nativePriorTrial pairedTrialPolicy) := by
  intro i _
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases two i with rfl | rfl <;> decide +kernel

theorem adaptiveTrial_fresh_permanent {depth : Nat} (policy : Policy (trialMenu false).reuse 2 depth) :
    ¬ adaptiveTrial.Qualifies QProb.one ((trialMenu false).protocol nativePriorTrial policy) :=
  no_depth_of_fresh_agreement adaptiveTrial (trialMenu false) nativePriorTrial 0 1
    adaptiveTrial_relevant.1 adaptiveTrial_relevant.2 (by decide +kernel)
    (fun _ => rfl) trialArm_agrees QProb.one (by decide +kernel) policy

theorem adaptiveTrial_paired_cost :
    pairedTrialPolicy.cost (fun _ => 1) (fun _ => 1) = 2 := by decide +kernel

private def hasSupportedCurrent (problem : Problem 2) : problem.Result → Bool
  | .bounded _ => true
  | _ => false

private theorem current_supported :
    Nonempty (adaptiveTrial.current (fun _ => SignedRatio.zero)).SupportedPrior := by
  let problem := adaptiveTrial.current (fun _ => SignedRatio.zero)
  have visible : hasSupportedCurrent problem problem.solve = true := by decide +kernel
  have supported (result : problem.Result) (bounded : hasSupportedCurrent problem result = true) :
      Nonempty problem.SupportedPrior := by
    cases result with
    | bounded range => exact ⟨range.lower⟩
    | incompatible _ => exact False.elim (Bool.noConfusion bounded)
    | unsupported _ _ => exact False.elim (Bool.noConfusion bounded)
  exact supported problem.solve visible

/-- The executable search finds a policy within budget two. Its proof
uses the actual paired policy as a qualifying competitor and the complete
search guarantee, without normalizing the entire policy search in Lean. -/
theorem adaptiveTrial_design_finds_policy :
    ∃ cost,
      (design adaptiveTrial (trialMenu true) nativePriorTrial (fun _ => 1) (fun _ => 1) 2 2 QProb.one).selectedCost =
        some cost ∧ cost ≤ 2 := by
  obtain ⟨current⟩ := current_supported
  obtain ⟨cost, selected, bound⟩ :=
    design_cost_le_of_admissible adaptiveTrial (trialMenu true) nativePriorTrial (fun _ => 1) (fun _ => 1)
      2 2 QProb.one current pairedTrialPolicy
      ⟨by rw [adaptiveTrial_paired_cost]; exact Nat.le_refl _, adaptiveTrial_paired_qualifies⟩
  exact ⟨cost, selected, adaptiveTrial_paired_cost ▸ bound⟩

end Thesis.Examples.FinitePrior
