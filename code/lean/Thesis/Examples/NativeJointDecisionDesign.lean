import Thesis.CausalTransport.NativeJointDecisionDesign
import Thesis.Examples.NativeBlockSynthesis

/-!
A one-bit report guesses the correct native model with probability 9/10
in each model. Both reports have positive likelihood under both models.
The declared prior class therefore prevents posterior unanimity after
either report, while the robust terminal classifier qualifies.
-/

namespace Thesis.Examples.NativeJointDecisionDesign
open Probability Probability.Distros FiniteProbRecord
open Causality Causality.NativeProtocols
open NativeBlockSynthesis (oneBit bitTable bitMenu half)
open Thesis.Examples.FinitePrior (trialMenu pairedTrialPolicy)
open NativeBlockSynthesis (trialPopulation)

def noisyModel (i : Fin 2) : ExactModel oneBit :=
  SharedResponse.model oneBit (ofWeightedAtoms
    [(bitTable false, if i = 0 then 9 else 1), (bitTable true, if i = 0 then 1 else 9)]
    (by
      by_cases left : i = 0 <;> simp only [left, if_true, if_false] <;> decide)).record

def study : PriorStudy 2 where
  constraints := []
  currentLikelihood := fun _ => QProb.one
  isLikelihood := fun _ => QProb.le_refl _
  target := fun i => if i = 0 then SignedRatio.zero else SignedRatio.one
  cut := half

def noisyPolicy : Policy (bitMenu 1 false).reuse 2 1 := .fresh 0 (fun _ => .stop)

def noisyRule : TerminalRule (Transcript 1 2)
  | [(_,_,answer)] => some (answer.val == 1)
  | _ => none

def confidence : QProb := ⟨9,10,by decide⟩

theorem unanimity_abstains :
    study.decision ((bitMenu 1 false).protocol noisyModel noisyPolicy) [(true,0,0)] = none ∧
    study.decision ((bitMenu 1 false).protocol noisyModel noisyPolicy) [(true,0,1)] = none := by
  decide +kernel

/-- The achieved success is 9/10 under each true model, including against
any admitted supported prior that gives that model positive mass. -/
theorem classifier_qualifies :
    JointAccepts study (bitMenu 1 false) noisyModel (fun _ => 1) (fun _ => 1)
      1 1 confidence noisyPolicy noisyRule := by
  exact ⟨by decide, (study.ruleChecks_iff _ _ _).mp (by decide +kernel)⟩

def chosenNoisyCost : Option Nat :=
  match jointDesign study (bitMenu 1 false) noisyModel (fun _ => 1) (fun _ => 1) 1 1 confidence with
  | .chosen policy _ _ _ => some (policy.cost (fun _ => 1) (fun _ => 1))
  | _ => none

theorem search_finds_least_cost : chosenNoisyCost = some 1 := by decide +kernel

/-- The two compatible native trial couplings from the synthesis example
are forever indistinguishable by fresh-only experiments. The paired
experiment, when available, sees which coupling generated the unit. -/
def freshTrialObstruction : PermanentWitness study (trialMenu false) trialPopulation where
  left := 0
  right := 1
  pair := by
    refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
    apply maximalBlocks_iff_allDepth.mp ?_ (2 + 1)
    intro a
    let p := (trialMenu false).blockProtocol trialPopulation (maximalBlock (trialMenu false).reuse a)
    apply (p.agrees_iff 0 1).mp
    have two : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide +kernel
    rcases two a with rfl | rfl <;> decide +kernel

def findsFreshObstruction : Bool :=
  match findPermanent study (trialMenu false) trialPopulation with
  | .inl _ => true
  | .inr _ => false

theorem finds_permanent_pair : findsFreshObstruction = true := by decide +kernel

theorem no_fresh_policy (policy : Policy (trialMenu false).reuse 2 depth)
    (rule : TerminalRule (Transcript 2 2)) :
    ¬ study.RuleQualifies confidence ((trialMenu false).protocol trialPopulation policy) rule :=
  freshTrialObstruction.noPolicy study (trialMenu false) trialPopulation confidence (by decide) policy rule

def pairedRule : TerminalRule (Transcript 2 2)
  | [(_,_,a), (_,_,b)] => some (a.val != b.val)
  | _ => none

theorem paired_trial_succeeds :
    study.RuleQualifies QProb.one ((trialMenu true).protocol trialPopulation pairedTrialPolicy) pairedRule := by
  intro i _
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases two i with rfl | rfl <;> decide +kernel

end Thesis.Examples.NativeJointDecisionDesign
