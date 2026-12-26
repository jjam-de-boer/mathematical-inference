import Thesis.Examples.NativeTrialPrior
import Thesis.CausalTransport.NativeMacroRealization
import Thesis.CausalTransport.ProtocolQuotientInference

/-!
The two native trial SCMs have the same fair result in each arm. Even
an adaptive experiment that draws a fresh unit on every action cannot
distinguish them. If a probe can reuse the first unit, equality of its
two readouts is certain in model zero and impossible in model one.
-/

namespace Thesis.Examples.FinitePrior
open Causality Causality.NativeProtocols Causality.CatalogueDesign
open BinaryBow (signature x y)
open Probability Probability.Distros

/-- False and true are encoded as zero and one in the common alphabet. -/
def trialMenu (reusable : Bool) : Menu signature 2 2 where
  setting := fun arm => ⟨fun node => if node == x then some (arm.val == 1) else none⟩
  readout := fun _ values => if (show Bool from values y) then 1 else 0
  reuse := fun _ => reusable

theorem trialArm_agrees (arm : Fin 2) :
    (((trialMenu false).responseLaw (nativePriorTrial 0)).map (fun unit => unit arm)).SameLaw
      (((trialMenu false).responseLaw (nativePriorTrial 1)).map (fun unit => unit arm)) := by
  apply Distro.sameLaw_of_pmf
  intro value
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide +kernel
  rcases two arm with rfl | rfl <;> rcases two value with rfl | rfl <;> decide +kernel

theorem trialFresh_agrees {depth : Nat} (policy : Policy (trialMenu false).reuse 2 depth) :
    (policy.transcriptLaw ((trialMenu false).responseLaw (nativePriorTrial 0))).SameLaw
      (policy.transcriptLaw ((trialMenu false).responseLaw (nativePriorTrial 1))) :=
  policy.transcriptLaw_congr_fresh (fun _ => rfl) trialArm_agrees

/-- First read the untreated result. Then read the treated result of
that same unit. The outcome of the second measurement is recorded. -/
def pairedTrialPolicy : Policy (trialMenu true).reuse 2 2 :=
  .fresh 0 (fun _ => .held 1 rfl (fun _ => .stop))

def pairedEquality : Event (Transcript 2 2)
  | [(_, _, first), (_, _, second)] => first == second
  | _ => false

theorem trialPaired_disagrees :
    ¬ ((trialMenu true).protocol nativePriorTrial pairedTrialPolicy).agrees 0 1 = true := by
  decide +kernel

theorem pairedTrial_certain_vs_impossible :
    QProb.Equiv ((pairedTrialPolicy.transcriptLaw ((trialMenu true).responseLaw (nativePriorTrial 0))).record.probVal
      pairedEquality) QProb.one ∧
    QProb.Equiv ((pairedTrialPolicy.transcriptLaw ((trialMenu true).responseLaw (nativePriorTrial 1))).record.probVal
      pairedEquality) QProb.zero := by
  decide +kernel

/-- Fix an identical retained target to isolate what the experiment menu
alone adds. At every depth the fresh-only quotient merges the two models. -/
theorem freshQuotient_merges (depth : Nat) :
    protocolClass (fun _ => SignedRatio.zero) ((trialMenu false).protocols nativePriorTrial depth) 0 =
      protocolClass (fun _ => SignedRatio.zero) ((trialMenu false).protocols nativePriorTrial depth) 1 := by
  apply (protocolClass_eq_iff _ _ _ _).mpr
  refine ⟨SignedRatio.equiv_refl _, ?_⟩
  intro protocol listed
  change protocol ∈ (Policy.enumerate (trialMenu false).reuse 2 depth).map _ at listed
  obtain ⟨policy, _, rfl⟩ := List.mem_map.mp listed
  exact trialFresh_agrees policy

theorem pairedQuotient_separates :
    protocolClass (fun _ => SignedRatio.zero) ((trialMenu true).protocols nativePriorTrial 2) 0 ≠
      protocolClass (fun _ => SignedRatio.zero) ((trialMenu true).protocols nativePriorTrial 2) 1 := by
  intro merged
  have preserve := (protocolClass_eq_iff _ _ _ _).mp merged
  let protocol := (trialMenu true).protocol nativePriorTrial pairedTrialPolicy
  have equal := preserve.2 protocol ((trialMenu true).protocol_mem_protocols nativePriorTrial pairedTrialPolicy)
  exact trialPaired_disagrees ((protocol.agrees_iff _ _).mpr equal)

/-- The expected joint law here is supplied by the actual fine trial,
including its shared seed across the two hard settings. -/
def jointTrialView (model : Fin 2) : JointView signature :=
  ⟨2, 2, trialMenu true, (trialMenu true).responseLaw (nativePriorTrial model)⟩

/-- A common macro SCM cannot reproduce both retained paired laws, even
with unrestricted shared noise. Matching the two arm marginals is feasible. -/
theorem jointTrial_noCommonMacro (model : ExactModel signature) :
    ¬ JointlyRealizes [jointTrialView 0, jointTrialView 1] model := by
  intro fits
  have left := fits (jointTrialView 0) (by simp)
  have right := fits (jointTrialView 1) (by simp)
  have same := pairedTrialPolicy.transcriptLaw_congr (left.symm.trans right)
  let protocol := (trialMenu true).protocol nativePriorTrial pairedTrialPolicy
  exact trialPaired_disagrees ((protocol.agrees_iff _ _).mpr same)

end Thesis.Examples.FinitePrior
