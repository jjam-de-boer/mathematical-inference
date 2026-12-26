import Thesis.CausalTransport.NativeBlockCatalogue
import Thesis.Examples.NativeProtocolQuotient

/-!
Three same-unit binary responses can hide a parity bit from every
proper marginal. In a separate native trial, two fresh-only settings
cannot be read on one unit, even though a third observable can be
reused. The mixed permission mask protects that unobservable coupling.
-/

namespace Thesis.Examples.NativeBlockEquivalence
open Probability Probability.Distros FiniteProbRecord
open Causality Causality.NativeProtocols Causality.CatalogueDesign
open Thesis.Examples.FinitePrior (nativePriorTrial trialMenu)

private def parityAtoms (odd : Bool) : List ((Responses 3 2) × Nat) :=
  [(false, false), (false, true), (true, false), (true, true)].map fun (a,b) =>
    (fun i => if (if i = 0 then a else if i = 1 then b else (a != b) != odd) then 1 else 0, 1)

def parity (odd : Bool) : Distro (Responses 3 2) := ofWeightedAtoms (parityAtoms odd) (by cases odd <;> decide)

private def agrees2 : Bool :=
  match compareBlocks (fun _ => true) 2 (parity false) (parity true) with
  | .inl _ => true
  | .inr _ => false

private theorem agrees2_checked : agrees2 = true := by decide +kernel

/-- All two-action laws, including repeated reads and arbitrary order,
agree. This certifies agreement of every adaptive policy of depth two. -/
theorem parity_agrees_two : BlockAgreement (fun _ => true) 2 (parity false) (parity true) := by
  have observed := agrees2_checked
  unfold agrees2 at observed
  cases h : compareBlocks (fun _ => true) 2 (parity false) (parity true) with
  | inl yes => exact yes
  | inr _ => simp only [h, Bool.false_eq_true] at observed

/-- At depth three the shared response parity is revealed with certainty. -/
theorem parity_separates_three :
    QProb.Equiv (blockMass (parity false) [(0,0), (1,0), (2,0)]) ⟨1,4,by decide⟩ ∧
    QProb.Equiv (blockMass (parity true) [(0,0), (1,0), (2,0)]) QProb.zero ∧
    ¬ (blockLaw (parity false) [0,1,2]).record.EventPositive
      (fun data => ((data.filter (fun entry => entry.2 == 1)).length % 2) == 1) ∧
    ¬ (blockLaw (parity true) [0,1,2]).record.EventPositive
      (fun data => ((data.filter (fun entry => entry.2 == 1)).length % 2) == 0) := by
  decide +kernel

def parityWitness : BlockDisagreement (fun _ => true) 3 (parity false) (parity true) :=
  ⟨[(0,0), (1,0), (2,0)], by decide, by intro _ _; rfl, by decide +kernel⟩

/-- Read either of the native treatment settings on a fresh unit only.
The constant readout is available both on a fresh and on a held unit. -/
def mixedMenu : Menu BinaryBow.signature 3 2 where
  setting := fun a => (trialMenu false).setting (if a = 1 then 1 else 0)
  readout := fun a values => if a = 2 then 0 else (trialMenu false).readout (if a = 1 then 1 else 0) values
  reuse := fun a => a == 2

theorem mixed_agrees_every_depth (depth : Nat) :
    BlockAgreement mixedMenu.reuse depth (mixedMenu.responseLaw (nativePriorTrial 0))
      (mixedMenu.responseLaw (nativePriorTrial 1)) := by
  apply maximalBlocks_iff_allDepth.mp ?_ depth
  intro a
  let protocol := mixedMenu.blockProtocol nativePriorTrial (maximalBlock mixedMenu.reuse a)
  apply (protocol.agrees_iff 0 1).mp
  have three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  rcases three a with rfl | rfl | rfl <;> decide +kernel

/-- The two fresh-only treatments would distinguish the native models
if the joint read on one unit were allowed by the menu. -/
theorem mixed_unobservable_joint :
    ¬ QProb.Equiv (blockMass (mixedMenu.responseLaw (nativePriorTrial 0)) [(0,0), (1,0)])
      (blockMass (mixedMenu.responseLaw (nativePriorTrial 1)) [(0,0), (1,0)]) := by
  decide +kernel

end Thesis.Examples.NativeBlockEquivalence
