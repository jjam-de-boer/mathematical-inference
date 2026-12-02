import Thesis.Examples.LedgerLinkedHostSelection

/-!
The paired row genuinely shrinks the installed class. An explicit
population has a fair original bit and its complement as the new bit,
with the downstream bit coupled to the original. It satisfies the
unrestricted installation but violates the added row.
-/

namespace Thesis.Examples.LedgerLinkedHostSelection

open Probability Probability.Distros
open Causality Causality.CoupledSerialHost
open Thesis.Examples.HostMacroCoverage (coarse macroModel)
open Thesis.Examples.PartialAccessReplacement (fairBit noOutside)

private def fullInstall := ((candidate false 2).at (fun _ => .empty coarse) ⟨0, by decide⟩).install
private def freeInstall := (withoutPair.at (fun _ => .empty coarse) ⟨0, by decide⟩).install

def disagreeing : Host fullInstall.setup :=
  ⟨Bool, fairBit, fun bit => ((), ((bit, !bit), bit))⟩

private theorem complementaryFair (event : Event Bool) :
    QProb.Equiv (fairBit.record.probVal (fun bit => event (!bit))) (fairBit.record.probVal event) := by
  cases first : event false <;> cases second : event true <;>
    simp [fairBit, FiniteProbRecord.probVal, FiniteProbRecord.eventMass, QProb.Equiv, first, second]

theorem disagreeingAdmitted : freeInstall.ledger.Fits disagreeing := by
  apply (freeInstall.ledger.fits_iff_reads disagreeing).mpr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro event
    change QProb.Equiv (fairBit.record.probVal (fun _ => event ())) (noOutside.record.probVal event)
    cases truth : event () <;>
      simp [fairBit, noOutside, FiniteProbRecord.probVal, FiniteProbRecord.eventMass, QProb.Equiv, truth]
  · intro event
    exact QProb.equiv_symm (fairBit.record.map_probVal (fun bit _ => bit) event)
  · intro event
    exact QProb.equiv_trans (complementaryFair (fun bit => event (fun _ => bit)))
      (QProb.equiv_symm (fairBit.record.map_probVal (fun bit _ => bit) event))
  · intro event
    exact QProb.equiv_refl _
  · intro entry listed
    exact False.elim (List.not_mem_nil listed)

theorem disagreeingExcluded : ¬ fullInstall.ledger.Fits disagreeing := by
  intro fits
  have observed := ((fullInstall.ledger.fits_iff_reads disagreeing).mp fits).2.2.2.2
  let entry := fullInstall.ledger.entries.head (by decide)
  let agrees : Event (Bool × Bool) := fun pair => pair.1 == pair.2
  have rejection : ¬ QProb.Equiv
      (disagreeing.law.record.probVal (agrees ∘ entry.experiment.read disagreeing.unitVerdict))
      (entry.law.probVal agrees) := by decide +kernel
  exact rejection (observed entry (List.mem_cons_self ..) agrees)

end Thesis.Examples.LedgerLinkedHostSelection
